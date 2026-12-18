# Open work

Each section names its source, so that the age of the idea is visible.

The first section is the current plan for the paper. Most of the other
sections come from October 2026, when unfinished branches, stashes and a local
`todo.txt` were deleted. Their code was small or did not compile, and its base
was old, so it is easier to write it again than to rebase it. Only the ideas
and the non-obvious decisions are kept here. The last section lists the issues
found in November 2026.

## Plan for the paper

Sources: decisions with Tom (December 2026), the notes in `misc/todo.md`, and
the ablation of 1 December 2026.

### Evaluate only on effect-handlers-bench

The evaluation uses only the community suite, the submodule
`misc/benchmarks/effect-handlers-bench`, measured by `misc/benchmarks/bench.py`.
Our own benchmarks are dropped: `misc/code-generation-benchmarks` (the suite of
the OOPSLA paper, with the parser benchmark) and
`misc/old-benchmarks-for-other-systems`. If we want more programs, we add them
to the community suite instead.

- Run the full profile of `bench.py` to the end. All results so far come from
  the quick profile, which measures each variant once.
- Compare with other systems: the suite's implementations in other languages,
  run with hyperfine in the suite's Docker images. So far, `bench.py` compares
  only with native OCaml and OCaml 5 handlers.
- Propose the branch `eff-updates` of the fork upstream.

### Prune the experimental branch

Done on `efficient-compilation-community`, which continues
`efficient-compilation-specialisation` and replaces
`efficient-compilation-experiments`. The quick ablation (`bench.py --ablation`)
found that on the community suite:

- lifted continuations, static arguments and mutual recursion change the
  generated code of no benchmark;
- With-Let-Fun changes only `parsing_dollars`, and shared Varying only
  `triples`, both with no measurable speed-up;
- all the speed-up comes from the rules of the OOPSLA paper, together with
  sequencing into `let` and `match`.

So the new branch drops lifted continuations, static arguments and extract as a
generic rewrite, and keeps `--disable` and `bench.py --ablation`. Still open:
use the rule counts below to decide whether mutual recursion, With-Let-Fun and
shared Varying stay, and delete `efficient-compilation-experiments` when
nothing more is needed from it.

### Count how often each rule applies

In addition to the ablation, count how many times each rule applies when
compiling each benchmark. Count each rule on its own, not by the groups of
`--disable`: about 41 rules, such as each Push-Co-* rule, Fixed and Varying
With-Rec-Fun separately, and each Inline-Top site.

Then disable the rules with the smallest counts, one at a time, and compare the
counts of the other rules. A rare rule can be necessary because it enables
others: for example, one Handler-Subsume can let With-Rec-Fun apply. This
needs a switch for each single rule, not only for the groups.

### `parsing_dollars`

The plain backend is 6 times and the handlers backend 3.5 times slower than
pure OCaml (both are 3 to 5 times faster than OCaml 5 handlers). The reason:
the handlers of `catch` and `sum` stay in the generated code, so each `Emit`
and `Stop` goes through a generic handler. Traces of `handle_call` of 18
December 2026 found this chain of blockers. Each one hides the next, so the
list can continue.

1. Fixed in `d10a65b8`. After its specialisation for `feed`, `parse` had the
   body `let k = λy. … in (ret λi. ret λj. …) ▷ γ`. `curried_params` gave it
   arity 1, so its full call `parse a i j` under `catch` stayed handled. Now
   casts move into `ret`, `fun` and `let`, and `curried_params` looks through
   lets of values and dirt-only casts. With-Rec-Fun then specialises `parse`
   for `catch`.
2. Open. Under `catch`, With-Let-Fun rejects `feed`'s continuation `k` (its
   dirt guard fails), because `k y` returns the function `λi j. …` and
   `catch` handles the result of the full call `k y i j`. With-Let-Fun accepts
   only a `k` whose own result is the handled computation. The fix is a
   curried specialisation `k_H = λy y2 … yn r. with H[r] handle (do b1 ← M in
   … bn-1 yn)` in `handle_let`, and handled calls of `k` with `n` arguments in
   `handle_call`. It needs no side condition, because the bind was already in
   the program. About 60 lines, most of them types.
3. Open. The arguments of the call are computed between its parts:
   `do b ← k 10 in do v ← (+) i in do w ← v 1 in … b w w'`, so `curried_call`
   sees `k 10`, not `k 10 w w'`. Moving the argument computations before
   `k 10` is correct only if they are pure and total: `k` can perform `Stop`,
   which does not return, so a moved `i / 0` would raise where the program
   does not. The ExEff optimiser does not know which variables are primitives,
   or which primitives are total. Changing the order of evaluation in the
   elaboration would make the compiled code disagree with the interpreter.
   Binding the arguments in the source (`let i' = i + 1 in k newline i' i'`)
   removes this blocker: the trace then sees `k/3`. Keeping `feed`'s state as
   a pair changes only the arity (`k/2`), not the blocker.
4. Probably next: under `sum`, the dirt guard of With-Let-Fun also fails
   (found on 4 December 2026), and `sum` is a state handler, so its Varying
   specialisation may again return a function. In the traces, the fuel was 0
   at some calls of `k`.

Fixing 2 is the core: no rewrite of the source that keeps `feed` as a handler
with state avoids it. Decide whether this benchmark needs the speed of pure
OCaml before starting it.

A version with the functions at the top level is not optimised at all: no rule
inlines `sum (fun () -> …)`. Inline-Top applies only to variables and
constants, to handled calls with one argument, and to functions applied to
handlers. The measured version defines them locally in `run`, where Let-Val
inlines the thunks.

### Document the differences from the paper

List what the implementation does that the OOPSLA paper does not, so that the
paper can describe it or the code can drop it. The known ones: the merge rule
of the constraint simplifier, pure function types in definitions unless they
declare their effects, Push-Co-Match, sequencing into `let` and `match`, Eta,
dead `let rec`, Push-Co-Ret, Push-Co-Fun and Push-Co-Let-Val (check whether the
paper has them), handlers with `finally`, `extract` of entering values,
specialising top-level functions with caching and sharing, mutual recursion,
curried calls and the curried form of Varying, and With-Let-Fun. Varying itself
is in the paper.

## Type inference

### Resolve constraints as soon as inference produces them

Sources: branch `incremental-unification` (4 June 2024), a stash on top of it
(14 June 2024), and `todo.txt` ("step 2: `infer_expression` does constraint
simplification; step 3: simplification by continuous unification").

Purpose: instead of collecting constraints and resolving them later, resolve
each constraint when inference produces it, so that typing information is
available locally. The queues in `UnresolvedConstraints` are then replaced by
the call stack.

Currently, `infer_expression` and `infer_computation` already call
`Unification.unify` after each subterm, but within one term, constraints still
go into the queues first.

1. Replace the step functions in `Unification` (`skel_eq_step`, `ty_eq_step`,
   `dirt_eq_step`, `dirt_omega_step`, `ty_omega_step`), which push
   sub-constraints back onto the queues, with mutually recursive functions
   `add_skeleton_equality`, `add_type_equality`, `add_dirt_equality`,
   `add_dirt_inequality` and `add_type_inequality`. Each of them first applies
   the current substitution to its arguments and then processes the
   sub-constraints by calling itself.
   - An inequality needs a coercion for each of its sub-inequalities: the
     coercion for `A₁ → C₁ ≤ A₂ → C₂` is built from the coercions for
     `A₂ ≤ A₁` and `C₁ ≤ C₂`. The stash kept coercion parameters: its
     `fresh_ty_coer` creates a fresh parameter `ω` and then calls
     `add_type_inequality ω ty1 ty2` at once, which later substitutes `ω`. A
     simpler alternative is to return the coercion directly, for example
     `add_type_inequality ty1 ty2 cnstrs : coercion * cnstrs`. Then only atomic
     constraints `α ≤ β` and `δ₁ ≤ O ∪ δ₂`, which go into the constraint graph,
     need coercion parameters.
   - The queues give an order: `unify` resolves the skeleton equality
     `ty1.ty = ty2.ty` before it splits the inequality `ty1 ≤ ty2`. Without the
     queues, `add_type_inequality` must call `add_skeleton_equality` itself
     before it splits the inequality.
2. Make `Infer` and `ConstraintSimplifier` call these functions instead of
   `UnresolvedConstraints.add_*` and `fresh_*_coer`.
3. Remove the queues, the `unify` loop and the calls to `unify` after each
   subterm. `UnresolvedConstraints.t` then reduces to `Constraints.t`.

The stash did most of steps 1 and 3 and part of step 2, but it did not compile.
It stopped at `apply_substitution`, which it left as `failwith __LOC__`. This is
the main open problem. When a new substitution changes a constraint that is
already in the constraint graph (for example, it substitutes `α` in `α ≤ β`),
the old `UnresolvedConstraints.apply_substitution` removed that constraint from
the graph and put it back onto a queue. Without queues, it must call
`add_*_inequality` again for each changed constraint, and these calls can add
further substitutions.

### Check exhaustiveness on typed patterns

Source: stash on master, "Typed exhaustiveness" (2 June 2022).

`Exhaust` checks untyped patterns (`UntypedSyntax`). The stash changed it to
check typed patterns (`Term`): each constructor in the check carries its type
(`type cons = { cons : cons'; ty : Type.ty }`), so the missing patterns that
the check builds are typed terms. This needed the smart constructors
`Term.pConst` and `Term.pNonbinding`. The stash did not change `Infer`, which
still calls the check with untyped patterns. The purpose was not recorded.

### Index skeleton arguments by skeleton parameters

Sources: branch `fix-skeleton-apply` (25 April 2024, rebased onto
`coercion-simplifications` in May 2024), and probably the note
"`Skeleton.Apply`" in `todo.txt`.

`Skeleton.Apply` stores the skeletons of its arguments by the type parameters
of the type definition (`skel_args : t TyParam.Map.t`), so the skeleton layer
depends on the type layer, and `Type.apply` computes the skeleton from the type
arguments. The branch stored them by the skeleton parameters of the definition
instead (`skel_args : t Skeleton.Param.Map.t`):

- `Skeleton` no longer refers to type parameters.
- `Type.Apply` and `TyCoercion.ApplyCoercion` get an explicit field for the
  skeleton arguments, and `Type.apply` takes it as an argument. The skeleton
  substitution in `apply_sub_ty'` and `apply_sub_tycoer` applies to this field.
- Unification of two applications of the same type asserts that their skeleton
  arguments are equal.
- The new form also allows a definition in which several type parameters share
  a skeleton parameter. Currently, `syntax_to_core_params` in the desugarer
  gives each type parameter its own fresh skeleton parameter.

The purpose was not recorded. The branch did not compile and stopped at:

- `fresh_ty_with_skel` for `Skeleton.Apply`, which it left as
  `failwith __LOC__`. A fresh type argument for the type parameter `p` must get
  the skeleton that the definition gives to `p`, with the skeleton parameters of
  the definition replaced by `skel_args`. The old code took the skeleton
  directly from `skel_args`.
- The callers of `Type.apply` in the desugarer and in `TypeDefinitionContext`,
  which must now compute the skeleton arguments, for example from the
  skeletons of the type arguments.
- The patterns on `Apply` and `ApplyCoercion` in the backends.

### Structural records

Source: branch `structural-records` (16 October 2019), on the code from before
explicit effects.

Make record types structural: `{ f₁ : τ₁; …; fₙ : τₙ }` is a type expression
that can occur anywhere, not only in a type definition. Nominal records are
recovered through a sum type with a single variant, `type t = T of { … }`.

The branch moved `TyRecord` from type definitions to type expressions, added a
record type, and typed a record expression or pattern as the record of the
types of its fields. Field labels then no longer belong to a type definition,
so `find_field` and the errors about unbound or shadowed field labels went
away. Two record types unified when they had the same fields with unifiable
types. Because there was no subtyping, a record pattern had to list all fields.
The branch stopped before the backends: the multicore backend had no case for
the record type, and OCaml has no structural records, so a backend must
generate nominal record types or use another representation.

Today, this needs a record skeleton, a record type, a record coercion (similar
to `TupleCoercion`), and cases in unification, substitution and both backends.
Since the type system now has coercions, width subtyping on records (a record
with more fields is a subtype of one with fewer) is an open design question;
it could also allow record patterns that list only some fields.

## Optimiser

### Handler values and nested handlers

Source: stash on master (6 May 2025).

- In `beta_reduce`, substitute handler values (`Term.Handler _`) even when the
  abstraction is not inlinable, as is already done for variables and constants.
  Handler reductions apply only when the handler is a literal `Handler`, so a
  handler bound by `let` prevents them. Only a top-level function applied to a
  handler is inlined now, by Inline-Top.
- In `handle_computation`, add a case for a nested handler,
  `handle (handle c with h') with h`. The stash did not write the body.

### Smaller optimiser ideas

Source: `todo.txt`.

- When specialising handlers, do not add a clause that forwards the other
  operations. (The original note was "handler specialization
  (`_ -> assert false`)".)
- Decide how many specialisations of a function are needed. Each dirt parameter
  can be either pure or impure. For example, Eff's `map` is both `map` and the
  monadic `mapM`. With `n` dirt parameters, this gives `2ⁿ` specialisations,
  but perhaps only the negative dirt parameters determine them.
- Move `fun s` out of a `match`, so that state-passing handlers specialise
  better (November 2026).

### Simplify coercions built from reflexive coercions

Source: `todo.txt` (for tuples; applications are the same by analogy).

`TyCoercion.tupleCoercion` and `TyCoercion.applyCoercion` build a
`TupleCoercion` or an `ApplyCoercion` even when all their components are
`ReflTy`. They should return `ReflTy` instead. The optimiser already removes a
cast whose coercion has equal source and target types, so this matters for such
a coercion inside a larger coercion.

### Remove `original_ty`

Source: `todo.txt`, a question for a meeting.

A variable occurrence `Term.Var` stores `original_ty`, the type of the variable
before instantiation, together with the `instantiation`. Its only use is in the
plain OCaml backend (`elab_expression'` in `translateExEff2NoEff.ml`). There, a
polymorphic function is compiled once, for impure dirt parameters. When an
occurrence instantiates some dirt parameters to the empty dirt, the backend
casts the variable from the impure to the pure representation, and it uses
`original_ty` to find where these dirt parameters occur.

If functions are specialised for pure and impure dirt parameters (see
"Smaller optimiser ideas"), this cast and `original_ty` are no longer needed.
Otherwise, the backend could look up the type scheme of the variable instead of
storing its type in each occurrence.

### Unused flag `purity_aware_translation`

Source: branch `partial-optimizations` (August 2021, mostly by Filip). Our copy
ended at `697b2e33`; jO-Osko's fork has 5 more commits, up to `d306a536`.

The branch had the option `--optimizations <bitmask>`, which `b6e68ff6`
replaced by `--disable <name>`. It also fixed a bug that is still here: the flag
`Config.purity_aware_translation` has no effect. `translateExEff2NoEff.ml` and
`translateNoEff2Ocaml.ml` receive it in their configuration but never read it.
The fix (commits `697b2e33` and `41412ab0`) is to treat a dirt as empty in the
translation only when the flag is enabled, through a function
`is_empty_dirt state drt`, and to leave out casts when it is disabled. Also,
`OcamlPrimitives.primitive_source` takes the flag, so that
`translateNoEff2Ocaml.ml` prints the pure or the impure version of each
primitive. The alternative is to delete the flag.

## Module structure

Source: branch `clean-up-language` (January 2022).

- Make `Variable` its own module (`Symbol.Make (Symbol.String)`) instead of a
  submodule of `Term`.
- Move `UntypedSyntax` from `01-language` to `02-parser`, so that the language
  library contains only the typed core language. The typechecker then depends
  on the parser library.
- Move typed patterns from `Term` to a new module `Pattern`: the type
  `Pattern.t`, the smart constructors (including `pConst` and `pNonbinding`),
  `bound_vars` (renamed from `pattern_vars`) and `print`. This fits "Check
  exhaustiveness on typed patterns", which needed the same smart constructors.

## Examples

From `todo.txt`:

- Why does Eff not have one-sided coercions? Extract the example.
- There is no example for `with … handle do … in …`. The equation to show is

  ```eff
  with h handle
    do x <- c1 in
    c2
  ```

  is the same as `with h' handle c1`, where
  `h' = { h except ret x -> with h handle c2 }`.

## Issues found in November 2026

Source: compiling the examples (30 November 2026). The fixes and features
described below were written then, but dropped with the working tree, so all
these issues are open.

### `amb`, `threads` and `more_threads` do not type-check

Since `13ab6712`, a function type in a type definition or an effect
declaration must declare its dirt, and these examples store impure functions
(threads, continuations) in a queue. Two language features were prototyped to
fix this:

- `'d` in `A -> B ! 'd` is one dirt parameter for the whole program. It is
  never generalised, substituted or emptied. Each dirt `D` satisfies
  `D ≤ O ∪ 'd` through the coercion `IntoGlobal`, and `'d ≤ O` with a closed
  `O` is an error. The constraint simplifier counts global parameters as fixed,
  so it does not empty local parameters whose only lower bound is `'d`.
- `effect A : … and B : …` declares effects that may name each other in
  `! {…}`. It was the first attempt for the examples. With `'d`, it is
  probably unnecessary.
- Tests that `'d` needs: a valid one, an invalid one that puts `'d` into a
  closed dirt, and a code-generation one.

### Plain backend: computation coercion of an identity

`is_refl_coercion` in `translateExEff2NoEff.ml` did not treat `NCoerComp c`
with a reflexive `c` as reflexive. So `apply_instantiation_coercion` failed with
"A dirt in an invariant type argument is instantiated to the empty dirt" for a
type argument that contains an impure arrow, even when no dirt is instantiated
to the empty dirt. `noEffOptimizer.ml` already treats `NCoerComp NCoerRefl` as
the identity, and the fix is one case: `NCoerComp c -> is_refl_coercion c`.

### Desugarer: type aliases with parameters

`desugar_type` expanded an alias, such as `type 'a thread_builder = 'a -> thread`,
without substituting its arguments: `int thread_builder` became
`'a -> thread` with the alias's own parameter. The interpreter did not notice,
but the generated OCaml for `more_threads` did not type-check. This bug is old
(it was there before the efficient-compilation branches). The fix is to
desugar the arguments and substitute them for the alias's parameters.

### Handlers backend: aliases named by keywords

The top-level aliases from source names (`print_source_names` in
`ocaml-handlers/syntax.ml`) include `let mod = _mod_70` when the standard
library is loaded, which is not valid OCaml. The fix is that
`Symbol.source_name` gives no source name to an OCaml keyword. The tests do
not catch this, because they use `--no-stdlib`. The plain backend prints `mod` as
`_op_n` and has its own list of protected names in `translateNoEff2Ocaml.ml`;
the two lists could have one home.

### Plain backend: `select` and `yield` do not compile

The generated OCaml for `examples/select.eff` and `examples/yield.eff` does not
type-check ("The value … has type …" and "This field value has type …"). The
binary from before `13ab6712` fails on both in the same way, so this is older.
Not investigated.

### Plain backend: effects at the top level

The plain backend evaluates a top-level term and discards the result. An
operation such as `Print` that reaches the top level is not run, so a compiled
example prints nothing. The handlers backend wraps top-level terms in
`_ocaml_tophandler`. This makes it impossible to compare the output of the
compiled examples with the interpreter. Decide whether the plain backend should
also have a top-level handler.

### No test runs the examples

The examples in `examples/` are not tested. A test that runs them in the
interpreter (`e64004f5`, dropped) found the type errors above. The backend
issues appeared only when the examples were compiled with the standard
library, so a test should also compile each example with both backends and run
the result.
