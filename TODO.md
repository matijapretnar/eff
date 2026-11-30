# Open work

Each section names its source, so that the age of the idea is visible.

Most sections come from October 2026, when unfinished branches, stashes and a
local `todo.txt` were deleted. Their code was small or did not compile, and its
base was old, so it is easier to write it again than to rebase it. Only the
ideas and the non-obvious decisions are kept here. The last section lists the
issues found in November 2026.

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
- Disable the optimisations one by one to see whether any of them is redundant,
  and measure each with `bench.py`. This was done in 2021 on the code of that
  time (see "Configurable optimisations"), but not for the rules added since:
  With-Let-Fun, curried calls, lifted continuations and static arguments.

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

### Configurable optimisations

Source: branch `partial-optimizations` (August 2021, mostly by Filip). Our copy
ended at `697b2e33`; jO-Osko's fork has 5 more commits, up to `d306a536`.

The command-line option `--optimizations <bitmask>` turns individual
optimisations on and off. The branch used it to generate the benchmarks
`queens`, `range`, `tree`, `loop`, `interp` and `capability_benchmarks` with
each optimisation disabled in turn (`NoFunSpec`, `NoCoerElim`, `NoCoerPush`,
`NoHandReduc`, `NoPureTrans`).

It also fixed two bugs that are still on master and on
`coercion-simplifications`:

1. `src/eff/eff.ml` reads the bitmask wrongly. It gives the five flags the
   numbers 0–4 and enables a flag `k` when `Int.logor bitmask k = 1`. So
   `push_coercions`, `handler_reductions` and `purity_aware_translation` are
   always disabled, `specialize_functions` is enabled only for the bitmask 1,
   and `eliminate_coercions` only for the bitmasks 0 and 1. The fix is to use
   the numbers `Int.shift_left 1 k` and to enable a flag when
   `Int.logand bitmask k <> 0`. The bug matters only when `--optimizations` is
   given; otherwise, the defaults in `Config` apply.
2. The flag `purity_aware_translation` has no effect. `translateExEff2NoEff.ml`
   and `translateNoEff2Ocaml.ml` receive it in their configuration but never
   read it. The fix (commits `697b2e33` and `41412ab0`) is to treat a dirt as
   empty in the translation only when the flag is enabled, through a function
   `is_empty_dirt state drt`, and to leave out casts when it is disabled. Also,
   `OcamlPrimitives.primitive_source` takes the flag, so that
   `translateNoEff2Ocaml.ml` prints the pure or the impure version of each
   primitive.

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

Source: compiling the examples after `tests/examples.t` started to run them
(30 November 2026). Some issues have a fix in the working tree that is not yet
committed; this is noted for each of them.

### Global dirt parameter `'d` and joint effect declarations

Two uncommitted language features, both made so that `amb`, `threads` and
`more_threads` type-check again. Since `13ab6712`, a function type in a type
definition or an effect declaration must declare its dirt, and these examples
store impure functions (threads, continuations) in a queue.

- `'d` in `A -> B ! 'd` is one dirt parameter for the whole program. It is
  never generalised, substituted or emptied. Each dirt `D` satisfies
  `D ≤ O ∪ 'd` through the coercion `IntoGlobal`, and `'d ≤ O` with a closed
  `O` is an error. The constraint simplifier counts global parameters as fixed,
  so it does not empty local parameters whose only lower bound is `'d`.
- `effect A : … and B : …` declares effects that may name each other in
  `! {…}`. It was the first attempt for the examples. With `'d`, it is
  probably unnecessary; decide whether to keep it before committing.
- Still to do: tests for `'d` (a valid one, an invalid one that puts `'d` into a
  closed dirt, and a code-generation one), and a new promotion of
  `tests/examples.t`, which still records the type errors of the three
  examples.

### Plain backend: computation coercion of an identity (fix in working tree)

`is_refl_coercion` in `translateExEff2NoEff.ml` did not treat `NCoerComp c`
with a reflexive `c` as reflexive. So `apply_instantiation_coercion` failed with
"A dirt in an invariant type argument is instantiated to the empty dirt" for a
type argument that contains an impure arrow, even when no dirt is instantiated
to the empty dirt. `noEffOptimizer.ml` already treats `NCoerComp NCoerRefl` as
the identity.

### Desugarer: type aliases with parameters (fix in working tree)

`desugar_type` expanded an alias, such as `type 'a thread_builder = 'a -> thread`,
without substituting its arguments: `int thread_builder` became
`'a -> thread` with the alias's own parameter. The interpreter did not notice,
but the generated OCaml for `more_threads` did not type-check. This bug is old
(it was there before the efficient-compilation branches).

### Handlers backend: aliases named by keywords (fix in working tree)

The top-level aliases from source names (`print_source_names` in
`ocaml-handlers/syntax.ml`) include `let mod = _mod_70` when the standard
library is loaded, which is not valid OCaml. `Symbol.source_name` now gives no
source name to an OCaml keyword. The tests do not catch this, because they use
`--no-stdlib`. The fix is not tested yet. The plain backend prints `mod` as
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

### Tests do not compile the examples

`tests/examples.t` runs the examples only in the interpreter. The backend
issues above appeared only when the examples were compiled with the standard
library. A test that compiles each example with both backends and runs the
result would catch them.

### Earlier open items

- The full benchmark run (`bench.py`, full profile) has not run to the end.
- `parsing_dollars` is still about 5 times slower than the native baseline.
- Moving `fun s` out of a `match` in the optimiser, so that state-passing
  handlers specialise better.
- The branch `eff-updates` of the effect-handlers-bench fork is not yet
  proposed upstream.
