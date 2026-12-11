(** Configuration parameters *)

val version : string
(** Current version *)

val use_stdlib : bool ref
(** Should we load the standard library? *)

type backend = Runtime | Handlers | Ocaml | Dot

val backend : backend ref

val ascii : bool ref
(** Should we use ASCII instead of Unicode for printing out types? *)

val interactive_shell : bool ref
(** Should the interactive shell be run? *)

val wrapper : string list option ref
(** The command-line wrappers that we look for *)

val include_header_open : bool ref
(** Should we include the open OcamlHeader in the generated files? *)

val verbosity : int ref
(** Select which messages should be printed:
    - 0 no messages
    - 1 only errors
    - 2 errors and check
    - 3 errors, check, and warnings
    - 4 errors, check, warnings, and debug messages *)

val output_formatter : Format.formatter ref
val error_formatter : Format.formatter ref

val enable_optimization : bool ref
(** Should compiled computations be optimized? *)

val simplify_coercions : bool ref

val profiling : bool ref
(** Should profiling be enabled? *)

val optimization_fuel : int ref
val purity_aware_translation : bool ref

(** The optimiser's rules, in groups that can be disabled one by one, such as
    for an ablation. Each group of rules without handlers is one constructor;
    the specialisation rules each have their own. *)
type optimisation =
  | Coercions  (** Elim-Co-* , Push-Co-* and Handler-Subsume *)
  | Sequencing  (** Do-*, also into [let] and [match] *)
  | Reduction
      (** Let-Val, applications of [fun], [match] of a known value, Eta,
          [let rec] that is not recursive or not used, and Inline-Top of
          variables and constants *)
  | Handler_inlining
      (** Inline-Top for top-level handlers, handled calls of top-level
          functions, and functions applied to handlers *)
  | Handler_rules  (** With-Cast, With-Fwd, With-Ret, With-Op, With-Do, ... *)
  | Fixed_specialisation  (** With-Rec-Fun in [Fixed] mode *)
  | Varying_specialisation  (** With-Rec-Fun in [Varying] mode *)
  | Shared_varying
      (** A [Varying] specialisation of a top-level function shared instead of a
          local [Fixed] one *)
  | Mutual_recursion  (** With-Rec-Fun for members of a recursive group *)
  | With_let_fun
  | Lifted_continuations
  | Static_arguments

val specialisation : optimisation list
(** The specialisation rules *)

val optimisation_names : (string * optimisation list) list
(** The names under which [--disable] takes optimisations *)

val disabled_optimisations : optimisation list ref

val enabled : optimisation -> bool
(** Whether the optimiser may use the rules of the given group *)
