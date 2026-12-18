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

(** The rules of the optimiser, most of them named after the rules of the OOPSLA
    paper. Each rule can be disabled, such as for an ablation, and counts how
    many times it applies. *)
type rule =
  | App_fun
  | Do_do
  | Do_let_val  (** A sequence into a [let] *)
  | Do_match  (** A sequence into a [match] *)
  | Do_op
  | Do_partial_app
  | Do_rec_fun
  | Do_ret
  | Elim_co_comp
  | Elim_co_val
  | Eta
  | Extract
      (** [extract] ties the knot: a handled recursive call goes to the
          specialisation being built *)
  | Handler_subsume
  | Inline_top_handled_call
      (** Inline-Top for a handled call of a top-level function *)
  | Inline_top_handler  (** Inline-Top for a top-level handler *)
  | Inline_top_handler_argument
      (** Inline-Top for a function applied to a handler *)
  | Inline_top_value  (** Inline-Top for a top-level variable or constant *)
  | Let_rec_non_recursive
      (** A [let rec] that is not recursive becomes a [let] *)
  | Let_rec_unused  (** Unused definitions of a [let rec] are removed *)
  | Let_val
  | Let_val_unused  (** A [let] of an unused variable is removed *)
  | Match_constant  (** A [match] of a known value *)
  | Match_single  (** A [match] with one case *)
  | Mutual_recursion_join
      (** A member of a recursive group joins the specialisation of the group *)
  | Push_co_app
  | Push_co_do
  | Push_co_fun
  | Push_co_handle
  | Push_co_let_val
  | Push_co_match  (** Not in the paper *)
  | Push_co_op
  | Push_co_pair
  | Push_co_rec_fun
  | Push_co_ret
  | With_cast
  | With_do
  | With_finally  (** A handler with a [finally] clause becomes a sequence *)
  | With_fwd
  | With_let_fun  (** A specialisation of a local function for a handler *)
  | With_let_fun_call
      (** A handled call goes to a With-Let-Fun specialisation *)
  | With_let_rec
  | With_let_val
  | With_match
  | With_op
  | With_op_fwd  (** With-Op for an operation that the handler forwards *)
  | With_rec_fun_fixed
  | With_rec_fun_fixed_fails
      (** Counted only: a [Fixed] specialisation fails, and [Varying] is tried
      *)
  | With_rec_fun_varying
  | With_rec_fun_varying_shared
      (** A [Varying] specialisation of a top-level function shared instead of a
          local [Fixed] one *)
  | With_ret

val rule_name : rule -> string

val rules : rule list
(** All rules, in the order in which [--count-rules] prints them *)

val rule_groups : (string * rule list) list
(** Groups of rules that [--disable] takes by name, in addition to the names of
    single rules *)

val disabled_rules : rule list ref

val allows : rule -> bool
(** Whether the optimiser may apply the rule *)

val count : rule -> unit
(** Count one application of the rule *)

val fires : rule -> bool
(** Whether the optimiser may apply the rule, and if so, count one application.
    Put it last in the guard of the rule, so that it counts only when all the
    other conditions hold. *)

val reset_rule_counts : unit -> unit

val rule_counts : unit -> (string * int) list
(** The name and count of each rule, in the order of [rules]. A rule also counts
    when its result is later discarded, as in a failed [Fixed] specialisation.
*)
