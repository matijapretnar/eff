(** Configuration parameters *)

let version = "5.1"
let use_stdlib = ref true

type backend = Runtime | Handlers | Ocaml | Dot

let backend = ref Runtime
let ascii = ref false
let interactive_shell = ref true
let wrapper = ref (Some [ "rlwrap"; "ledit" ])
let include_header_open = ref true
let verbosity = ref 3
let output_formatter = ref Format.std_formatter
let error_formatter = ref Format.err_formatter
let enable_optimization = ref true
let profiling = ref false
let simplify_coercions = ref true
let optimization_fuel = ref 5
let purity_aware_translation = ref true

type optimisation =
  | Coercions
  | Sequencing
  | Reduction
  | Handler_inlining
  | Handler_rules
  | Fixed_specialisation
  | Varying_specialisation
  | Shared_varying
  | Mutual_recursion
  | With_let_fun
  | Lifted_continuations
  | Static_arguments

let specialisation =
  [
    Fixed_specialisation;
    Varying_specialisation;
    Shared_varying;
    Mutual_recursion;
    With_let_fun;
    Lifted_continuations;
    Static_arguments;
  ]

let optimisation_names =
  [
    ("coercions", [ Coercions ]);
    ("sequencing", [ Sequencing ]);
    ("reduction", [ Reduction ]);
    ("handler-inlining", [ Handler_inlining ]);
    ("handler-rules", [ Handler_rules ]);
    ("fixed", [ Fixed_specialisation ]);
    ("varying", [ Varying_specialisation ]);
    ("shared-varying", [ Shared_varying ]);
    ("mutual-recursion", [ Mutual_recursion ]);
    ("with-let-fun", [ With_let_fun ]);
    ("lifting", [ Lifted_continuations ]);
    ("static-arguments", [ Static_arguments ]);
    ("specialisation", specialisation);
  ]

let disabled_optimisations = ref []

let enabled optimisation =
  !enable_optimization && not (List.mem optimisation !disabled_optimisations)
