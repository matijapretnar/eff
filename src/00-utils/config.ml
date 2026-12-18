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

let rule_name = function
  | App_fun -> "App-Fun"
  | Do_do -> "Do-Do"
  | Do_let_val -> "Do-Let-Val"
  | Do_match -> "Do-Match"
  | Do_op -> "Do-Op"
  | Do_partial_app -> "Do-Partial-App"
  | Do_rec_fun -> "Do-Rec-Fun"
  | Do_ret -> "Do-Ret"
  | Elim_co_comp -> "Elim-Co-Comp"
  | Elim_co_val -> "Elim-Co-Val"
  | Eta -> "Eta"
  | Extract -> "Extract"
  | Handler_subsume -> "Handler-Subsume"
  | Inline_top_handled_call -> "Inline-Top-Handled-Call"
  | Inline_top_handler -> "Inline-Top-Handler"
  | Inline_top_handler_argument -> "Inline-Top-Handler-Argument"
  | Inline_top_value -> "Inline-Top-Value"
  | Let_rec_non_recursive -> "Let-Rec-Non-Recursive"
  | Let_rec_unused -> "Let-Rec-Unused"
  | Let_val -> "Let-Val"
  | Let_val_unused -> "Let-Val-Unused"
  | Match_constant -> "Match-Constant"
  | Match_single -> "Match-Single"
  | Mutual_recursion_join -> "Mutual-Recursion-Join"
  | Push_co_app -> "Push-Co-App"
  | Push_co_do -> "Push-Co-Do"
  | Push_co_fun -> "Push-Co-Fun"
  | Push_co_handle -> "Push-Co-Handle"
  | Push_co_let_val -> "Push-Co-Let-Val"
  | Push_co_match -> "Push-Co-Match"
  | Push_co_op -> "Push-Co-Op"
  | Push_co_pair -> "Push-Co-Pair"
  | Push_co_rec_fun -> "Push-Co-Rec-Fun"
  | Push_co_ret -> "Push-Co-Ret"
  | With_cast -> "With-Cast"
  | With_do -> "With-Do"
  | With_finally -> "With-Finally"
  | With_fwd -> "With-Fwd"
  | With_let_fun -> "With-Let-Fun"
  | With_let_fun_call -> "With-Let-Fun-Call"
  | With_let_rec -> "With-Let-Rec"
  | With_let_val -> "With-Let-Val"
  | With_match -> "With-Match"
  | With_op -> "With-Op"
  | With_op_fwd -> "With-Op-Fwd"
  | With_rec_fun_fixed -> "With-Rec-Fun-Fixed"
  | With_rec_fun_fixed_fails -> "With-Rec-Fun-Fixed-Fails"
  | With_rec_fun_varying -> "With-Rec-Fun-Varying"
  | With_rec_fun_varying_shared -> "With-Rec-Fun-Varying-Shared"
  | With_ret -> "With-Ret"

let rules =
  [
    App_fun;
    Do_do;
    Do_let_val;
    Do_match;
    Do_op;
    Do_partial_app;
    Do_rec_fun;
    Do_ret;
    Elim_co_comp;
    Elim_co_val;
    Eta;
    Extract;
    Handler_subsume;
    Inline_top_handled_call;
    Inline_top_handler;
    Inline_top_handler_argument;
    Inline_top_value;
    Let_rec_non_recursive;
    Let_rec_unused;
    Let_val;
    Let_val_unused;
    Match_constant;
    Match_single;
    Mutual_recursion_join;
    Push_co_app;
    Push_co_do;
    Push_co_fun;
    Push_co_handle;
    Push_co_let_val;
    Push_co_match;
    Push_co_op;
    Push_co_pair;
    Push_co_rec_fun;
    Push_co_ret;
    With_cast;
    With_do;
    With_finally;
    With_fwd;
    With_let_fun;
    With_let_fun_call;
    With_let_rec;
    With_let_val;
    With_match;
    With_op;
    With_op_fwd;
    With_rec_fun_fixed;
    With_rec_fun_fixed_fails;
    With_rec_fun_varying;
    With_rec_fun_varying_shared;
    With_ret;
  ]

let rule_groups =
  [
    ( "coercions",
      [
        Elim_co_comp;
        Elim_co_val;
        Push_co_app;
        Push_co_do;
        Push_co_fun;
        Push_co_handle;
        Push_co_let_val;
        Push_co_match;
        Push_co_op;
        Push_co_pair;
        Push_co_rec_fun;
        Push_co_ret;
        Handler_subsume;
      ] );
    ( "sequencing",
      [ Do_do; Do_let_val; Do_match; Do_op; Do_partial_app; Do_rec_fun; Do_ret ]
    );
    ( "reduction",
      [
        App_fun;
        Eta;
        Inline_top_value;
        Let_rec_non_recursive;
        Let_rec_unused;
        Let_val;
        Let_val_unused;
        Match_constant;
        Match_single;
      ] );
    ( "handler-inlining",
      [
        Inline_top_handled_call; Inline_top_handler; Inline_top_handler_argument;
      ] );
    ( "handler-rules",
      [
        With_cast;
        With_do;
        With_finally;
        With_fwd;
        With_let_rec;
        With_let_val;
        With_match;
        With_op;
        With_op_fwd;
        With_ret;
      ] );
    ("fixed", [ With_rec_fun_fixed ]);
    ("varying", [ With_rec_fun_varying ]);
    ("shared-varying", [ With_rec_fun_varying_shared ]);
    ("mutual-recursion", [ Mutual_recursion_join ]);
    ("with-let-fun", [ With_let_fun; With_let_fun_call ]);
    ( "specialisation",
      [
        With_rec_fun_fixed;
        With_rec_fun_varying;
        With_rec_fun_varying_shared;
        Mutual_recursion_join;
        With_let_fun;
        With_let_fun_call;
        Extract;
      ] );
  ]

let disabled_rules = ref []
let allows rule = !enable_optimization && not (List.mem rule !disabled_rules)
let counts : (rule, int) Hashtbl.t = Hashtbl.create 64

let count rule =
  Hashtbl.replace counts rule
    (1 + Option.value ~default:0 (Hashtbl.find_opt counts rule))

let fires rule =
  allows rule
  &&
  (count rule;
   true)

let reset_rule_counts () = Hashtbl.reset counts

let rule_counts () =
  List.map
    (fun rule ->
      (rule_name rule, Option.value ~default:0 (Hashtbl.find_opt counts rule)))
    rules
