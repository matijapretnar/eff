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
  | Do_op
  | Do_ret
  | Elim_co_val
  | Extract
      (** [extract] ties the knot: a handled recursive call goes to the
          specialisation being built *)
  | Inline_top_handled_call
      (** Inline-Top for a handled call of a top-level function *)
  | Inline_top_handler  (** Inline-Top for a top-level handler *)
  | Let_rec_non_recursive
      (** A [let rec] that is not recursive becomes a [let] *)
  | Let_rec_unused  (** Unused definitions of a [let rec] are removed *)
  | Let_val
  | Let_val_unused  (** A [let] of an unused variable is removed *)
  | Match_constant  (** A [match] of a known value *)
  | Mutual_recursion_join
      (** A member of a recursive group joins the specialisation of the group *)
  | Noeff_app_fun
  | Noeff_app_let_rec  (** An application of a [let rec] goes into its body *)
  | Noeff_coer_refl  (** A coercion of identities is the identity *)
  | Noeff_do_ret
  | Noeff_elim_co
  | Noeff_elim_co_ret
      (** A cast to a computation of a value becomes [return] *)
  | Noeff_eta
  | Noeff_lift_fun
      (** A [match] or [let rec] definition whose branches are functions becomes
          a function *)
  | Noeff_let_val
  | Noeff_let_val_unused
  | Noeff_tuple_param
      (** A tuple parameter takes the next parameter of the function *)
  | Push_co_app
  | Push_co_do
  | Push_co_handle
  | Push_co_let_val
  | Push_co_match  (** Not in the paper *)
  | Push_co_op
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

let rule_name = function
  | App_fun -> "App-Fun"
  | Do_op -> "Do-Op"
  | Do_ret -> "Do-Ret"
  | Elim_co_val -> "Elim-Co-Val"
  | Extract -> "Extract"
  | Inline_top_handled_call -> "Inline-Top-Handled-Call"
  | Inline_top_handler -> "Inline-Top-Handler"
  | Let_rec_non_recursive -> "Let-Rec-Non-Recursive"
  | Let_rec_unused -> "Let-Rec-Unused"
  | Let_val -> "Let-Val"
  | Let_val_unused -> "Let-Val-Unused"
  | Match_constant -> "Match-Constant"
  | Mutual_recursion_join -> "Mutual-Recursion-Join"
  | Noeff_app_fun -> "NoEff-App-Fun"
  | Noeff_app_let_rec -> "NoEff-App-Let-Rec"
  | Noeff_coer_refl -> "NoEff-Coer-Refl"
  | Noeff_do_ret -> "NoEff-Do-Ret"
  | Noeff_elim_co -> "NoEff-Elim-Co"
  | Noeff_elim_co_ret -> "NoEff-Elim-Co-Ret"
  | Noeff_eta -> "NoEff-Eta"
  | Noeff_lift_fun -> "NoEff-Lift-Fun"
  | Noeff_let_val -> "NoEff-Let-Val"
  | Noeff_let_val_unused -> "NoEff-Let-Val-Unused"
  | Noeff_tuple_param -> "NoEff-Tuple-Param"
  | Push_co_app -> "Push-Co-App"
  | Push_co_do -> "Push-Co-Do"
  | Push_co_handle -> "Push-Co-Handle"
  | Push_co_let_val -> "Push-Co-Let-Val"
  | Push_co_match -> "Push-Co-Match"
  | Push_co_op -> "Push-Co-Op"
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

let rules =
  [
    App_fun;
    Do_op;
    Do_ret;
    Elim_co_val;
    Extract;
    Inline_top_handled_call;
    Inline_top_handler;
    Let_rec_non_recursive;
    Let_rec_unused;
    Let_val;
    Let_val_unused;
    Match_constant;
    Mutual_recursion_join;
    Noeff_app_fun;
    Noeff_app_let_rec;
    Noeff_coer_refl;
    Noeff_do_ret;
    Noeff_elim_co;
    Noeff_elim_co_ret;
    Noeff_eta;
    Noeff_lift_fun;
    Noeff_let_val;
    Noeff_let_val_unused;
    Noeff_tuple_param;
    Push_co_app;
    Push_co_do;
    Push_co_handle;
    Push_co_let_val;
    Push_co_match;
    Push_co_op;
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
  ]

let rule_groups =
  [
    ( "coercions",
      [
        Elim_co_val;
        Push_co_app;
        Push_co_do;
        Push_co_handle;
        Push_co_let_val;
        Push_co_match;
        Push_co_op;
        Push_co_rec_fun;
        Push_co_ret;
      ] );
    ("sequencing", [ Do_op; Do_ret ]);
    ( "reduction",
      [
        App_fun;
        Let_rec_non_recursive;
        Let_rec_unused;
        Let_val;
        Let_val_unused;
        Match_constant;
      ] );
    ("handler-inlining", [ Inline_top_handled_call; Inline_top_handler ]);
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
      ] );
    ("fixed", [ With_rec_fun_fixed ]);
    ("varying", [ With_rec_fun_varying ]);
    ("mutual-recursion", [ Mutual_recursion_join ]);
    ("with-let-fun", [ With_let_fun; With_let_fun_call ]);
    ( "noeff",
      [
        Noeff_app_fun;
        Noeff_app_let_rec;
        Noeff_coer_refl;
        Noeff_do_ret;
        Noeff_elim_co;
        Noeff_elim_co_ret;
        Noeff_eta;
        Noeff_lift_fun;
        Noeff_let_val;
        Noeff_let_val_unused;
        Noeff_tuple_param;
      ] );
    ( "specialisation",
      [
        With_rec_fun_fixed;
        With_rec_fun_varying;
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
