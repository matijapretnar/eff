(* Compilation to plain ocaml *)
open Utils
module Term = Language.Term
module Type = Language.Type

module Backend : Language.Backend.S = struct
  (* ------------------------------------------------------------------------ *)
  (* Setup *)

  let translate_exeff_config =
    TranslateExEff2NoEff.initial_state
      {
        purity_aware_translation =
          !Config.optimizator_config.purity_aware_translation;
      }

  let translate_noeff_config =
    TranslateNoEff2Ocaml.initial_state
      {
        purity_aware_translation =
          !Config.optimizator_config.purity_aware_translation;
      }

  type state = {
    prog : SyntaxNoEff.cmd list;
    no_eff_optimizer_state : NoEffOptimizer.state;
    primitive_values :
      (Language.Term.Variable.t, Language.Primitives.primitive_value) Assoc.t;
    primitive_effects : (Term.eff * Language.Primitives.primitive_effect) list;
  }

  let initial_state =
    {
      prog = [];
      no_eff_optimizer_state =
        NoEffOptimizer.initial_state
          {
            eliminate_coercions = !Config.optimizator_config.eliminate_coercions;
            purity_aware_translation =
              !Config.optimizator_config.purity_aware_translation;
          };
      primitive_values = Assoc.empty;
      primitive_effects = [];
    }

  (* ------------------------------------------------------------------------ *)
  (* Processing functions *)

  let optimize_term state term =
    let t' =
      if !Config.enable_optimization then
        NoEffOptimizer.optimize_term state.no_eff_optimizer_state term
      else term
    in
    t'

  let optimize_top_rec_definitions state defs =
    let defs' =
      if !Config.enable_optimization then
        NoEffOptimizer.optimize_top_rec_definitions state.no_eff_optimizer_state
          defs
      else defs
    in
    defs'

  let process_computation state (_, c, cnstrs) =
    let c' =
      optimize_term state
      @@ TranslateExEff2NoEff.elab_computation translate_exeff_config c
    in
    (* A computation with no operations is translated to a value, and the
       top-level handler takes a computation *)
    let c' =
      if Language.Dirt.is_empty (snd c.ty) then SyntaxNoEff.NReturn c' else c'
    in
    {
      state with
      prog =
        SyntaxNoEff.Term (TranslateExEff2NoEff.elab_constraints cnstrs, c')
        :: state.prog;
    }

  let process_type_of state _ =
    (* Print.warning "[#typeof] commands are ignored when compiling to OCaml."; *)
    state

  let process_def_effect state eff =
    {
      state with
      prog =
        SyntaxNoEff.DefEffect (TranslateExEff2NoEff.elab_effect eff)
        :: state.prog;
    }

  let process_top_let state defs =
    let defs' =
      List.map
        (fun (pat, _params, cnstrs, comp) ->
          ( TranslateExEff2NoEff.elab_pattern translate_exeff_config pat,
            TranslateExEff2NoEff.elab_constraints cnstrs,
            optimize_term state
            @@ TranslateExEff2NoEff.elab_computation translate_exeff_config comp
          ))
        defs
    in
    { state with prog = SyntaxNoEff.TopLet defs' :: state.prog }

  let process_top_let_rec state defs =
    let defs' =
      optimize_top_rec_definitions state
      @@ TranslateExEff2NoEff.elab_top_rec_definitions translate_exeff_config
           defs
    in
    { state with prog = SyntaxNoEff.TopLetRec defs' :: state.prog }

  let load_primitive_value state x prim =
    {
      state with
      primitive_values = Assoc.update x prim state.primitive_values;
      no_eff_optimizer_state =
        NoEffOptimizer.add_primitive state.no_eff_optimizer_state x;
    }

  let load_primitive_effect state eff prim =
    { state with primitive_effects = (eff, prim) :: state.primitive_effects }

  let process_tydef state tydefs =
    let converter Type.{ params; type_def } =
      ( Type.TyParam.Map.bindings params.type_params |> List.map fst,
        TranslateExEff2NoEff.elab_tydef type_def )
    in
    let tydefs' = Assoc.map converter tydefs |> Assoc.to_list in
    { state with prog = SyntaxNoEff.TyDef tydefs' :: state.prog }

  let finalize state =
    let prog = List.rev state.prog in
    let prog =
      if !Config.enable_optimization then NoEffOptimizer.tuple_params prog
      else prog
    in
    let pp_state =
      {
        (TranslateNoEff2Ocaml.add_primitive_values translate_noeff_config
           state.primitive_values)
        with
        clone_continuations =
          not (TranslateNoEff2Ocaml.program_resumes_at_most_once prog);
      }
    in
    let ppf = !Config.output_formatter in
    if !Config.backend = Config.Handlers then
      Format.fprintf ppf "%s@." OcamlHandlersHeaderSource.source
    else if !Config.include_header_open then
      Format.fprintf ppf "open OcamlHeader;;";
    List.iter
      (fun (eff, _) ->
        let eff' = TranslateExEff2NoEff.elab_effect eff in
        Format.fprintf ppf "(* primitive effect *) %t\n"
          (TranslateNoEff2Ocaml.pp_def_effect eff'))
      (List.rev state.primitive_effects);
    (* The handler around each top-level computation, which runs the primitive
       operations *)
    Format.fprintf ppf
      "let _top_handler c =@.  closed_handler@.    { value_clause = (fun x -> \
       x);@.      effect_clauses = (fun (type c) (op : c Effect.t) (k : (c, _) \
       continuation) ->@.        match op with@.";
    List.iter
      (fun ((eff : Term.eff), prim) ->
        let x, body = Primitives.top_level_handler_source prim in
        Format.fprintf ppf "        | %t %s -> %s@."
          (Language.Effect.print eff.term)
          x body)
      (List.rev state.primitive_effects);
    Format.fprintf ppf
      "        | _ -> failwith \"Unhandled operation\") }@.    (fun x -> x) \
       c@.;;@.";
    List.iter
      (fun cmd ->
        Format.fprintf !Config.output_formatter "%t\n"
          (TranslateNoEff2Ocaml.pp_cmd pp_state cmd))
      prog
end
