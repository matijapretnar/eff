open Utils
module NoEff = SyntaxNoEff

type optimization_config = { purity_aware_translation : bool }

type state = {
  fuel : int;
  optimization_config : optimization_config;
  primitives : NoEff.variable list;
      (** The variables bound to primitive values *)
}

let initial_state optimization_config =
  { fuel = !Config.optimization_fuel; optimization_config; primitives = [] }

let add_primitive state x = { state with primitives = x :: state.primitives }

(* Whether evaluating [t] does little work, so that inlining [t] into the body
   of a function, which may run many times, repeats little work: a value, or a
   primitive applied to such terms *)
let rec is_cheap state (t : NoEff.n_term) =
  match t with
  | NVar _ | NConst _ | NFun _ | NHandler _ | NDirectPrimitive _ -> true
  | NApplyTerm (t1, t2) ->
      is_primitive_application state t1 && is_cheap state t2
  | _ -> false

and is_primitive_application state (t : NoEff.n_term) =
  match t with
  | NVar { variable; _ } -> List.mem variable state.primitives
  | NDirectPrimitive _ -> true
  | NApplyTerm (t1, t2) ->
      is_primitive_application state t1 && is_cheap state t2
  | _ -> false

(* Optimization functions *)

(* Reductions and inlining *)

type inlinability =
  (* Pattern does not occur in in an abstraction body *)
  | NotPresent
  (* Pattern occurs, and occurs at most once in an abstraction and there is no recursion *)
  | Inlinable
  (* Pattern occurs more than once in a body of abstraction or it occurs recursively *)
  | NotInlinable

let abstraction_inlinability (pat, comp) =
  match pat with
  | NoEff.PNVar v
    when NoEff.Variable.fold
           (fun v _ -> String.length v >= 3 && String.sub v 0 3 = "___")
           v ->
      NotInlinable
  | _ ->
      let vars = NoEff.free_vars comp in
      let rec check_variables = function
        | [] -> NotPresent
        | x :: xs -> (
            let occ =
              SyntaxNoEff.Variable.Map.find_opt x vars
              |> Option.value ~default:0
            in
            if occ > 1 then NotInlinable
            else
              match check_variables xs with
              | NotPresent -> if occ = 0 then NotPresent else Inlinable
              | inlinability -> inlinability)
      in
      check_variables (NoEff.pattern_vars pat)

let is_fun = function NoEff.NFun _ -> true | _ -> false

let rec get_fun_leafs (n_term : NoEff.n_term) =
  match n_term with
  | NoEff.NVar _ | NoEff.NTuple _
  | NoEff.NApplyTerm (_, _)
  | NoEff.NReturn _ | NoEff.NHandler _ | NoEff.NRecord _
  | NoEff.NVariant (_, _)
  | NoEff.NDirectPrimitive _
  | NoEff.NCall (_, _, _)
  | NoEff.NHandle (_, _)
  | NoEff.NConst _ ->
      None
  | NoEff.NFun ((NoEff.PNVar p, _, _) as t) -> Some [ (Some p, t) ]
  | NoEff.NFun ((NoEff.PNNonbinding, _, _) as t) -> Some [ (None, t) ]
  | NoEff.NFun ((NoEff.PNConst _, _, _) as t) -> Some [ (None, t) ]
  | NoEff.NFun _ -> None
  (* Lifting moves a cast from a leaf function to its body, so only the
     identity cast can stay. A function coercion would need to be split, and
     the parameter type outside it is not known here. *)
  | NoEff.NCast (t, NoEff.NCoerRefl) -> get_fun_leafs t
  | NoEff.NCast _ -> None
  | NoEff.NLetRec (_, t) | NoEff.NLet (_, (_, t)) | NoEff.NBind (_, (_, t)) ->
      get_fun_leafs t
  | NoEff.NMatch (_, lst) ->
      let rec seq l =
        match l with
        | [] -> Some []
        | (_, t) :: xs ->
            Option.bind (get_fun_leafs t) (fun x ->
                Option.bind (seq xs) (fun xs -> Some (x @ xs)))
      in
      seq lst

let rec sub_leafs subs (n_term : NoEff.n_term) =
  match n_term with
  | NoEff.NVar _ | NoEff.NTuple _
  | NoEff.NApplyTerm (_, _)
  | NoEff.NReturn _ | NoEff.NHandler _ | NoEff.NRecord _
  | NoEff.NVariant (_, _)
  | NoEff.NDirectPrimitive _
  | NoEff.NCall (_, _, _)
  | NoEff.NHandle (_, _)
  | NoEff.NConst _ ->
      n_term
  | NoEff.NFun (NoEff.PNVar _, _, t) -> NoEff.substitute_term subs t
  | NoEff.NFun (NoEff.PNNonbinding, _, t) -> NoEff.substitute_term subs t
  | NoEff.NFun (NoEff.PNConst _, _, t) -> NoEff.substitute_term subs t
  | NoEff.NFun _ -> n_term
  | NoEff.NCast (t, c) -> NoEff.NCast (sub_leafs subs t, c)
  | NoEff.NLetRec (d, t) -> NoEff.NLetRec (d, sub_leafs subs t)
  | NoEff.NLet (n, (p, t)) -> NoEff.NLet (n, (p, sub_leafs subs t))
  | NoEff.NBind (n, (p, t)) -> NoEff.NBind (n, (p, sub_leafs subs t))
  | NoEff.NMatch (trm, lst) ->
      NoEff.NMatch (trm, List.map (fun (p, t) -> (p, sub_leafs subs t)) lst)

(* NoEff-Lift-Fun: a term whose leaves are all functions, such as a [match]
   whose branches are functions, becomes one function whose body is the term
   with the bodies of the functions as its leaves *)
let naive_lambda_lift _state e =
  match get_fun_leafs e with
  | Some leafs -> (
      match leafs with
      | [] -> e
      | (_, (_, ty, _)) :: _ when Config.fires Noeff_lift_fun ->
          let v = NoEff.Variable.fresh "x" in
          let p = NoEff.PNVar v in
          let subs =
            leafs
            |> List.filter_map (fun (x, _) ->
                Option.map
                  (fun x -> (x, NoEff.NVar { variable = v; coercions = [] }))
                  x)
            |> Assoc.of_list
          in
          NoEff.NFun (p, ty, sub_leafs subs e)
      | _ -> e)
  | _ -> e

let rec optimize_ty_coercion state (n_coer : NoEff.n_coercion) =
  reduce_ty_coercion state (optimize_ty_coercion' state n_coer)

and optimize_ty_coercion' state (n_coer : NoEff.n_coercion) =
  match n_coer with
  | NCoerVar _ | NCoerRefl -> n_coer
  | NCoerArrow (n1, n2) ->
      NCoerArrow (optimize_ty_coercion state n1, optimize_ty_coercion state n2)
  | NCoerHandler (n1, n2) ->
      NCoerHandler (optimize_ty_coercion state n1, optimize_ty_coercion state n2)
  | NCoerHandToFun (n1, n2) ->
      NCoerHandToFun
        (optimize_ty_coercion state n1, optimize_ty_coercion state n2)
  | NCoerFunToHand (n1, n2) ->
      NCoerFunToHand
        (optimize_ty_coercion state n1, optimize_ty_coercion state n2)
  | NCoerComp n -> NCoerComp (optimize_ty_coercion state n)
  | NCoerReturn n -> NCoerReturn (optimize_ty_coercion state n)
  | NCoerUnsafe n -> NCoerUnsafe (optimize_ty_coercion state n)
  | NCoerApply (t, lst) ->
      NCoerApply (t, List.map (optimize_ty_coercion state) lst)
  | NCoerTuple lst -> NCoerTuple (List.map (optimize_ty_coercion state) lst)

and reduce_ty_coercion state ty_coer = reduce_ty_coercion' state ty_coer

and reduce_ty_coercion' _state n_coer =
  match n_coer with
  | NoEff.NCoerArrow (NCoerRefl, NCoerRefl)
  | NoEff.NCoerHandler (NCoerRefl, NCoerRefl)
  | NCoerComp NCoerRefl
    when Config.fires Noeff_coer_refl ->
      NCoerRefl
  | (NoEff.NCoerTuple coers | NoEff.NCoerApply (_, coers))
    when List.for_all (fun coer -> coer = NoEff.NCoerRefl) coers
         && Config.fires Noeff_coer_refl ->
      NCoerRefl
  | _ -> n_coer

and optimize_term state (n_term : NoEff.n_term) =
  (* Print.debug "%t" (Term.print_computation n_term); *)
  let n_term' = optimize_term' state n_term in
  let n_term'' = reduce_term state n_term' in
  n_term''

and optimize_term' state (n_term : NoEff.n_term) =
  match n_term with
  | NVar _ | NConst _ | NDirectPrimitive _ -> n_term
  | NTuple ts -> NoEff.NTuple (List.map (optimize_term state) ts)
  | NFun (p, ty, term) -> NFun (p, ty, optimize_term state term)
  | NApplyTerm (t1, t2) ->
      NApplyTerm (optimize_term state t1, optimize_term state t2)
  | NCast (term, coercion) ->
      NCast (optimize_term state term, optimize_ty_coercion state coercion)
  | NReturn term -> NReturn (optimize_term state term)
  | NHandler hnd -> NHandler (optimize_handler state hnd)
  | NLet (term, abs) ->
      NLet (optimize_term state term, optimize_abstraction state abs)
  | NCall (eff, term, abs_with_ty) ->
      NCall
        ( eff,
          optimize_term state term,
          optimize_abstraction_with_ty state abs_with_ty )
  | NBind (term, abs) ->
      NBind (optimize_term state term, optimize_abstraction state abs)
  | NHandle (t1, t2) -> NHandle (optimize_term state t1, optimize_term state t2)
  | NLetRec (abs_lst, term) ->
      NLetRec (optimize_rec_definitions state abs_lst, optimize_term state term)
  | NMatch (term, abs_list) ->
      NMatch
        ( optimize_term state term,
          List.map (optimize_abstraction state) abs_list )
  | NRecord ass ->
      NRecord (Language.Type.Field.Map.map (fun t -> optimize_term state t) ass)
  | NVariant (l, opt_term) ->
      NVariant (l, Option.map (optimize_term state) opt_term)

and optimize_handler state (hnd : NoEff.n_handler) =
  {
    forwarding = hnd.forwarding;
    return_clause = optimize_abstraction_with_ty state hnd.return_clause;
    effect_clauses = Assoc.map (n_abstraction_2_args state) hnd.effect_clauses;
    finally_clause = optimize_abstraction_with_ty state hnd.finally_clause;
  }

and optimize_rec_definitions state defs =
  Assoc.map (fun abs -> optimize_abstraction state abs) defs

and optimize_abstraction state ((pat, term) : NoEff.n_abstraction) =
  (pat, optimize_term state term)

and optimize_abstraction_with_ty state
    ((pat, ty, term) : NoEff.n_abstraction_with_param_ty) =
  let pat, term = optimize_abstraction state (pat, term) in
  (pat, ty, term)

and n_abstraction_2_args state ((pat1, pat2, term) : NoEff.n_abstraction_2_args)
    =
  (pat1, pat2, optimize_term state term)

and beta_reduce state ((pat, trm1) as abs) trm2 =
  let inline () =
    match NoEff.beta_reduce abs trm2 with
    | Some trm -> optimize_term state trm
    | None -> NoEff.NLet (trm2, abs)
  in
  let under_function () =
    List.exists
      (fun x -> NoEff.occurs_under_function x trm1)
      (NoEff.pattern_vars pat)
  in
  match (abstraction_inlinability abs, trm2) with
  | NotPresent, _ when Config.fires Noeff_let_val_unused -> trm1
  | Inlinable, _
    when (is_cheap state trm2 || not (under_function ()))
         && Config.fires Noeff_let_val ->
      inline ()
  (* Inline constants and variables anyway *)
  (* Always inline handlers to optimize them *)
  | _, (NoEff.NVar _ | NoEff.NConst _ | NoEff.NHandler _)
    when Config.fires Noeff_let_val ->
      inline ()
  | _ -> NoEff.NLet (trm2, abs)

and reduce_term' state (n_term : NoEff.n_term) =
  (* Print.debug "Reducing noeff term: %t" (NoEff.print_term n_term); *)
  match n_term with
  | NCast (t, (NCoerReturn NCoerRefl as _c)) when Config.fires Noeff_elim_co_ret
    ->
      NoEff.NReturn t
  | NCast (t, NCoerRefl) when Config.fires Noeff_elim_co -> t
  | NBind (NReturn t, c) when Config.fires Noeff_do_ret -> beta_reduce state c t
  | NLet (e, a) -> beta_reduce state a e
  (* | NFun (p, ty, c) when not (is_fun c) ->
      NoEff.NFun (p, ty, naive_lambda_lift c) *)
  | NLetRec (defs, t) ->
      let defs =
        Assoc.kmap
          (fun (v, (p, c)) ->
            if is_fun c then (v, (p, c)) else (v, (p, naive_lambda_lift state c)))
          defs
      in
      NoEff.NLetRec (defs, t)
  | NFun
      ( PNVar y,
        _,
        NApplyTerm
          ( (NVar { variable = k; _ } as k_var),
            NVar { variable = y'; coercions = [] } ) )
    when y = y' && k <> y && Config.fires Noeff_eta ->
      k_var
  | NApplyTerm (NFun (p, _, c), t) when Config.fires Noeff_app_fun ->
      beta_reduce state (p, c) t
  | NApplyTerm (NLetRec (e, t), t2) when Config.fires Noeff_app_let_rec ->
      NLetRec (e, NApplyTerm (t, t2))
  | NMatch _ -> naive_lambda_lift state n_term
  | _ -> n_term

and reduce_term state n_term =
  let n_term = reduce_term' state n_term in
  n_term

let optimize_top_rec_definitions state defs =
  Assoc.map (fun (params, abs) -> (params, optimize_abstraction state abs)) defs

(* NoEff-Tuple-Param: a recursive function [f (p1, ..., pn) = fun q -> M] whose
   every use is a call [f e1 e2] becomes [f (p1, ..., pn, q) = M], and a call
   [f (e1', ..., en') e2] becomes [f (e1', ..., en', e2)]. OCaml allocates the
   tuple in the first call, but not in the second, where the tuple is the whole
   argument of a known function. Such functions are specialisations for a
   handler whose return clause gives a function, such as a state handler. A
   first argument [e1] that is not a tuple is matched first; it is a value,
   so the order of evaluation does not matter. *)

let is_var f = function
  | NoEff.NVar { variable; coercions = [] } -> variable = f
  | _ -> false

(* Whether [t] uses [f] other than in a call [f e1 e2] *)
let rec other_uses f (t : NoEff.n_term) =
  match t with
  | NApplyTerm (NApplyTerm (g, e1), e2) when is_var f g ->
      other_uses f e1 || other_uses f e2
  | NVar { variable; _ } -> variable = f
  | t -> List.exists (other_uses f) (NoEff.subterms t)

let rec tuple_calls f n (t : NoEff.n_term) =
  match t with
  | NApplyTerm (NApplyTerm (g, e1), e2) when is_var f g -> (
      let e1 = tuple_calls f n e1 and e2 = tuple_calls f n e2 in
      match e1 with
      | NoEff.NTuple es -> NoEff.NApplyTerm (g, NTuple (es @ [ e2 ]))
      | _ ->
          let xs = List.init n (fun _ -> NoEff.Variable.fresh "x") in
          let var x = NoEff.NVar { variable = x; coercions = [] } in
          NLet
            ( e1,
              ( PNTuple (List.map (fun x -> NoEff.PNVar x) xs),
                NApplyTerm (g, NTuple (List.map var xs @ [ e2 ])) ) ))
  | t -> NoEff.map_subterms (tuple_calls f n) t

(* The definitions [defs] after NoEff-Tuple-Param, where [used_outside f]
   tells whether a term outside [defs] uses [f] other than in a full call, and
   the functions [(f, n)] whose calls outside [defs] must change *)
let tuple_param_defs (defs : NoEff.n_rec_definitions) used_outside =
  let bodies = List.map (fun (_, (_, t)) -> t) (Assoc.to_list defs) in
  let changed =
    List.filter_map
      (fun (f, (p, t)) ->
        match (p, t) with
        | NoEff.PNTuple ps, NoEff.NFun _
          when (not (List.exists (other_uses f) bodies))
               && (not (used_outside f))
               && Config.fires Noeff_tuple_param ->
            Some (f, List.length ps)
        | _ -> None)
      (Assoc.to_list defs)
  in
  let calls t = List.fold_left (fun t (f, n) -> tuple_calls f n t) t changed in
  let defs =
    Assoc.kmap
      (fun (f, (p, t)) ->
        match (List.mem_assoc f changed, p, t) with
        | true, NoEff.PNTuple ps, NoEff.NFun (q, _, m) ->
            (f, (NoEff.PNTuple (ps @ [ q ]), calls m))
        | _ -> (f, (p, calls t)))
      defs
  in
  (defs, calls)

let rec tuple_params_term (t : NoEff.n_term) =
  match NoEff.map_subterms tuple_params_term t with
  | NLetRec (defs, body) ->
      let defs, calls = tuple_param_defs defs (fun f -> other_uses f body) in
      NLetRec (defs, calls body)
  | t -> t

let cmd_terms = function
  | NoEff.Term (_, t) -> [ t ]
  | TopLet defs -> List.map (fun (_, _, t) -> t) defs
  | TopLetRec defs -> List.map (fun (_, (_, (_, t))) -> t) (Assoc.to_list defs)
  | DefEffect _ | TyDef _ -> []

let map_cmd f = function
  | NoEff.Term (ws, t) -> NoEff.Term (ws, f t)
  | TopLet defs -> TopLet (List.map (fun (p, ws, t) -> (p, ws, f t)) defs)
  | TopLetRec defs ->
      TopLetRec (Assoc.map (fun (ws, (p, t)) -> (ws, (p, f t))) defs)
  | cmd -> cmd

(* A top-level name that the source cannot mention, such as that of a shared
   specialisation. Only such functions change at the top level, so that the
   functions of the source keep their types for the code that calls them. *)
let is_internal f = NoEff.Variable.fold (fun name _ -> name.[0] = '$') f

(* NoEff-Tuple-Param for the whole program [cmds], in order *)
let rec tuple_params cmds =
  match cmds with
  | [] -> []
  | cmd :: cmds -> (
      match map_cmd tuple_params_term cmd with
      | TopLetRec defs ->
          let mine, others =
            List.partition
              (fun (f, (ws, _)) -> ws = [] && is_internal f)
              (Assoc.to_list defs)
          in
          let later = List.concat_map cmd_terms cmds in
          let outside = List.map (fun (_, (_, (_, t))) -> t) others @ later in
          let mine, calls =
            tuple_param_defs
              (Assoc.of_list (List.map (fun (f, (_, abs)) -> (f, abs)) mine))
              (fun f -> List.exists (other_uses f) outside)
          in
          let defs =
            Assoc.of_list
              (List.map (fun (f, abs) -> (f, ([], abs))) (Assoc.to_list mine)
              @ List.map
                  (fun (f, (ws, (p, t))) -> (f, (ws, (p, calls t))))
                  others)
          in
          NoEff.TopLetRec defs :: tuple_params (List.map (map_cmd calls) cmds)
      | cmd -> cmd :: tuple_params cmds)
