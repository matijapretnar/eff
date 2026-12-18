open Utils
(** Syntax of the NoEff language **)

open Language
module Variable = Symbol.Make (Symbol.String)

type n_type =
  (* Might remove this later to drop all polymorphism *)
  | NTyParam of Type.TyParam.t
  | NTyTuple of n_type list
  | NTyArrow of n_type * n_type
  | NTyHandler of n_type * n_type
  | NTyComp of n_type
  | NTyApply of Language.TyName.t * n_type list
  | NTyBasic of Const.ty

and n_coerty = n_type * n_type

type n_coercion =
  | NCoerVar of Type.TyCoercionParam.t
  | NCoerRefl
  | NCoerArrow of n_coercion * n_coercion
  | NCoerHandler of n_coercion * n_coercion
  | NCoerHandToFun of n_coercion * n_coercion
  | NCoerFunToHand of n_coercion * n_coercion
  | NCoerComp of n_coercion
  | NCoerReturn of n_coercion
  | NCoerUnsafe of n_coercion
  | NCoerApply of Language.TyName.t * n_coercion list
  | NCoerTuple of n_coercion list

type variable = Variable.t
type n_effect = Effect.t * (n_type * n_type)

type n_pattern =
  | PNVar of variable
  | PNAs of n_pattern * variable
  | PNTuple of n_pattern list
  | PNRecord of n_pattern Type.Field.Map.t
  | PNVariant of Type.Label.t * n_pattern option
  | PNConst of Const.t
  | PNNonbinding

let rec pattern_vars pat =
  match pat with
  | PNVar x -> [ x ]
  | PNAs (p, x) -> x :: pattern_vars p
  | PNTuple lst -> List.flatten (List.map pattern_vars lst)
  | PNRecord lst ->
      List.flatten (List.map pattern_vars (Type.Field.Map.values lst))
  | PNVariant (_, None) -> []
  | PNVariant (_, Some p) -> pattern_vars p
  | PNConst _ -> []
  | PNNonbinding -> []

type n_term =
  | NVar of { variable : variable; coercions : n_coercion list }
  | NTuple of n_term list
  | NFun of n_abstraction_with_param_ty
  | NApplyTerm of n_term * n_term
  | NCast of n_term * n_coercion
  | NReturn of n_term
  | NHandler of n_handler
  | NLet of n_term * n_abstraction
  | NCall of n_effect * n_term * n_abstraction_with_param_ty
  | NBind of n_term * n_abstraction
  | NHandle of n_term * n_term
  | NConst of Const.t
  | NLetRec of n_rec_definitions * n_term
  | NMatch of n_term * n_abstraction list
  | NRecord of n_term Type.Field.Map.t
  | NVariant of Type.Label.t * n_term option
  | NDirectPrimitive of Language.Primitives.primitive_value

and n_handler = {
  forwarding : bool;
      (** The paper's two forms of NoEff handler. A forwarding handler ends with
          [fwd], and its clauses return computations. A closed handler has no
          [fwd], and its clauses return any type. *)
  effect_clauses : (n_effect, n_abstraction_2_args) Assoc.t;
  return_clause : n_abstraction_with_param_ty;
  finally_clause : n_abstraction_with_param_ty;
}

and n_abstraction = n_pattern * n_term
and n_abstraction_with_param_ty = n_pattern * n_type * n_term
and n_abstraction_2_args = n_pattern * n_pattern * n_term
and n_rec_definitions = (variable, n_abstraction) Assoc.t

type n_top_rec_definitions =
  (variable, Type.TyCoercionParam.t list * n_abstraction) Assoc.t

type n_tydef =
  | TyDefRecord of n_type Type.Field.Map.t
  | TyDefSum of n_type option Type.Field.Map.t
  | TyDefInline of n_type

type cmd =
  | Term of Type.TyCoercionParam.t list * n_term
  | TopLet of (n_pattern * Type.TyCoercionParam.t list * n_term) list
  | TopLetRec of n_top_rec_definitions
  | DefEffect of n_effect
  | TyDef of (Language.TyName.t * (Type.TyParam.t list * n_tydef)) list

let occurrences x (inside, outside) =
  let count ys = List.length (List.filter (fun y -> x = y) ys) in
  (count inside, count outside)

let pattern_match p e =
  let rec extend_subst p e sbst =
    match (p, e) with
    | PNVar x, _ -> Some (Assoc.update x e sbst)
    | PNAs (p, x), _ ->
        Option.bind (extend_subst p e sbst) (fun sbst ->
            Some (Assoc.update x e sbst))
    | PNNonbinding, _ -> Some sbst
    | PNTuple ps, NTuple es ->
        List.fold_right2
          (fun p e sbst -> Option.bind sbst (fun sbst -> extend_subst p e sbst))
          ps es (Some sbst)
    | PNRecord ps, NRecord es ->
        let rec extend_record ps es sbst =
          match (sbst, ps) with
          | None, _ -> None
          | Some sbst, [] -> Some sbst
          | Some sbst, (f, p) :: ps ->
              let e = List.assoc f es in
              extend_record ps es (extend_subst p e sbst)
        in
        extend_record
          (Type.Field.Map.bindings ps)
          (Type.Field.Map.bindings es)
          (Some sbst)
    | PNVariant (lbl, None), NVariant (lbl', None) when lbl = lbl' -> Some sbst
    | PNVariant (lbl, Some p), NVariant (lbl', Some e) when lbl = lbl' ->
        extend_subst p e sbst
    | PNConst c, NConst c' when Const.equal c c' -> Some sbst
    | _, _ -> None
  in
  extend_subst p e Assoc.empty

(* Substitutions *)

let rec substitute_term sbst n_term =
  match n_term with
  | NVar x -> (
      match Assoc.lookup x.variable sbst with
      | Some e' ->
          assert (x.coercions = []);
          e'
      | None -> n_term)
  | NTuple t -> NTuple (List.map (substitute_term sbst) t)
  | NFun a -> NFun (substitute_abstraction_with_ty sbst a)
  | NApplyTerm (t1, t2) ->
      NApplyTerm ((substitute_term sbst) t1, (substitute_term sbst) t2)
  | NCast (t, c) -> NCast ((substitute_term sbst) t, c)
  | NReturn t -> NReturn ((substitute_term sbst) t)
  | NHandler h -> NHandler (substitue_handler sbst h)
  | NLet (t, a) -> NLet ((substitute_term sbst) t, substitute_abstraction sbst a)
  | NCall (eff, t, a) ->
      NCall
        (eff, (substitute_term sbst) t, substitute_abstraction_with_ty sbst a)
  | NBind (t, a) ->
      NBind ((substitute_term sbst) t, substitute_abstraction sbst a)
  | NHandle (t1, t2) ->
      NHandle ((substitute_term sbst) t1, (substitute_term sbst) t2)
  | NConst _ -> n_term
  | NLetRec (lst, t) ->
      NLetRec
        ( Assoc.map (fun abs -> substitute_abstraction sbst abs) lst,
          (substitute_term sbst) t )
  | NMatch (t, abs) ->
      NMatch
        ((substitute_term sbst) t, List.map (substitute_abstraction sbst) abs)
  | NRecord recs -> NRecord (Type.Field.Map.map (substitute_term sbst) recs)
  | NVariant (lbl, a) -> NVariant (lbl, Option.map (substitute_term sbst) a)
  | NDirectPrimitive _ as t -> t

and substitute_abstraction sbst (p, c) = (p, substitute_term sbst c)

and substitute_abstraction_with_ty sbst (p, ty, c) =
  (p, ty, substitute_term sbst c)

and substitute_abstraction2 sbst (p1, p2, c) = (p1, p2, (substitute_term sbst) c)

and substitue_handler sbst
    { forwarding; effect_clauses; return_clause; finally_clause } =
  {
    forwarding;
    return_clause = substitute_abstraction_with_ty sbst return_clause;
    effect_clauses = Assoc.map (substitute_abstraction2 sbst) effect_clauses;
    finally_clause = substitute_abstraction_with_ty sbst finally_clause;
  }

let beta_reduce (pat, trm2) trm1 =
  (* let { term = pat, trm2; _ } = refresh_abstraction Assoc.empty abs in *)
  let sub = pattern_match pat trm1 in
  Option.map (fun sub -> substitute_term sub trm2) sub

(* Free variables *)

let ( @@@ ) occur1 occur2 =
  Variable.Map.merge
    (fun _ oc1 oc2 ->
      Some (Option.value ~default:0 oc1 + Option.value ~default:0 oc2))
    occur1 occur2

let ( --- ) occur bound =
  Variable.Map.filter (fun x _ -> not (List.mem x bound)) occur

let concat_vars vars = List.fold_right ( @@@ ) vars Variable.Map.empty

let rec free_vars = function
  | NVar v -> Variable.Map.singleton v.variable 1
  | NTuple l -> concat_vars (List.map free_vars l)
  | NFun abs -> free_vars_abs_with_ty abs
  | NHandle (t1, t2) | NApplyTerm (t1, t2) -> free_vars t1 @@@ free_vars t2
  | NCast (t, _) -> free_vars t
  | NReturn t -> free_vars t
  | NHandler h -> free_vars_handler h
  | NLet (e, a) -> free_vars e @@@ free_vars_abs a
  | NCall (_, e, a) -> free_vars e @@@ free_vars_abs_with_ty a
  | NBind (e, a) -> free_vars e @@@ free_vars_abs a
  | NConst _ | NDirectPrimitive _ -> Variable.Map.empty
  | NLetRec (li, c1) ->
      let xs, vars =
        List.fold_right
          (fun (x, abs) (xs, vars) -> (x :: xs, free_vars_abs abs @@@ vars))
          (Assoc.to_list li)
          ([], free_vars c1)
      in
      vars --- xs
  | NMatch (e, l) -> free_vars e @@@ concat_vars (List.map free_vars_abs l)
  | NRecord r -> Type.Field.Map.values r |> List.map free_vars |> concat_vars
  | NVariant (_, e) -> Option.default_map Variable.Map.empty free_vars e

and free_vars_handler h =
  free_vars_abs_with_ty h.return_clause
  @@@ free_vars_abs_with_ty h.finally_clause
  @@@ (Assoc.values_of h.effect_clauses
      |> List.map free_vars_abs2 |> concat_vars)

and free_vars_abs (p, c) = free_vars c --- pattern_vars p
and free_vars_abs_with_ty (p, _ty, c) = free_vars_abs (p, c)

and free_vars_abs2 (p1, p2, c) =
  free_vars c --- pattern_vars p2 --- pattern_vars p1

let subterms = function
  | NVar _ | NConst _ | NDirectPrimitive _ -> []
  | NTuple ts -> ts
  | NFun (_, _, t) | NCast (t, _) | NReturn t -> [ t ]
  | NApplyTerm (t1, t2) | NHandle (t1, t2) -> [ t1; t2 ]
  | NLet (t1, (_, t2)) | NBind (t1, (_, t2)) | NCall (_, t1, (_, _, t2)) ->
      [ t1; t2 ]
  | NHandler
      { effect_clauses; return_clause = _, _, t1; finally_clause = _, _, t2; _ }
    ->
      t1 :: t2
      :: List.map (fun (_, (_, _, t)) -> t) (Assoc.to_list effect_clauses)
  | NLetRec (defs, t) ->
      t :: List.map (fun (_, (_, t)) -> t) (Assoc.to_list defs)
  | NMatch (t, cases) -> t :: List.map snd cases
  | NRecord r -> Type.Field.Map.values r
  | NVariant (_, t) -> Option.to_list t

(* [t] with [f] applied to its immediate subterms, those of [subterms] *)
let map_subterms f = function
  | (NVar _ | NConst _ | NDirectPrimitive _) as t -> t
  | NTuple ts -> NTuple (List.map f ts)
  | NFun (p, ty, t) -> NFun (p, ty, f t)
  | NCast (t, c) -> NCast (f t, c)
  | NReturn t -> NReturn (f t)
  | NApplyTerm (t1, t2) -> NApplyTerm (f t1, f t2)
  | NHandle (t1, t2) -> NHandle (f t1, f t2)
  | NLet (t1, (p, t2)) -> NLet (f t1, (p, f t2))
  | NBind (t1, (p, t2)) -> NBind (f t1, (p, f t2))
  | NCall (eff, t1, (p, ty, t2)) -> NCall (eff, f t1, (p, ty, f t2))
  | NHandler h ->
      let p1, ty1, t1 = h.return_clause and p2, ty2, t2 = h.finally_clause in
      NHandler
        {
          h with
          return_clause = (p1, ty1, f t1);
          finally_clause = (p2, ty2, f t2);
          effect_clauses =
            Assoc.map (fun (x, k, t) -> (x, k, f t)) h.effect_clauses;
        }
  | NLetRec (defs, t) -> NLetRec (Assoc.map (fun (p, t) -> (p, f t)) defs, f t)
  | NMatch (t, cases) -> NMatch (f t, List.map (fun (p, t) -> (p, f t)) cases)
  | NRecord r -> NRecord (Type.Field.Map.map f r)
  | NVariant (lbl, t) -> NVariant (lbl, Option.map f t)

(* Whether [x] occurs in the body of a function in [t]. The body may run many
   times, so inlining a computation there may repeat it. *)
let rec occurs_under_function x t =
  let occurs t = Variable.Map.mem x (free_vars t) in
  match t with
  | NFun _ | NHandler _ -> occurs t
  | NLetRec (defs, body) ->
      List.exists
        (fun (_, a) -> Variable.Map.mem x (free_vars_abs a))
        (Assoc.to_list defs)
      || occurs_under_function x body
  | t -> List.exists (occurs_under_function x) (subterms t)

(********************** PRINT FUNCTIONS **********************)

let rec print_type ?max_level ty ppf =
  let print ?at_level = Print.print ?max_level ?at_level ppf in
  match ty with
  | NTyParam x -> Type.TyParam.print x ppf
  | NTyTuple [] -> print "unit"
  | NTyTuple tys -> Print.tuple print_type tys ppf
  | NTyArrow (t1, t2) -> print "%t -> %t" (print_type t1) (print_type t2)
  | NTyHandler (t1, t2) -> print "%t ==> %t" (print_type t1) (print_type t2)
  | NTyComp t -> print "Comp %t" (print_type t)
  | NTyApply (t, []) -> print "%t" (Language.TyName.print t)
  | NTyApply (t, [ s ]) ->
      print ~at_level:1 "%t %t"
        (print_type ~max_level:1 s)
        (Language.TyName.print t)
  | NTyApply (t, ts) ->
      print ~at_level:1 "(%t) %t"
        (Print.sequence ", " print_type ts)
        (Language.TyName.print t)
  | NTyBasic t -> print "%t" (Const.print_ty t)

and print_coerty ?max_level (t1, t2) ppf =
  let print ?at_level = Print.print ?max_level ?at_level ppf in
  print "%t <= %t" (print_type t1) (print_type t2)

let rec print_coercion ?max_level coer ppf =
  let print ?at_level = Print.print ?max_level ?at_level ppf in
  match coer with
  | NCoerVar x -> Type.TyCoercionParam.print x ppf
  | NCoerRefl -> print "<>"
  | NCoerArrow (c1, c2) ->
      print "(%t -> %t)" (print_coercion c1) (print_coercion c2)
  | NCoerHandler (c1, c2) ->
      print "(%t ==> %t)" (print_coercion c1) (print_coercion c2)
  | NCoerHandToFun (c1, c2) ->
      print "(handToFun %t %t)" (print_coercion c1) (print_coercion c2)
  | NCoerFunToHand (c1, c2) ->
      print "(funToHand %t %t)" (print_coercion c1) (print_coercion c2)
  | NCoerComp c -> print "(Comp %t)" (print_coercion c)
  | NCoerReturn c -> print "(return %t)" (print_coercion c)
  | NCoerUnsafe c -> print "(unsafe %t)" (print_coercion c)
  | NCoerTuple _ls -> print "tuplecoer"
  | NCoerApply (_ty_name, _cs) -> print "applycoer"

let print_variable = Language.Term.Variable.print ~safe:true

let rec print_pattern ?max_level p ppf =
  let print ?at_level = Print.print ?max_level ?at_level ppf in
  match p with
  | PNVar var -> print "%t" (print_variable var)
  | PNAs (_pat, var) ->
      print "As %t = %t" (print_variable var) (print_pattern p)
  | PNTuple ps -> Print.tuple print_pattern ps ppf
  | PNRecord recs ->
      Print.record Type.Field.print print_pattern
        (Type.Field.Map.bindings recs)
        ppf
  | PNVariant (l, Some t) ->
      print "Variant %t %t" (Type.Label.print l) (print_pattern t)
  | PNVariant (l, None) -> print "Variant %t" (Type.Label.print l)
  | PNConst c -> Const.print c ppf
  | PNNonbinding -> print "_"

let rec print_term ?max_level t ppf =
  let print ?at_level = Print.print ?max_level ?at_level ppf in
  match t with
  | NVar x -> print "%t" (print_variable x.variable)
  | NTuple ts -> Print.tuple print_term ts ppf
  | NFun abs -> print_abstraction_with_param_ty abs ppf
  | NApplyTerm (t1, t2) ->
      print ~at_level:1 "((%t)@ (%t))"
        (print_term ~max_level:1 t1)
        (print_term ~max_level:0 t2)
  | NCast (t, coer) -> print "(%t) |> [%t]" (print_term t) (print_coercion coer)
  | NReturn t -> print "return %t" (print_term t)
  | NHandler h ->
      print
        "{@[<hov> value_clause = (@[fun %t@]);@ effect_clauses = (fun (type a) \
         (type b) (x : (a, b) effect) ->\n\
        \             ((match x with %t) : a -> (b -> _ computation) -> _ \
         computation)) @]}"
        (print_abstraction_with_param_ty h.return_clause)
        (print_effect_clauses (Assoc.to_list h.effect_clauses))
  | NLet (t1, (t2, t3)) ->
      print "let (%t = (%t)) in (%t)" (print_pattern t2) (print_term t1)
        (print_term t3)
  | NCall (eff, t, abs) ->
      print ~at_level:1 "call (%t) (%t) ((@[fun %t@]))" (print_effect eff)
        (print_term ~max_level:0 t)
        (print_abstraction_with_param_ty abs)
  | NBind (t, abs) ->
      print ~at_level:2 "@[<hov>%t@ >>=@ @[fun %t@]@]"
        (print_term ~max_level:0 t)
        (print_abstraction abs)
  | NHandle (t, h) ->
      print ~at_level:1 "handle %t %t"
        (print_term ~max_level:0 t)
        (print_term ~max_level:0 h)
  | NConst c -> Const.print c ppf
  | NLetRec (lst, t) ->
      print ~at_level:2 "let rec @[<hov>%t@] in %t"
        (Print.sequence " and " print_let_rec_abstraction (Assoc.to_list lst))
        (print_term t)
  | NMatch (t, lst) ->
      print ~at_level:2 "(match %t with @[<v>| %t@])" (print_term t)
        (Print.sequence "@, | " print_abstraction lst)
  | NRecord recs ->
      Print.record Type.Field.print print_term
        (Type.Field.Map.bindings recs)
        ppf
  | NVariant (l, Some t) ->
      print "Variant %t %t" (Type.Label.print l) (print_term t)
  | NVariant (l, None) -> print "Variant %t" (Type.Label.print l)
  | NDirectPrimitive p ->
      print "DirectPrimitive (%s)" (Language.Primitives.primitive_value_name p)

and print_let_rec_abstraction (f, abs) ppf =
  (* We're printing only local let-recs *)
  Format.fprintf ppf "%t %t" (print_variable f) (print_let_abstraction abs)

and print_let_abstraction (t1, t2) ppf =
  Format.fprintf ppf "%t = %t" (print_pattern t1) (print_term t2)

and print_effect_clauses eff_clauses ppf =
  let print ?at_level = Print.print ?at_level ppf in
  match eff_clauses with
  | [] -> print "| eff' -> fun arg k -> Call (eff', arg, k)"
  | ((_ as eff), a2) :: cases ->
      print ~at_level:1 "| %t -> %t %t" (print_effect eff)
        (print_abstraction2 a2)
        (print_effect_clauses cases)

and print_effect (eff, _) ppf = Print.print ppf "Effect_%t" (Effect.print eff)

and print_abstraction (t1, t2) ppf =
  Format.fprintf ppf "%t ->@;<1 2> %t" (print_pattern t1) (print_term t2)

and print_abstraction_with_param_ty (t1, ty, t2) ppf =
  Format.fprintf ppf "%t:%t ->@;<1 2> %t" (print_pattern t1) (print_type ty)
    (print_term t2)

and print_abstraction2 (t1, t2, t3) ppf =
  Format.fprintf ppf "(fun %t %t -> %t)" (print_pattern t1) (print_pattern t2)
    (print_term t3)
