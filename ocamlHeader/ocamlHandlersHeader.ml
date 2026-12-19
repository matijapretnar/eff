(* The runtime of the code that Eff generates for OCaml 5 handlers, which the
   backend copies to the start of each generated file. The generated code is
   the same as for plain OCaml, and [ocamlHeader.ml] explains the names. Here,
   a computation runs in direct style: it performs its operations as OCaml
   effects, so it has the type of its result. *)

type empty = |
type 'a computation = 'a

let[@inline] value x = x
let[@inline] call op k = k (Effect.perform op)

(* With flambda, [c >>= fun x -> e] becomes [let x = c in e], with no
   closure. *)
let[@inline] ( >>= ) c k = k c

type ('a, 'b) continuation = ('a, 'b) Effect.Deep.continuation

let[@inline] resume k y = Effect.Deep.continue k y

(* An OCaml continuation may be resumed only once, so a clause that may
   resume its continuation more than once resumes a copy. *)
let[@inline] resume_copy k y =
  Effect.Deep.continue (Multicont.Deep.clone_continuation k) y

(* [forward] performs the operation again, outside the handler, and resumes
   the continuation with the result. *)
let[@inline] forward op k = Effect.Deep.continue k (Effect.perform op)

type ('a, 'b) handler_clauses = {
  value_clause : 'a -> 'b;
  effect_clauses : 'c. 'c Effect.t -> ('c, 'b) continuation -> 'b;
}

(* The printer prints the handlers of a program in the syntax of OCaml 5,
   which is faster, so only the top-level handler uses [handler]. *)
let handler h finally_clause comp =
  finally_clause
    (match comp () with
    | x -> h.value_clause x
    | effect op, k -> h.effect_clauses op k)

let closed_handler = handler

let ( ** ) =
  let rec pow a =
    Stdlib.(
      function
      | 0 -> 1
      | 1 -> a
      | n ->
          let b = pow a (n / 2) in
          b * b * if n mod 2 = 0 then 1 else a)
  in
  pow

let string_length _ = assert false
let to_string _ = assert false
let coer_refl_ty term = term
let coer_computation coer comp = coer comp
let coer_return coer term = coer term
let coer_unsafe coer term = coer term
let force_unsafe term = term
let coer_tuple_2 (c1, c2) (a1, a2) = (c1 a1, c2 a2)
let coer_tuple_3 (c1, c2, c3) (a1, a2, a3) = (c1 a1, c2 a2, c3 a3)
let coer_tuple_4 (c1, c2, c3, c4) (a1, a2, a3, a4) = (c1 a1, c2 a2, c3 a3, c4 a4)

let coer_tuple_5 (c1, c2, c3, c4, c5) (a1, a2, a3, a4, a5) =
  (c1 a1, c2 a2, c3 a3, c4 a4, c5 a5)

let coer_arrow coer1 coer2 f x = coer2 (f (coer1 x))
let coer_handler coer1 coer2 h c = coer2 (h (fun () -> coer1 (c ())))
let coer_hand_to_fun coer1 coer2 h x = coer2 (h (fun () -> coer1 x))
let coer_fun_to_hand coer1 coer2 f c = coer2 (f (coer1 (c ())))
let coer_list coer = List.map coer
let coer_option coer = Option.map coer
