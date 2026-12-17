(* The runtime of the code that Eff generates for OCaml 5 handlers, which the
   backend copies to the start of each generated file. The code is the same
   NoEff as for plain OCaml, but a computation runs in direct style: it
   performs its operations as OCaml effects, so it has the type of its result.
   A handler takes its computation as a thunk. *)

type empty = |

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
