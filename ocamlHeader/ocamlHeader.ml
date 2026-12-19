(* The runtime of the code that Eff generates for plain OCaml. The generated
   code uses only the names below, so another runtime, such as the one in
   [ocamlHandlersHeader.ml], can give them a different representation. Here, a
   computation is a tree of operation calls (the free monad). *)

type empty

(* Operations are constructors of an extensible type, as for OCaml 5 effects.
   The type has the same name as the type of OCaml 5, so the generated code is
   the same for both runtimes. *)
module Effect = struct
  type _ t = ..
end

type 'a computation =
  | Value : 'a -> 'a computation
  | Call : 'b Effect.t * ('b -> 'a computation) -> 'a computation

let[@inline] value x = Value x
let[@inline] call op k = Call (op, k)

let rec ( >>= ) (c : 'a computation) (f : 'a -> 'b computation) =
  match c with Value x -> f x | Call (op, k) -> Call (op, fun y -> k y >>= f)

(* An effect clause gets the operation and its continuation. It resumes the
   continuation with [resume], or with [resume_copy] if it may resume it more
   than once, and it passes an operation that it does not handle to [forward].
   Here, a continuation is a function, so [resume] and [resume_copy] are the
   same. *)
type ('a, 'b) continuation = 'a -> 'b

let[@inline] resume k y = k y
let[@inline] resume_copy k y = k y
let[@inline] forward op k = Call (op, k)

type ('a, 'b) handler_clauses = {
  value_clause : 'a -> 'b;
  effect_clauses : 'c. 'c Effect.t -> ('c, 'b) continuation -> 'b;
}

let rec handle h = function
  | Value x -> h.value_clause x
  | Call (op, k) -> h.effect_clauses op (fun y -> handle h (k y))

(* A handler takes its computation as a thunk, so that a runtime in direct
   style can install the handler before the computation runs. *)
let handler h finally_clause comp = handle h (comp ()) >>= finally_clause

(* A handler with no forwarding case: its clauses return any type. *)
let closed_handler h finally_clause comp = finally_clause (handle h (comp ()))

let rec lift (f : 'a -> 'b) : 'a computation -> 'b computation = function
  | Value x -> Value (f x)
  | Call (op, k) -> Call (op, fun y -> lift f (k y))

let run = function Value x -> x | Call (_, _) -> failwith "Uncaught effect"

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
let lift_unary f x = Value (f x)
let lift_binary f x = Value (fun y -> Value (f x y))
let coer_refl_ty term = term

let rec coer_computation coer comp =
  match comp with
  | Value t -> Value (coer t)
  | Call (op, k) -> Call (op, fun x -> coer_computation coer (k x))

let coer_return coer term = Value (coer term)

let coer_unsafe coer = function
  | Value v -> coer v
  | Call (_, _) -> failwith "Unsafe coercion"

let force_unsafe = function
  | Value v -> v
  | Call (_, _) -> failwith "Unsafe value force"

(* Manual tuple coercions, one way to do this a bit better is to use GADT and map over them *)

let coer_tuple_2 (c1, c2) (a1, a2) = (c1 a1, c2 a2)
let coer_tuple_3 (c1, c2, c3) (a1, a2, a3) = (c1 a1, c2 a2, c3 a3)
let coer_tuple_4 (c1, c2, c3, c4) (a1, a2, a3, a4) = (c1 a1, c2 a2, c3 a3, c4 a4)

let coer_tuple_5 (c1, c2, c3, c4, c5) (a1, a2, a3, a4, a5) =
  (c1 a1, c2 a2, c3 a3, c4 a4, c5 a5)

(* This should be enough *)

let coer_arrow coer1 coer2 f x = coer2 (f (coer1 x))
let coer_handler coer1 coer2 h c = coer2 (h (fun () -> coer1 (c ())))
let coer_hand_to_fun coer1 coer2 h x = coer2 (h (fun () -> Value (coer1 x)))

(* As in the paper, undefined on an operation call: the function it coerces
   handles no operations. *)
let coer_fun_to_hand coer1 coer2 f c =
  match c () with
  | Value t -> coer2 (f (coer1 t))
  | Call (_, _) -> failwith "Unsafe coercion"

let coer_list coer = List.map coer
let coer_option coer = Option.map coer
