  $ for f in codegen/*.eff
  > do
  >   echo "======================================================================"
  >   echo $f
  >   echo "----------------------------------------------------------------------"
  >   ../eff.exe --no-stdlib --compile-plain-ocaml --no-header $f | sed -E 's/_[0-9]+//g' | sed -E "s/'ty[0-9]+/'ty/g" > $f.ml
  >   ocamlformat --enable-outside-detected-project $f.ml
  > done
  ======================================================================
  codegen/application_red.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  ;;
  
  _top_handler (fun () -> value (3 * 2))
  ======================================================================
  codegen/break-split.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Decide : unit -> bool Effect.t
  
  let _two = 2
  let two = _two
  let _three = 3
  let three = _three;;
  
  _top_handler (fun () ->
      value
        (let rec _f _x =
           let _k = fun (_y : bool) -> if _y then 2 else 3 in
           _k true + _k false
         in
         _f ()))
  ======================================================================
  codegen/capability_benchmarks.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += TripleFlip : unit -> bool Effect.t
  type _ Effect.t += TripleFail : unit -> empty Effect.t
  
  type triple_int_list =
    | TripleCons of ((int * int * int) * triple_int_list)
    | TripleNil
  
  let rec _op (* @ *) _x (_ys : triple_int_list) =
    begin match _x with
    | TripleNil -> _ys
    | TripleCons (_x, _xs) -> TripleCons (_x, _op (* @ *) _xs _ys)
    end
  
  let _op (* @ *) = _op (* @ *)
  
  let _testTriple =
   fun (_n : int) (_s : int) ->
    let rec _choice _x =
      if _x < 1 then TripleNil
      else
        let _k =
         fun (_y : bool) ->
          if _y then
            let rec _choice _x =
              if _x < 1 then TripleNil
              else
                let _k =
                 fun (_y : bool) ->
                  if _y then
                    let rec _choice _x =
                      if _x < 1 then TripleNil
                      else
                        let _k =
                         fun (_y : bool) ->
                          if _y then
                            if _x + _x + _x = _s then
                              TripleCons ((_x, _x, _x), TripleNil)
                            else TripleNil
                          else _choice (_x - 1)
                        in
                        _op (* @ *) (_k true) (_k false)
                    in
                    _choice (_x - 1)
                  else _choice (_x - 1)
                in
                _op (* @ *) (_k true) (_k false)
            in
            _choice (_x - 1)
          else _choice (_x - 1)
        in
        _op (* @ *) (_k true) (_k false)
    in
    _choice _n
  
  let testTriple = _testTriple
  let _handleTripleWrap = fun ((_x, _y) : int * int) -> _testTriple _x _y
  let handleTripleWrap = _handleTripleWrap
  
  type queen = int * int
  type queen_list = Nil | Cons of ((int * int) * queen_list)
  type queen_list_list = QNil | QCons of (queen_list * queen_list_list)
  type intlist = End | Lst of (int * intlist)
  type option = Some of queen_list | None
  type _ Effect.t += Select : intlist -> int Effect.t
  
  let rec _filter _x (_x : intlist) =
    begin match _x with
    | End -> value End
    | Lst (_x, _xs) ->
        _x _x >>= fun _b ->
        if _b then _filter _x _xs >>= fun _b -> value (Lst (_x, _b))
        else _filter _x _xs
    end
  
  let filter = _filter
  
  let rec _forall _x (_x : queen_list) =
    begin match _x with
    | Nil -> value true
    | Cons (_x, _xs) ->
        _x _x >>= fun _b -> if _b then _forall _x _xs else value false
    end
  
  let forall = _forall
  
  let _no_attack =
   fun ((_x, _y) : int * int) ((_x', _y') : int * int) ->
    _x <> _x' && _y <> _y' && abs (_x - _x') <> abs (_y - _y')
  
  let no_attack = _no_attack
  
  let _available =
   fun (_x : int) (_qs : queen_list) (_l : intlist) ->
    coer_arrow
      (coer_arrow coer_refl_ty (coer_return coer_refl_ty))
      (coer_arrow coer_refl_ty force_unsafe)
      _filter
      (fun (_y : int) ->
        coer_arrow
          (coer_arrow coer_refl_ty (coer_return coer_refl_ty))
          (coer_arrow coer_refl_ty force_unsafe)
          _forall
          (_no_attack (_x, _y))
          _qs)
      _l
  
  let available = _available
  
  let _find_solution =
   fun (_n : int) ->
    let rec _init _x (_acc : intlist) =
      if _x = 0 then _acc else _init (_x - 1) (Lst (_x, _acc))
    in
    let rec _init _x =
      let ____l =
        let _acc = End in
        if _x = 0 then _acc else _init (_x - 1) (Lst (_x, _acc))
      in
      let rec _place (_x, _qs) =
        if _x = _n + 1 then Some _qs
        else
          let rec _loop _x (_x : intlist) =
            begin match _x with
            | End -> None
            | Lst (_x, _xs) ->
                begin match _x _x with None -> _loop _x _xs | Some _x -> Some _x
                end
            end
          in
          _loop
            (fun (_y : int) -> _place (_x + 1, Cons ((_x, _y), _qs)))
            (coer_arrow
               (coer_arrow coer_refl_ty (coer_return coer_refl_ty))
               (coer_arrow coer_refl_ty force_unsafe)
               _filter
               (fun (_y : int) ->
                 coer_arrow
                   (coer_arrow coer_refl_ty (coer_return coer_refl_ty))
                   (coer_arrow coer_refl_ty force_unsafe)
                   _forall
                   (_no_attack (_x, _y))
                   _qs)
               ____l)
      in
      _place (1, Nil)
    in
    _init _n
  
  let find_solution = _find_solution
  
  let _queens_all =
   fun (_number_of_queens : int) -> _find_solution _number_of_queens
  
  let queens_all = _queens_all
  
  type _ Effect.t += CountPut : int -> unit Effect.t
  type _ Effect.t += CountGet : unit -> int Effect.t
  
  let rec _count _x =
    call (CountGet ()) (fun (_y : int) ->
        if _y = 0 then value _y
        else
          call (CountPut (_y - 1)) (fun (_y : unit) -> value _y) >>= fun _ ->
          _count ())
  
  let count = _count
  
  let rec _handled_count _x (_s : int) =
    if _s = 0 then _s else _handled_count () (_s - 1)
  
  let _handled_count = _handled_count
  let _testCount = fun (_m : int) -> _handled_count () _m
  let testCount = _testCount
  
  type _ Effect.t += GeneratorPut : int -> unit Effect.t
  type _ Effect.t += GeneratorGet : unit -> int Effect.t
  type _ Effect.t += GeneratorYield : int -> unit Effect.t
  
  let _testGenerator =
   fun (_n : int) ->
    let rec _generateFromTo (_l, _u) (_x : int) =
      if _l > _u then _x else _generateFromTo (_l + 1, _u) (_x + _l)
    in
    _generateFromTo (1, _n) 0
  
  let testGenerator = _testGenerator
  ======================================================================
  codegen/closed_handler.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Get : unit -> int Effect.t
  type _ Effect.t += Put : int -> unit Effect.t
  type _ Effect.t += Log : int -> unit Effect.t
  
  let _apply_h =
   fun (_h : (unit -> int computation) -> 'ty computation) ->
    _h (fun () -> call (Get ()) (fun (_y : int) -> value _y))
  
  let apply_h = _apply_h
  
  let _subsume =
   fun (_n : int) ->
    coer_arrow
      (coer_handler coer_refl_ty (coer_return coer_refl_ty))
      force_unsafe _apply_h
      (closed_handler
         {
           value_clause = (fun (_x : int) -> _x + 1);
           effect_clauses =
             (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
               match op with
               | Get (() : unit) ->
                   let _k y = resume k y in
                   _k _n
               | Put (_m : int) ->
                   let _k y = resume k y in
                   _k ()
               | _ -> assert false);
         }
         (fun (_x : int) -> _x))
  
  let subsume = _subsume
  
  let _get_twice =
   fun (() : unit) ->
    call (Get ()) (fun (_y : int) ->
        call (Get ()) (fun (_y : int) -> value (_y + _y)))
  
  let get_twice = _get_twice
  
  let _closed_impure =
   fun (_n : int) ->
    let _x = _n + _n in
    _x + _x
  
  let closed_impure = _closed_impure
  ======================================================================
  codegen/coercion_argument_order.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Tick : unit -> unit Effect.t
  
  let _compose =
   fun (_f : 'ty -> 'ty computation) (_g : 'ty -> 'ty computation) (_x : 'ty) ->
    _g _x >>= fun _b -> _f _b
  
  let compose = _compose
  
  let _test =
   fun (() : unit) ->
    (closed_handler
       {
         value_clause = (fun (_id : int) -> _id);
         effect_clauses =
           (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
             match op with
             | Tick (() : unit) ->
                 let _k y = resume k y in
                 10 + _k ()
             | _ -> assert false);
       }
       (fun (_x : int) -> _x)) (fun () ->
        coer_arrow
          (coer_arrow coer_refl_ty (coer_return coer_refl_ty))
          coer_refl_ty
          (_compose (fun (_h : int -> int) ->
               call (Tick ()) (fun (_y : unit) -> value (_h 1))))
          (fun (_x : int) (_y : int) -> _x + _y)
          2)
  
  let test = _test
  ======================================================================
  codegen/compose.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  let _compose =
   fun (_f : 'ty -> 'ty computation) (_g : 'ty -> 'ty computation) (_x : 'ty) ->
    _g _x >>= fun _b -> _f _b
  
  let compose = _compose
  ======================================================================
  codegen/constant_folding_match.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type a = Nil | Cons of (int * a)
  
  let _f =
   fun (_x : int) ->
    begin match _x with 1 -> 0 | _ -> 4
    end
  
  let f = _f
  
  let _g =
   fun (_a : a) ->
    ( begin match _a with
      | Nil -> 0
      | Cons (_x, Nil) -> _x + 4
      | Cons (4, _x) -> 7
      | _x -> 13
      end,
      0,
      3 + 4,
      13,
      7 )
  
  let g = _g
  ======================================================================
  codegen/generator.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Yield : int -> unit Effect.t
  type tree = Leaf | Node of (tree * int * tree)
  type generator = Empty | Thunk of (int * (unit -> generator))
  
  let rec _make _x =
    begin match _x with
    | 0 -> Leaf
    | _n ->
        let _t = _make (_n - 1) in
        Node (_t, _n, _t)
    end
  
  let make = _make
  
  let rec _iterate _x =
    begin match _x with
    | Leaf -> value ()
    | Node (_l, _v, _r) ->
        _iterate _l >>= fun _ -> call (Yield _v) (fun (_y : unit) -> _iterate _r)
    end
  
  let iterate = _iterate
  
  let _generate =
   fun (_f : unit -> 'ty computation) ->
    (closed_handler
       {
         value_clause = (fun (_ : 'ty) -> Empty);
         effect_clauses =
           (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
             match op with
             | Yield (_x : int) ->
                 let _k y = resume_copy k y in
                 Thunk (_x, _k)
             | _ -> assert false);
       }
       (fun (_x : generator) -> _x)) (fun () -> _f ())
  
  let generate = _generate
  
  let rec _sum _x (_x : generator) =
    begin match _x with Empty -> _x | Thunk (_v, _f) -> _sum (_v + _x) (_f ())
    end
  
  let sum = _sum
  let _x = _sum 0 (_generate (fun (() : unit) -> _iterate (_make 5)))
  let x = _x
  ======================================================================
  codegen/handle_match.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type int_list = Nil | Cons of (int * int_list)
  
  let _f =
   fun (_y : int_list) ->
    begin match _y with
    | Nil -> 1
    | Cons (_x, Nil) -> _x
    | Cons (_, Cons (_y, Nil)) -> _y
    | Cons (_x, _) -> _x
    end
    + 10
  
  let f = _f;;
  
  _top_handler (fun () -> value (4 + 10))
  ======================================================================
  codegen/handle_rec.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Eff : unit -> unit Effect.t;;
  
  _top_handler (fun () ->
      value
        (let rec _f _x = if _x = 0 then 1 else _f (_x - 1) * 2 in
         _f 5))
  ;;
  
  _top_handler (fun () ->
      value
        (let rec _g _x = if _x = 0 then 1 else _g (_x - 1) in
         let rec _g _x = if _x = 0 then 1 else _g (_x - 1) in
         _g 5))
  ======================================================================
  codegen/handler_beta_reduction.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Eff : int -> int Effect.t;;
  
  _top_handler (fun () -> value (1 + 3 + 2 + 4))
  ======================================================================
  codegen/ifthenelse.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  ;;
  
  _top_handler (fun () -> value ())
  ======================================================================
  codegen/instantiate_in_list.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  let rec _map _x (_x : 'ty list) =
    begin match _x with
    | [] -> value []
    | _x :: _xs ->
        _x _x >>= fun _b ->
        _map _x _xs >>= fun _b -> value (_b :: _b)
    end
  
  let map = _map
  
  let _apply_all =
   fun (_fs : ('ty -> 'ty computation) list) (_x : 'ty) ->
    _map (fun (_f : 'ty -> 'ty computation) -> _f _x) _fs
  
  let apply_all = _apply_all
  
  let _test =
   fun (() : unit) ->
    coer_arrow
      (coer_list (coer_arrow coer_refl_ty (coer_return coer_refl_ty)))
      (coer_arrow coer_refl_ty force_unsafe)
      _apply_all
      [ (fun (_x : int) -> _x + 1); (fun (_x : int) -> 2 * _x) ]
      3
  
  let test = _test
  ======================================================================
  codegen/interp.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type term =
    | Num of int
    | Add of (term * term)
    | Mul of (term * term)
    | Sub of (term * term)
    | Div of (term * term)
  
  type _ Effect.t += DivByZero : unit -> int Effect.t
  
  let _addCase =
    Add
      ( Add (Add (Num 20, Num 2), Mul (Num 1, Num 2)),
        Sub (Add (Num 2, Num 2), Div (Num 1, Num 10)) )
  
  let addCase = _addCase
  
  let rec _createZeroCase _x =
    begin match _x with
    | 0 -> Sub (_addCase, _addCase)
    | _n -> Sub (_createZeroCase (_n - 1), _createZeroCase (_n - 1))
    end
  
  let createZeroCase = _createZeroCase
  
  let rec _createCase _x =
    begin match _x with
    | 1 -> Div (Num 100, _createZeroCase 3)
    | _ -> Add (_addCase, _createCase (_x - 1))
    end
  
  let createCase = _createCase
  
  let _bigTest =
   fun (_num : int) ->
    let rec _interp (_x, _k) =
      begin match _x with
      | Num _b -> _k _b
      | Add (_l, _r) ->
          _interp
            (_l, fun (_x : int) -> _interp (_r, fun (_y : int) -> _k (_x + _y)))
      | Mul (_l, _r) ->
          _interp
            (_l, fun (_x : int) -> _interp (_r, fun (_y : int) -> _k (_x * _y)))
      | Sub (_l, _r) ->
          _interp
            (_l, fun (_x : int) -> _interp (_r, fun (_y : int) -> _k (_x - _y)))
      | Div (_l, _r) ->
          _interp
            ( _r,
              fun (_y : int) ->
                _interp
                  ( _l,
                    fun (_x : int) ->
                      begin match _y with 0 -> ( ~- ) 1 | _ -> _k (_x / _y)
                      end ) )
      end
    in
    _interp (_createCase _num, fun (_id : int) -> _id)
  
  let bigTest = _bigTest
  
  let _bigTestLoop =
   fun (_num : int) ->
    let ____finalCase = _createCase _num in
    let rec _looper _x (_s : int) =
      if _x = 0 then _s
      else
        _looper (_x - 1)
          (_s
          +
          let rec _interp (_x, _k) =
            begin match _x with
            | Num _b -> _k _b
            | Add (_l, _r) ->
                _interp
                  ( _l,
                    fun (_x : int) -> _interp (_r, fun (_y : int) -> _k (_x + _y))
                  )
            | Mul (_l, _r) ->
                _interp
                  ( _l,
                    fun (_x : int) -> _interp (_r, fun (_y : int) -> _k (_x * _y))
                  )
            | Sub (_l, _r) ->
                _interp
                  ( _l,
                    fun (_x : int) -> _interp (_r, fun (_y : int) -> _k (_x - _y))
                  )
            | Div (_l, _r) ->
                _interp
                  ( _r,
                    fun (_y : int) ->
                      _interp
                        ( _l,
                          fun (_x : int) ->
                            begin match _y with 0 -> ( ~- ) 1 | _ -> _k (_x / _y)
                            end ) )
            end
          in
          _interp (____finalCase, fun (_id : int) -> _id))
    in
    _looper 100 0
  
  let bigTestLoop = _bigTestLoop
  
  type _ Effect.t += Get : unit -> int Effect.t
  type _ Effect.t += Set : int -> unit Effect.t
  
  let _testState =
   fun (_n : int) ->
    let rec _interp (_x, _k) =
      begin match _x with
      | Num _b -> fun (_ : int) -> _k _b (_b * _b)
      | Add (_l, _r) ->
          _interp
            (_l, fun (_x : int) -> _interp (_r, fun (_y : int) -> _k (_x + _y)))
      | Mul (_l, _r) ->
          _interp
            (_l, fun (_x : int) -> _interp (_r, fun (_y : int) -> _k (_x * _y)))
      | Sub (_l, _r) ->
          _interp
            (_l, fun (_x : int) -> _interp (_r, fun (_y : int) -> _k (_x - _y)))
      | Div (_l, _r) ->
          _interp
            ( _r,
              fun (_y : int) ->
                _interp
                  ( _l,
                    fun (_x : int) ->
                      begin match _y with
                      | 0 -> fun (_s : int) -> _k _s _s
                      | _ -> _k (_x / _y)
                      end ) )
      end
    in
    _interp (_createCase _n, fun (_y : int) (_ : int) -> _y) _n
  
  let testState = _testState
  
  let _testStateLoop =
   fun (_n : int) ->
    let _addCase =
      Add
        ( Add (Add (Num 20, Num 2), Mul (Num 1, Num 2)),
          Sub (Add (Num 2, Num 2), Div (Num 1, Num 10)) )
    in
    let rec _createZeroCase _x =
      begin match _x with
      | 0 -> Sub (_addCase, _addCase)
      | _n -> Sub (_createZeroCase (_n - 1), _createZeroCase (_n - 1))
      end
    in
    let rec _createCase _x =
      begin match _x with
      | 1 -> Div (Num 100, _createZeroCase 3)
      | _ -> Add (_addCase, _createCase (_x - 1))
      end
    in
    let ____finalCase = _createCase _n in
    let rec _looper _x (_s : int) =
      if _x = 0 then _s
      else
        _looper (_x - 1)
          (_s
          +
          let rec _interp (_x, _k) =
            begin match _x with
            | Num _b -> fun (_ : int) -> _k _b (_b * _b)
            | Add (_l, _r) ->
                _interp
                  ( _l,
                    fun (_x : int) -> _interp (_r, fun (_y : int) -> _k (_x + _y))
                  )
            | Mul (_l, _r) ->
                _interp
                  ( _l,
                    fun (_x : int) -> _interp (_r, fun (_y : int) -> _k (_x * _y))
                  )
            | Sub (_l, _r) ->
                _interp
                  ( _l,
                    fun (_x : int) -> _interp (_r, fun (_y : int) -> _k (_x - _y))
                  )
            | Div (_l, _r) ->
                _interp
                  ( _r,
                    fun (_y : int) ->
                      _interp
                        ( _l,
                          fun (_x : int) ->
                            begin match _y with
                            | 0 -> fun (_s : int) -> _k _s _s
                            | _ -> _k (_x / _y)
                            end ) )
            end
          in
          _interp (____finalCase, fun (_y : int) (_ : int) -> _y) _n)
    in
    _looper 100 0
  
  let testStateLoop = _testStateLoop
  ======================================================================
  codegen/is_relatively_pure.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Op1 : int -> unit Effect.t
  type _ Effect.t += Op2 : int -> unit Effect.t;;
  
  _top_handler (fun () -> call (Op1 1) (fun (_y : unit) -> value _y))
  ======================================================================
  codegen/lambda_lift_cast.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Fail : unit -> empty Effect.t
  
  let _test =
   fun (_b : bool) ->
    (if _b then
       value
         (coer_arrow coer_refl_ty (coer_return coer_refl_ty)
            (fun (_ : unit -> int list computation) -> 42 :: []))
     else value (fun (_kf : unit -> int list computation) -> _kf ()))
    >>= fun _f ->
    _f (fun (() : unit) ->
        call (Fail ()) (fun (_y : empty) -> match _y with _ -> assert false))
  
  let test = _test
  let _x = _test true
  let x = _x
  ======================================================================
  codegen/let_list_to_bind.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  ;;
  
  _top_handler (fun () -> value (2 + 1))
  ======================================================================
  codegen/local_let_rec_effect.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Op : int -> unit Effect.t
  
  let _test =
   fun (_n : int) ->
    let rec _loop _x (_s : int) =
      if _x = 0 then value _s
      else call (Op _x) (fun (_y : unit) -> _loop (_x - 1) _s)
    in
    let rec _loop _x =
      if _x = 0 then 0
      else
        (closed_handler
           {
             value_clause = (fun (_id : int) -> _id);
             effect_clauses =
               (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
                 match op with
                 | Op (_x : int) ->
                     let _k y = resume k y in
                     _k ()
                 | _ -> assert false);
           }
           (fun (_x : int) -> _x)) (fun () -> _loop (_x - 1) 0)
    in
    _loop _n
  
  let test = _test
  let _x = _test 3
  let x = _x
  ======================================================================
  codegen/loop.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  let rec _loop_pure _x = if _x = 0 then () else _loop_pure (_x - 1)
  let loop_pure = _loop_pure
  let _test_pure = fun (_n : int) -> _loop_pure _n
  let test_pure = _test_pure
  
  type _ Effect.t += Fail : unit -> empty Effect.t
  
  let rec _loop_latent _x =
    if _x = 0 then value ()
    else if _x < 0 then
      call (Fail ()) (fun (_y : empty) -> match _y with _ -> assert false)
    else _loop_latent (_x - 1)
  
  let loop_latent = _loop_latent
  let _test_latent = fun (_n : int) -> _loop_latent _n
  let test_latent = _test_latent
  
  type _ Effect.t += Incr : unit -> unit Effect.t
  
  let rec _loop_incr _x =
    if _x = 0 then value ()
    else call (Incr ()) (fun (_y : unit) -> _loop_incr (_x - 1))
  
  let loop_incr = _loop_incr
  
  let rec _handled_loop_incr _x (_x : int) =
    if _x = 0 then _x else _handled_loop_incr (_x - 1) (_x + 1)
  
  let _handled_loop_incr = _handled_loop_incr
  let _test_incr = fun (_n : int) -> _handled_loop_incr _n 0
  let test_incr = _test_incr
  
  let rec _loop_incr' _x =
    if _x = 0 then value ()
    else
      _loop_incr' (_x - 1) >>= fun _ ->
      call (Incr ()) (fun (_y : unit) -> value _y)
  
  let loop_incr' = _loop_incr'
  
  let rec _handled_loop_incr' (_x, _k) =
    if _x = 0 then _k ()
    else _handled_loop_incr' (_x - 1, fun (_ : unit) (_x : int) -> _k () (_x + 1))
  
  let _handled_loop_incr' = _handled_loop_incr'
  
  let _test_incr' =
   fun (_n : int) -> _handled_loop_incr' (_n, fun (_y : unit) (_x : int) -> _x) 0
  
  let test_incr' = _test_incr'
  
  type _ Effect.t += Get : unit -> int Effect.t
  type _ Effect.t += Put : int -> unit Effect.t
  
  let rec _loop_state _x =
    if _x = 0 then value ()
    else
      call (Get ()) (fun (_y : int) ->
          call (Put (_y + 1)) (fun (_y : unit) -> value _y) >>= fun _ ->
          _loop_state (_x - 1))
  
  let loop_state = _loop_state
  
  let rec _handled_loop_state _x (_x : int) =
    if _x = 0 then _x else _handled_loop_state (_x - 1) (_x + 1)
  
  let _handled_loop_state = _handled_loop_state
  let _test_state = fun (_n : int) -> _handled_loop_state _n 0
  let test_state = _test_state
  ======================================================================
  codegen/map.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  let rec _map _x (_x : 'ty list) =
    begin match _x with
    | [] -> value []
    | _x :: _xs ->
        _x _x >>= fun _b ->
        _map _x _xs >>= fun _b -> value (_b :: _b)
    end
  
  let map = _map
  ======================================================================
  codegen/match_red.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  ;;
  
  _top_handler (fun () -> value 1)
  ======================================================================
  codegen/nested_handlers.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Get : unit -> int Effect.t
  type _ Effect.t += Fail : unit -> unit Effect.t
  type _ Effect.t += Decide : unit -> bool Effect.t
  
  let _test_nested =
   fun (_m : int) ->
    let rec _simple _x = _m in
    _simple ()
  
  let test_nested = _test_nested
  
  let _test_nested =
   fun (_m : int) ->
    let rec _go _x =
      if _x = 0 then call (Fail ()) (fun (_y : unit) -> value _y)
      else
        let _k = fun (_y : bool) -> if _y then _go (_x - 1) else _go (_x - 2) in
        (closed_handler
           {
             value_clause = (fun (_id : unit) -> value _id);
             effect_clauses =
               (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
                 match op with
                 | Fail (() : unit) ->
                     let __k y = resume k y in
                     _k false
                 | _ -> assert false);
           }
           (fun (_x : unit computation) -> _x)) (fun () -> _k true)
    in
    _go _m
  
  let test_nested = _test_nested
  ======================================================================
  codegen/norec.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  let _f = fun (_x : 'ty) -> ()
  let f = _f
  ======================================================================
  codegen/not-found.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Op1 : int -> int Effect.t;;
  
  _top_handler (fun () -> value 11)
  ======================================================================
  codegen/one_input.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Decide : unit -> bool Effect.t;;
  
  _top_handler (fun () ->
      value
        (let _k = fun (_y : bool) -> if _y then 10 else 20 in
         _k true + _k false))
  ======================================================================
  codegen/optimize_pattern_match.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  let _k =
   fun (_b : int) ->
    let rec _a (_x, _y) (_z : int) = _x + _y + _z + _b in
    _a
  
  let k = _k
  ======================================================================
  codegen/optimize_short_circuit.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  let _a = fun (_b : bool) (_c : bool) -> _b && _c
  let a = _a
  ======================================================================
  codegen/original.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  ;;
  
  _top_handler (fun () ->
      value
        (let rec _loop _x = if _x = 0 then 0 else _loop (_x - 1) in
         _loop 10))
  ======================================================================
  codegen/other-effect.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += WriteInt : int -> unit Effect.t;;
  
  _top_handler (fun () ->
      value
        (let rec _f _x = _x + if _x = 0 then 0 else _f (_x - 1) in
         _f 10))
  ======================================================================
  codegen/parallel_dirt_edges.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += A : unit -> unit Effect.t
  type _ Effect.t += B : unit -> unit Effect.t
  
  let _g =
   fun (_c : unit -> 'ty computation) (_b : bool) ->
    if _b then
      (handler
         {
           value_clause = (fun (_id : 'ty) -> value _id);
           effect_clauses =
             (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
               match op with
               | A (() : unit) ->
                   let _k y = resume k y in
                   _k ()
               | _ -> forward op k);
         }
         (fun (_x : 'ty) -> value _x)) (fun () -> _c ())
    else
      (handler
         {
           value_clause = (fun (_id : 'ty) -> value _id);
           effect_clauses =
             (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
               match op with
               | B (() : unit) ->
                   let _k y = resume k y in
                   _k ()
               | _ -> forward op k);
         }
         (fun (_x : 'ty) -> value _x)) (fun () -> _c ())
  
  let g = _g
  
  let _test =
   fun (() : unit) ->
    (closed_handler
       {
         value_clause = (fun (_id : int) -> _id);
         effect_clauses =
           (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
             match op with A (() : unit) -> 42 | _ -> assert false);
       }
       (fun (_x : int) -> _x)) (fun () ->
        (let _c = fun (() : unit) -> call (A ()) (fun (_y : unit) -> value 1) in
         fun (_b : bool) ->
           if _b then
             (closed_handler
                {
                  value_clause = (fun (_id : int) -> value _id);
                  effect_clauses =
                    (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
                      match op with
                      | A (() : unit) ->
                          let _k y = resume k y in
                          _k ()
                      | _ -> assert false);
                }
                (fun (_x : int computation) -> _x)) (fun () -> _c ())
           else _c () >>= fun _id -> value _id)
          false)
  
  let test = _test
  let _x = _test ()
  let x = _x
  ======================================================================
  codegen/parser.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  let _absurd = fun (_void : 'ty) -> match _void with _ -> assert false
  let absurd = _absurd
  
  let rec _op (* @ *) _x (_ys : 'ty list) =
    begin match _x with [] -> _ys | _x :: _xs -> _x :: _op (* @ *) _xs _ys
    end
  
  let _op (* @ *) = _op (* @ *)
  
  type _ Effect.t += Symbol : string -> string Effect.t
  type _ Effect.t += Fail : unit -> empty Effect.t
  type _ Effect.t += Decide : unit -> bool Effect.t
  
  let _fail =
   fun (() : unit) ->
    call (Fail ()) (fun (_y : empty) -> match _y with _ -> assert false)
  
  let fail = _fail
  
  let _parse =
   fun _cmd ->
    handler
      {
        value_clause =
          (fun (_y : 'ty) ->
            value (fun (_s : string list) ->
                begin match _s with [] -> value _y | _ -> _fail ()
                end));
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Symbol (_c : string) ->
                let _k y = resume_copy k y in
                value (fun (_s : string list) ->
                    begin match _s with
                    | [] -> _fail ()
                    | _x :: _xs ->
                        if _c = _x then _k _x >>= fun _b -> _b _xs else _fail ()
                    end)
            | _ -> forward op k);
      }
      (fun (_x : string list -> 'ty computation) -> value _x)
      _cmd
  
  let parse = _parse
  
  let _allsols =
   fun _cmd ->
    handler
      {
        value_clause = (fun (_x : 'ty) -> value (_x :: []));
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Decide (_ : unit) ->
                let _k y = resume_copy k y in
                (_k true >>= fun _b -> value (_op (* @ *) _b)) >>= fun _b ->
                _k false >>= fun _b -> value (_b _b)
            | Fail (_ : unit) -> value []
            | _ -> forward op k);
      }
      (fun (_x : 'ty list) -> value _x)
      _cmd
  
  let allsols = _allsols
  
  let _backtrack =
   fun _cmd ->
    handler
      {
        value_clause = (fun (_id : 'ty) -> value _id);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Decide (_ : unit) ->
                let _k y = resume_copy k y in
                (handler
                   {
                     value_clause = (fun (_id : 'ty) -> value _id);
                     effect_clauses =
                       (fun (type c)
                         (op : c Effect.t)
                         (k : (c, _) continuation)
                       ->
                         match op with
                         | Fail (_ : unit) -> _k false
                         | _ -> forward op k);
                   }
                   (fun (_x : 'ty) -> value _x)) (fun () -> _k true)
            | _ -> forward op k);
      }
      (fun (_x : 'ty) -> value _x)
      _cmd
  
  let backtrack = _backtrack
  let _createNumber = fun ((_prev, _num) : int * int) -> (_prev * 10) + _num
  let createNumber = _createNumber
  
  let rec _parseNum (_l, _v) =
    begin match _l with
    | [] -> value _v
    | _x :: _xs ->
        begin match _x with
        | "0" -> _parseNum (_xs, _createNumber (_v, 0))
        | "1" -> _parseNum (_xs, _createNumber (_v, 1))
        | "2" -> _parseNum (_xs, _createNumber (_v, 2))
        | "3" -> _parseNum (_xs, _createNumber (_v, 3))
        | "4" -> _parseNum (_xs, _createNumber (_v, 4))
        | "5" -> _parseNum (_xs, _createNumber (_v, 5))
        | "6" -> _parseNum (_xs, _createNumber (_v, 6))
        | "7" -> _parseNum (_xs, _createNumber (_v, 7))
        | "8" -> _parseNum (_xs, _createNumber (_v, 8))
        | "9" -> _parseNum (_xs, _createNumber (_v, 9))
        | _ -> _fail ()
        end
    end
  
  let parseNum = _parseNum
  let rec _toNum _x = _parseNum (_x, 0)
  let toNum = _toNum
  
  let _digit =
   fun (() : unit) ->
    let rec _checkNums _x =
      begin match _x with
      | [] -> _fail ()
      | _x :: _xs ->
          call (Decide ()) (fun (_y : bool) ->
              if _y then call (Symbol _x) (fun (_y : string) -> value _y)
              else _checkNums _xs)
      end
    in
    _checkNums [ "0"; "1"; "2"; "3"; "4"; "5"; "6"; "7"; "8"; "9" ]
  
  let digit = _digit
  
  let rec _many _x =
    call (Decide ()) (fun (_y : bool) -> if _y then _x () else value [])
  
  let many = _many
  
  let rec _many1 _x =
    _digit () >>= fun _x ->
    _many _many1 >>= fun _xs -> value (_op (* @ *) (_x :: []) _xs)
  
  let many1 = _many1
  
  let rec _expr _x =
    let rec _term _x =
      let rec _factor _x =
        call (Decide ()) (fun (_y : bool) ->
            if _y then _many1 () >>= fun _i -> _toNum _i
            else
              call (Symbol "(") (fun (_y : string) ->
                  _expr () >>= fun _j ->
                  call (Symbol ")") (fun (_y : string) -> value _j)))
      in
      call (Decide ()) (fun (_y : bool) ->
          if _y then
            _factor () >>= fun _i ->
            call (Symbol "*") (fun (_y : string) ->
                _term () >>= fun _j -> value (_i * _j))
          else _factor ())
    in
    call (Decide ()) (fun (_y : bool) ->
        if _y then
          _term () >>= fun _i ->
          call (Symbol "+") (fun (_y : string) ->
              _expr () >>= fun _j -> value (_i + _j))
        else _term ())
  
  let expr = _expr
  
  let rec _handled_expr (_x, _k) =
    call (Decide ()) (fun (_y : bool) ->
        if _y then
          let rec _term (_x, _k) =
            call (Decide ()) (fun (_y : bool) ->
                if _y then
                  let rec _factor _x =
                    call (Decide ()) (fun (_y : bool) ->
                        if _y then
                          let rec _handled_many1 _x =
                            let rec _checkNums _x =
                              begin match _x with
                              | [] ->
                                  _fail () >>= fun _x ->
                                  let rec _handled_many _x =
                                    call (Decide ()) (fun (_y : bool) ->
                                        if _y then
                                          (handler
                                             {
                                               value_clause =
                                                 (fun (_xs : string list) ->
                                                   let rec _handled_op _x =
                                                     begin match _x with
                                                     | [] -> value _xs
                                                     | _x :: _xs ->
                                                         value
                                                           (_x
                                                          :: _op (* @ *) _xs _xs)
                                                     end
                                                     >>= fun _i ->
                                                     let rec _handled_toNum _x =
                                                       let rec _handled_parseNum
                                                           (_l, _v) =
                                                         begin match _l with
                                                         | [] -> value _v
                                                         | _x :: _xs ->
                                                             begin match _x with
                                                             | "0" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 0) )
                                                             | "1" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 1) )
                                                             | "2" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 2) )
                                                             | "3" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 3) )
                                                             | "4" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 4) )
                                                             | "5" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 5) )
                                                             | "6" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 6) )
                                                             | "7" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 7) )
                                                             | "8" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 8) )
                                                             | "9" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 9) )
                                                             | _ -> _fail ()
                                                             end
                                                         end
                                                         >>= fun _i ->
                                                         value
                                                           (fun
                                                             (_s : string list) ->
                                                             begin match _s with
                                                             | [] -> _fail ()
                                                             | _x :: _xs ->
                                                                 if "*" = _x then
                                                                   _term
                                                                     ( (),
                                                                       fun (_j :
                                                                             int)
                                                                       ->
                                                                         _k
                                                                           (_i
                                                                          * _j) )
                                                                   >>= fun _b ->
                                                                   _b _xs
                                                                 else _fail ()
                                                             end)
                                                       in
                                                       _handled_parseNum (_x, 0)
                                                     in
                                                     _handled_toNum _i
                                                   in
                                                   _handled_op (_x :: []));
                                               effect_clauses =
                                                 (fun (type c)
                                                   (op : c Effect.t)
                                                   (k : (c, _) continuation)
                                                 ->
                                                   match op with
                                                   | Symbol (_c : string) ->
                                                       let _k y =
                                                         resume_copy k y
                                                       in
                                                       value
                                                         (fun
                                                           (_s : string list) ->
                                                           begin match _s with
                                                           | [] -> _fail ()
                                                           | _x :: _xs ->
                                                               if _c = _x then
                                                                 _k _x
                                                                 >>= fun _b ->
                                                                 _b _xs
                                                               else _fail ()
                                                           end)
                                                   | _ -> forward op k);
                                             }
                                             (fun (_x :
                                                    string list -> int computation)
                                                -> value _x)) (fun () -> _x ())
                                        else
                                          let rec _handled_op _x =
                                            (let _ys = [] in
                                             begin match _x with
                                             | [] -> value _ys
                                             | _x :: _xs ->
                                                 value (_x :: _op (* @ *) _xs _ys)
                                             end)
                                            >>= fun _i ->
                                            let rec _handled_toNum _x =
                                              let rec _handled_parseNum (_l, _v) =
                                                begin match _l with
                                                | [] -> value _v
                                                | _x :: _xs ->
                                                    begin match _x with
                                                    | "0" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 0)
                                                          )
                                                    | "1" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 1)
                                                          )
                                                    | "2" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 2)
                                                          )
                                                    | "3" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 3)
                                                          )
                                                    | "4" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 4)
                                                          )
                                                    | "5" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 5)
                                                          )
                                                    | "6" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 6)
                                                          )
                                                    | "7" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 7)
                                                          )
                                                    | "8" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 8)
                                                          )
                                                    | "9" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 9)
                                                          )
                                                    | _ -> _fail ()
                                                    end
                                                end
                                                >>= fun _i ->
                                                value (fun (_s : string list) ->
                                                    begin match _s with
                                                    | [] -> _fail ()
                                                    | _x :: _xs ->
                                                        if "*" = _x then
                                                          _term
                                                            ( (),
                                                              fun (_j : int) ->
                                                                _k (_i * _j) )
                                                          >>= fun _b -> _b _xs
                                                        else _fail ()
                                                    end)
                                              in
                                              _handled_parseNum (_x, 0)
                                            in
                                            _handled_toNum _i
                                          in
                                          _handled_op (_x :: []))
                                  in
                                  _handled_many _many1
                              | _x :: _xs ->
                                  call (Decide ()) (fun (_y : bool) ->
                                      if _y then
                                        value (fun (_s : string list) ->
                                            begin match _s with
                                            | [] -> _fail ()
                                            | _x :: _xs ->
                                                if _x = _x then
                                                  (let rec _handled_many _x =
                                                     call (Decide ())
                                                       (fun (_y : bool) ->
                                                         if _y then
                                                           (handler
                                                              {
                                                                value_clause =
                                                                  (fun (_xs :
                                                                         string
                                                                         list)
                                                                  ->
                                                                    let rec _handled_op
                                                                        _x =
                                                                      begin match
                                                                        _x
                                                                      with
                                                                      | [] ->
                                                                          value
                                                                            _xs
                                                                      | _x :: _xs
                                                                        ->
                                                                          value
                                                                            (_x
                                                                           :: _op
                                                                                (* @ *)
                                                                                _xs
                                                                                _xs
                                                                            )
                                                                      end
                                                                      >>=
                                                                      fun _i ->
                                                                      let rec _handled_toNum
                                                                          _x =
                                                                        let rec _handled_parseNum
                                                                            ( _l,
                                                                              _v
                                                                            ) =
                                                                          begin match
                                                                            _l
                                                                          with
                                                                          | [] ->
                                                                              value
                                                                                _v
                                                                          | _x
                                                                            :: _xs
                                                                            ->
                                                                              begin match
                                                                                _x
                                                                              with
                                                                              | "0"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  0
                                                                                  )
                                                                                  )
                                                                              | "1"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  1
                                                                                  )
                                                                                  )
                                                                              | "2"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  2
                                                                                  )
                                                                                  )
                                                                              | "3"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  3
                                                                                  )
                                                                                  )
                                                                              | "4"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  4
                                                                                  )
                                                                                  )
                                                                              | "5"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  5
                                                                                  )
                                                                                  )
                                                                              | "6"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  6
                                                                                  )
                                                                                  )
                                                                              | "7"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  7
                                                                                  )
                                                                                  )
                                                                              | "8"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  8
                                                                                  )
                                                                                  )
                                                                              | "9"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  9
                                                                                  )
                                                                                  )
                                                                              | _
                                                                                ->
                                                                                  _fail
                                                                                  ()
                                                                              end
                                                                          end
                                                                          >>=
                                                                          fun _i
                                                                          ->
                                                                          value
                                                                            (fun
                                                                              (_s :
                                                                                string
                                                                                list)
                                                                            ->
                                                                              begin match
                                                                                _s
                                                                              with
                                                                              | []
                                                                                ->
                                                                                  _fail
                                                                                  ()
                                                                              | _x
                                                                                :: 
                                                                                _xs
                                                                                ->
                                                                                  if
                                                                                  "*"
                                                                                  = 
                                                                                  _x
                                                                                  then
                                                                                  _term
                                                                                  ( 
                                                                                  (),
                                                                                  fun 
                                                                                  (_j :
                                                                                  int)
                                                                                  ->
                                                                                  _k
                                                                                  (
                                                                                  _i
                                                                                * _j
                                                                                  )
                                                                                  )
                                                                                  >>=
                                                                                  fun 
                                                                                  _b
                                                                                  ->
                                                                                  _b
                                                                                  _xs
                                                                                  else
                                                                                  _fail
                                                                                  ()
                                                                              end)
                                                                        in
                                                                        _handled_parseNum
                                                                          (_x, 0)
                                                                      in
                                                                      _handled_toNum
                                                                        _i
                                                                    in
                                                                    _handled_op
                                                                      (_x :: []));
                                                                effect_clauses =
                                                                  (fun (type c)
                                                                    (op :
                                                                      c Effect.t)
                                                                    (k :
                                                                      ( c,
                                                                        _ )
                                                                      continuation)
                                                                  ->
                                                                    match op with
                                                                    | Symbol
                                                                        (_c :
                                                                          string)
                                                                      ->
                                                                        let _k y =
                                                                          resume_copy
                                                                            k y
                                                                        in
                                                                        value
                                                                          (fun
                                                                            (_s :
                                                                              string
                                                                              list)
                                                                          ->
                                                                            begin match
                                                                              _s
                                                                            with
                                                                            | []
                                                                              ->
                                                                                _fail
                                                                                  ()
                                                                            | _x
                                                                              :: _xs
                                                                              ->
                                                                                if
                                                                                  _c
                                                                                  = 
                                                                                  _x
                                                                                then
                                                                                  _k
                                                                                  _x
                                                                                  >>=
                                                                                  fun 
                                                                                  _b
                                                                                  ->
                                                                                  _b
                                                                                  _xs
                                                                                else
                                                                                  _fail
                                                                                  ()
                                                                            end)
                                                                    | _ ->
                                                                        forward op
                                                                          k);
                                                              }
                                                              (fun (_x :
                                                                     string list ->
                                                                     int
                                                                     computation)
                                                                 -> value _x))
                                                             (fun () -> _x ())
                                                         else
                                                           let rec _handled_op _x
                                                               =
                                                             (let _ys = [] in
                                                              begin match _x with
                                                              | [] -> value _ys
                                                              | _x :: _xs ->
                                                                  value
                                                                    (_x
                                                                   :: _op (* @ *)
                                                                        _xs _ys)
                                                              end)
                                                             >>= fun _i ->
                                                             let rec _handled_toNum
                                                                 _x =
                                                               let rec _handled_parseNum
                                                                   (_l, _v) =
                                                                 begin match
                                                                   _l
                                                                 with
                                                                 | [] -> value _v
                                                                 | _x :: _xs ->
                                                                     begin match
                                                                       _x
                                                                     with
                                                                     | "0" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 0
                                                                               )
                                                                           )
                                                                     | "1" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 1
                                                                               )
                                                                           )
                                                                     | "2" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 2
                                                                               )
                                                                           )
                                                                     | "3" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 3
                                                                               )
                                                                           )
                                                                     | "4" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 4
                                                                               )
                                                                           )
                                                                     | "5" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 5
                                                                               )
                                                                           )
                                                                     | "6" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 6
                                                                               )
                                                                           )
                                                                     | "7" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 7
                                                                               )
                                                                           )
                                                                     | "8" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 8
                                                                               )
                                                                           )
                                                                     | "9" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 9
                                                                               )
                                                                           )
                                                                     | _ ->
                                                                         _fail ()
                                                                     end
                                                                 end
                                                                 >>= fun _i ->
                                                                 value
                                                                   (fun
                                                                     (_s :
                                                                       string list)
                                                                   ->
                                                                     begin match
                                                                       _s
                                                                     with
                                                                     | [] ->
                                                                         _fail ()
                                                                     | _x :: _xs
                                                                       ->
                                                                         if
                                                                           "*"
                                                                           = _x
                                                                         then
                                                                           _term
                                                                             ( (),
                                                                               fun 
                                                                                 (_j :
                                                                                  int)
                                                                               ->
                                                                                 _k
                                                                                  (
                                                                                  _i
                                                                                * _j
                                                                                  )
                                                                             )
                                                                           >>=
                                                                           fun _b
                                                                           ->
                                                                           _b _xs
                                                                         else
                                                                           _fail
                                                                             ()
                                                                     end)
                                                               in
                                                               _handled_parseNum
                                                                 (_x, 0)
                                                             in
                                                             _handled_toNum _i
                                                           in
                                                           _handled_op (_x :: []))
                                                   in
                                                   _handled_many _many1)
                                                  >>= fun _b -> _b _xs
                                                else _fail ()
                                            end)
                                      else _checkNums _xs)
                              end
                            in
                            _checkNums
                              [ "0"; "1"; "2"; "3"; "4"; "5"; "6"; "7"; "8"; "9" ]
                          in
                          _handled_many1 ()
                        else
                          value (fun (_s : string list) ->
                              begin match _s with
                              | [] -> _fail ()
                              | _x :: _xs ->
                                  if "(" = _x then
                                    _handled_expr
                                      ( (),
                                        fun (_j : int) ->
                                          value (fun (_s : string list) ->
                                              begin match _s with
                                              | [] -> _fail ()
                                              | _x :: _xs ->
                                                  if ")" = _x then
                                                    begin match _xs with
                                                    | [] -> _fail ()
                                                    | _x :: _xs ->
                                                        if "*" = _x then
                                                          _term
                                                            ( (),
                                                              fun (_j : int) ->
                                                                _k (_j * _j) )
                                                          >>= fun _b -> _b _xs
                                                        else _fail ()
                                                    end
                                                  else _fail ()
                                              end) )
                                    >>= fun _b -> _b _xs
                                  else _fail ()
                              end))
                  in
                  _factor ()
                else
                  let rec _factor _x =
                    call (Decide ()) (fun (_y : bool) ->
                        if _y then
                          let rec _handled_many1 _x =
                            let rec _checkNums _x =
                              begin match _x with
                              | [] ->
                                  _fail () >>= fun _x ->
                                  let rec _handled_many _x =
                                    call (Decide ()) (fun (_y : bool) ->
                                        if _y then
                                          (handler
                                             {
                                               value_clause =
                                                 (fun (_xs : string list) ->
                                                   let rec _handled_op _x =
                                                     begin match _x with
                                                     | [] -> value _xs
                                                     | _x :: _xs ->
                                                         value
                                                           (_x
                                                          :: _op (* @ *) _xs _xs)
                                                     end
                                                     >>= fun _i ->
                                                     let rec _handled_toNum _x =
                                                       let rec _handled_parseNum
                                                           (_l, _v) =
                                                         begin match _l with
                                                         | [] -> value _v
                                                         | _x :: _xs ->
                                                             begin match _x with
                                                             | "0" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 0) )
                                                             | "1" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 1) )
                                                             | "2" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 2) )
                                                             | "3" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 3) )
                                                             | "4" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 4) )
                                                             | "5" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 5) )
                                                             | "6" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 6) )
                                                             | "7" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 7) )
                                                             | "8" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 8) )
                                                             | "9" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 9) )
                                                             | _ -> _fail ()
                                                             end
                                                         end
                                                         >>= fun _y -> _k _y
                                                       in
                                                       _handled_parseNum (_x, 0)
                                                     in
                                                     _handled_toNum _i
                                                   in
                                                   _handled_op (_x :: []));
                                               effect_clauses =
                                                 (fun (type c)
                                                   (op : c Effect.t)
                                                   (k : (c, _) continuation)
                                                 ->
                                                   match op with
                                                   | Symbol (_c : string) ->
                                                       let _k y =
                                                         resume_copy k y
                                                       in
                                                       value
                                                         (fun
                                                           (_s : string list) ->
                                                           begin match _s with
                                                           | [] -> _fail ()
                                                           | _x :: _xs ->
                                                               if _c = _x then
                                                                 _k _x
                                                                 >>= fun _b ->
                                                                 _b _xs
                                                               else _fail ()
                                                           end)
                                                   | _ -> forward op k);
                                             }
                                             (fun (_x :
                                                    string list -> int computation)
                                                -> value _x)) (fun () -> _x ())
                                        else
                                          let rec _handled_op _x =
                                            (let _ys = [] in
                                             begin match _x with
                                             | [] -> value _ys
                                             | _x :: _xs ->
                                                 value (_x :: _op (* @ *) _xs _ys)
                                             end)
                                            >>= fun _i ->
                                            let rec _handled_toNum _x =
                                              let rec _handled_parseNum (_l, _v) =
                                                begin match _l with
                                                | [] -> value _v
                                                | _x :: _xs ->
                                                    begin match _x with
                                                    | "0" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 0)
                                                          )
                                                    | "1" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 1)
                                                          )
                                                    | "2" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 2)
                                                          )
                                                    | "3" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 3)
                                                          )
                                                    | "4" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 4)
                                                          )
                                                    | "5" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 5)
                                                          )
                                                    | "6" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 6)
                                                          )
                                                    | "7" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 7)
                                                          )
                                                    | "8" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 8)
                                                          )
                                                    | "9" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 9)
                                                          )
                                                    | _ -> _fail ()
                                                    end
                                                end
                                                >>= fun _y -> _k _y
                                              in
                                              _handled_parseNum (_x, 0)
                                            in
                                            _handled_toNum _i
                                          in
                                          _handled_op (_x :: []))
                                  in
                                  _handled_many _many1
                              | _x :: _xs ->
                                  call (Decide ()) (fun (_y : bool) ->
                                      if _y then
                                        value (fun (_s : string list) ->
                                            begin match _s with
                                            | [] -> _fail ()
                                            | _x :: _xs ->
                                                if _x = _x then
                                                  (let rec _handled_many _x =
                                                     call (Decide ())
                                                       (fun (_y : bool) ->
                                                         if _y then
                                                           (handler
                                                              {
                                                                value_clause =
                                                                  (fun (_xs :
                                                                         string
                                                                         list)
                                                                  ->
                                                                    let rec _handled_op
                                                                        _x =
                                                                      begin match
                                                                        _x
                                                                      with
                                                                      | [] ->
                                                                          value
                                                                            _xs
                                                                      | _x :: _xs
                                                                        ->
                                                                          value
                                                                            (_x
                                                                           :: _op
                                                                                (* @ *)
                                                                                _xs
                                                                                _xs
                                                                            )
                                                                      end
                                                                      >>=
                                                                      fun _i ->
                                                                      let rec _handled_toNum
                                                                          _x =
                                                                        let rec _handled_parseNum
                                                                            ( _l,
                                                                              _v
                                                                            ) =
                                                                          begin match
                                                                            _l
                                                                          with
                                                                          | [] ->
                                                                              value
                                                                                _v
                                                                          | _x
                                                                            :: _xs
                                                                            ->
                                                                              begin match
                                                                                _x
                                                                              with
                                                                              | "0"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  0
                                                                                  )
                                                                                  )
                                                                              | "1"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  1
                                                                                  )
                                                                                  )
                                                                              | "2"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  2
                                                                                  )
                                                                                  )
                                                                              | "3"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  3
                                                                                  )
                                                                                  )
                                                                              | "4"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  4
                                                                                  )
                                                                                  )
                                                                              | "5"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  5
                                                                                  )
                                                                                  )
                                                                              | "6"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  6
                                                                                  )
                                                                                  )
                                                                              | "7"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  7
                                                                                  )
                                                                                  )
                                                                              | "8"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  8
                                                                                  )
                                                                                  )
                                                                              | "9"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  9
                                                                                  )
                                                                                  )
                                                                              | _
                                                                                ->
                                                                                  _fail
                                                                                  ()
                                                                              end
                                                                          end
                                                                          >>=
                                                                          fun _y
                                                                          -> _k _y
                                                                        in
                                                                        _handled_parseNum
                                                                          (_x, 0)
                                                                      in
                                                                      _handled_toNum
                                                                        _i
                                                                    in
                                                                    _handled_op
                                                                      (_x :: []));
                                                                effect_clauses =
                                                                  (fun (type c)
                                                                    (op :
                                                                      c Effect.t)
                                                                    (k :
                                                                      ( c,
                                                                        _ )
                                                                      continuation)
                                                                  ->
                                                                    match op with
                                                                    | Symbol
                                                                        (_c :
                                                                          string)
                                                                      ->
                                                                        let _k y =
                                                                          resume_copy
                                                                            k y
                                                                        in
                                                                        value
                                                                          (fun
                                                                            (_s :
                                                                              string
                                                                              list)
                                                                          ->
                                                                            begin match
                                                                              _s
                                                                            with
                                                                            | []
                                                                              ->
                                                                                _fail
                                                                                  ()
                                                                            | _x
                                                                              :: _xs
                                                                              ->
                                                                                if
                                                                                  _c
                                                                                  = 
                                                                                  _x
                                                                                then
                                                                                  _k
                                                                                  _x
                                                                                  >>=
                                                                                  fun 
                                                                                  _b
                                                                                  ->
                                                                                  _b
                                                                                  _xs
                                                                                else
                                                                                  _fail
                                                                                  ()
                                                                            end)
                                                                    | _ ->
                                                                        forward op
                                                                          k);
                                                              }
                                                              (fun (_x :
                                                                     string list ->
                                                                     int
                                                                     computation)
                                                                 -> value _x))
                                                             (fun () -> _x ())
                                                         else
                                                           let rec _handled_op _x
                                                               =
                                                             (let _ys = [] in
                                                              begin match _x with
                                                              | [] -> value _ys
                                                              | _x :: _xs ->
                                                                  value
                                                                    (_x
                                                                   :: _op (* @ *)
                                                                        _xs _ys)
                                                              end)
                                                             >>= fun _i ->
                                                             let rec _handled_toNum
                                                                 _x =
                                                               let rec _handled_parseNum
                                                                   (_l, _v) =
                                                                 begin match
                                                                   _l
                                                                 with
                                                                 | [] -> value _v
                                                                 | _x :: _xs ->
                                                                     begin match
                                                                       _x
                                                                     with
                                                                     | "0" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 0
                                                                               )
                                                                           )
                                                                     | "1" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 1
                                                                               )
                                                                           )
                                                                     | "2" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 2
                                                                               )
                                                                           )
                                                                     | "3" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 3
                                                                               )
                                                                           )
                                                                     | "4" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 4
                                                                               )
                                                                           )
                                                                     | "5" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 5
                                                                               )
                                                                           )
                                                                     | "6" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 6
                                                                               )
                                                                           )
                                                                     | "7" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 7
                                                                               )
                                                                           )
                                                                     | "8" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 8
                                                                               )
                                                                           )
                                                                     | "9" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 9
                                                                               )
                                                                           )
                                                                     | _ ->
                                                                         _fail ()
                                                                     end
                                                                 end
                                                                 >>= fun _y ->
                                                                 _k _y
                                                               in
                                                               _handled_parseNum
                                                                 (_x, 0)
                                                             in
                                                             _handled_toNum _i
                                                           in
                                                           _handled_op (_x :: []))
                                                   in
                                                   _handled_many _many1)
                                                  >>= fun _b -> _b _xs
                                                else _fail ()
                                            end)
                                      else _checkNums _xs)
                              end
                            in
                            _checkNums
                              [ "0"; "1"; "2"; "3"; "4"; "5"; "6"; "7"; "8"; "9" ]
                          in
                          _handled_many1 ()
                        else
                          value (fun (_s : string list) ->
                              begin match _s with
                              | [] -> _fail ()
                              | _x :: _xs ->
                                  if "(" = _x then
                                    _handled_expr
                                      ( (),
                                        fun (_j : int) ->
                                          value (fun (_s : string list) ->
                                              begin match _s with
                                              | [] -> _fail ()
                                              | _x :: _xs ->
                                                  if ")" = _x then
                                                    _k _j >>= fun _b -> _b _xs
                                                  else _fail ()
                                              end) )
                                    >>= fun _b -> _b _xs
                                  else _fail ()
                              end))
                  in
                  _factor ())
          in
          _term
            ( (),
              fun (_i : int) ->
                value (fun (_s : string list) ->
                    begin match _s with
                    | [] -> _fail ()
                    | _x :: _xs ->
                        if "+" = _x then
                          _handled_expr ((), fun (_j : int) -> _k (_i + _j))
                          >>= fun _b -> _b _xs
                        else _fail ()
                    end) )
        else
          let rec _term (_x, _k) =
            call (Decide ()) (fun (_y : bool) ->
                if _y then
                  let rec _factor _x =
                    call (Decide ()) (fun (_y : bool) ->
                        if _y then
                          let rec _handled_many1 _x =
                            let rec _checkNums _x =
                              begin match _x with
                              | [] ->
                                  _fail () >>= fun _x ->
                                  let rec _handled_many _x =
                                    call (Decide ()) (fun (_y : bool) ->
                                        if _y then
                                          (handler
                                             {
                                               value_clause =
                                                 (fun (_xs : string list) ->
                                                   let rec _handled_op _x =
                                                     begin match _x with
                                                     | [] -> value _xs
                                                     | _x :: _xs ->
                                                         value
                                                           (_x
                                                          :: _op (* @ *) _xs _xs)
                                                     end
                                                     >>= fun _i ->
                                                     let rec _handled_toNum _x =
                                                       let rec _handled_parseNum
                                                           (_l, _v) =
                                                         begin match _l with
                                                         | [] -> value _v
                                                         | _x :: _xs ->
                                                             begin match _x with
                                                             | "0" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 0) )
                                                             | "1" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 1) )
                                                             | "2" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 2) )
                                                             | "3" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 3) )
                                                             | "4" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 4) )
                                                             | "5" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 5) )
                                                             | "6" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 6) )
                                                             | "7" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 7) )
                                                             | "8" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 8) )
                                                             | "9" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 9) )
                                                             | _ -> _fail ()
                                                             end
                                                         end
                                                         >>= fun _i ->
                                                         value
                                                           (fun
                                                             (_s : string list) ->
                                                             begin match _s with
                                                             | [] -> _fail ()
                                                             | _x :: _xs ->
                                                                 if "*" = _x then
                                                                   _term
                                                                     ( (),
                                                                       fun (_j :
                                                                             int)
                                                                       ->
                                                                         _k
                                                                           (_i
                                                                          * _j) )
                                                                   >>= fun _b ->
                                                                   _b _xs
                                                                 else _fail ()
                                                             end)
                                                       in
                                                       _handled_parseNum (_x, 0)
                                                     in
                                                     _handled_toNum _i
                                                   in
                                                   _handled_op (_x :: []));
                                               effect_clauses =
                                                 (fun (type c)
                                                   (op : c Effect.t)
                                                   (k : (c, _) continuation)
                                                 ->
                                                   match op with
                                                   | Symbol (_c : string) ->
                                                       let _k y =
                                                         resume_copy k y
                                                       in
                                                       value
                                                         (fun
                                                           (_s : string list) ->
                                                           begin match _s with
                                                           | [] -> _fail ()
                                                           | _x :: _xs ->
                                                               if _c = _x then
                                                                 _k _x
                                                                 >>= fun _b ->
                                                                 _b _xs
                                                               else _fail ()
                                                           end)
                                                   | _ -> forward op k);
                                             }
                                             (fun (_x :
                                                    string list -> int computation)
                                                -> value _x)) (fun () -> _x ())
                                        else
                                          let rec _handled_op _x =
                                            (let _ys = [] in
                                             begin match _x with
                                             | [] -> value _ys
                                             | _x :: _xs ->
                                                 value (_x :: _op (* @ *) _xs _ys)
                                             end)
                                            >>= fun _i ->
                                            let rec _handled_toNum _x =
                                              let rec _handled_parseNum (_l, _v) =
                                                begin match _l with
                                                | [] -> value _v
                                                | _x :: _xs ->
                                                    begin match _x with
                                                    | "0" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 0)
                                                          )
                                                    | "1" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 1)
                                                          )
                                                    | "2" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 2)
                                                          )
                                                    | "3" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 3)
                                                          )
                                                    | "4" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 4)
                                                          )
                                                    | "5" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 5)
                                                          )
                                                    | "6" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 6)
                                                          )
                                                    | "7" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 7)
                                                          )
                                                    | "8" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 8)
                                                          )
                                                    | "9" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 9)
                                                          )
                                                    | _ -> _fail ()
                                                    end
                                                end
                                                >>= fun _i ->
                                                value (fun (_s : string list) ->
                                                    begin match _s with
                                                    | [] -> _fail ()
                                                    | _x :: _xs ->
                                                        if "*" = _x then
                                                          _term
                                                            ( (),
                                                              fun (_j : int) ->
                                                                _k (_i * _j) )
                                                          >>= fun _b -> _b _xs
                                                        else _fail ()
                                                    end)
                                              in
                                              _handled_parseNum (_x, 0)
                                            in
                                            _handled_toNum _i
                                          in
                                          _handled_op (_x :: []))
                                  in
                                  _handled_many _many1
                              | _x :: _xs ->
                                  call (Decide ()) (fun (_y : bool) ->
                                      if _y then
                                        value (fun (_s : string list) ->
                                            begin match _s with
                                            | [] -> _fail ()
                                            | _x :: _xs ->
                                                if _x = _x then
                                                  (let rec _handled_many _x =
                                                     call (Decide ())
                                                       (fun (_y : bool) ->
                                                         if _y then
                                                           (handler
                                                              {
                                                                value_clause =
                                                                  (fun (_xs :
                                                                         string
                                                                         list)
                                                                  ->
                                                                    let rec _handled_op
                                                                        _x =
                                                                      begin match
                                                                        _x
                                                                      with
                                                                      | [] ->
                                                                          value
                                                                            _xs
                                                                      | _x :: _xs
                                                                        ->
                                                                          value
                                                                            (_x
                                                                           :: _op
                                                                                (* @ *)
                                                                                _xs
                                                                                _xs
                                                                            )
                                                                      end
                                                                      >>=
                                                                      fun _i ->
                                                                      let rec _handled_toNum
                                                                          _x =
                                                                        let rec _handled_parseNum
                                                                            ( _l,
                                                                              _v
                                                                            ) =
                                                                          begin match
                                                                            _l
                                                                          with
                                                                          | [] ->
                                                                              value
                                                                                _v
                                                                          | _x
                                                                            :: _xs
                                                                            ->
                                                                              begin match
                                                                                _x
                                                                              with
                                                                              | "0"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  0
                                                                                  )
                                                                                  )
                                                                              | "1"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  1
                                                                                  )
                                                                                  )
                                                                              | "2"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  2
                                                                                  )
                                                                                  )
                                                                              | "3"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  3
                                                                                  )
                                                                                  )
                                                                              | "4"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  4
                                                                                  )
                                                                                  )
                                                                              | "5"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  5
                                                                                  )
                                                                                  )
                                                                              | "6"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  6
                                                                                  )
                                                                                  )
                                                                              | "7"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  7
                                                                                  )
                                                                                  )
                                                                              | "8"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  8
                                                                                  )
                                                                                  )
                                                                              | "9"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  9
                                                                                  )
                                                                                  )
                                                                              | _
                                                                                ->
                                                                                  _fail
                                                                                  ()
                                                                              end
                                                                          end
                                                                          >>=
                                                                          fun _i
                                                                          ->
                                                                          value
                                                                            (fun
                                                                              (_s :
                                                                                string
                                                                                list)
                                                                            ->
                                                                              begin match
                                                                                _s
                                                                              with
                                                                              | []
                                                                                ->
                                                                                  _fail
                                                                                  ()
                                                                              | _x
                                                                                :: 
                                                                                _xs
                                                                                ->
                                                                                  if
                                                                                  "*"
                                                                                  = 
                                                                                  _x
                                                                                  then
                                                                                  _term
                                                                                  ( 
                                                                                  (),
                                                                                  fun 
                                                                                  (_j :
                                                                                  int)
                                                                                  ->
                                                                                  _k
                                                                                  (
                                                                                  _i
                                                                                * _j
                                                                                  )
                                                                                  )
                                                                                  >>=
                                                                                  fun 
                                                                                  _b
                                                                                  ->
                                                                                  _b
                                                                                  _xs
                                                                                  else
                                                                                  _fail
                                                                                  ()
                                                                              end)
                                                                        in
                                                                        _handled_parseNum
                                                                          (_x, 0)
                                                                      in
                                                                      _handled_toNum
                                                                        _i
                                                                    in
                                                                    _handled_op
                                                                      (_x :: []));
                                                                effect_clauses =
                                                                  (fun (type c)
                                                                    (op :
                                                                      c Effect.t)
                                                                    (k :
                                                                      ( c,
                                                                        _ )
                                                                      continuation)
                                                                  ->
                                                                    match op with
                                                                    | Symbol
                                                                        (_c :
                                                                          string)
                                                                      ->
                                                                        let _k y =
                                                                          resume_copy
                                                                            k y
                                                                        in
                                                                        value
                                                                          (fun
                                                                            (_s :
                                                                              string
                                                                              list)
                                                                          ->
                                                                            begin match
                                                                              _s
                                                                            with
                                                                            | []
                                                                              ->
                                                                                _fail
                                                                                  ()
                                                                            | _x
                                                                              :: _xs
                                                                              ->
                                                                                if
                                                                                  _c
                                                                                  = 
                                                                                  _x
                                                                                then
                                                                                  _k
                                                                                  _x
                                                                                  >>=
                                                                                  fun 
                                                                                  _b
                                                                                  ->
                                                                                  _b
                                                                                  _xs
                                                                                else
                                                                                  _fail
                                                                                  ()
                                                                            end)
                                                                    | _ ->
                                                                        forward op
                                                                          k);
                                                              }
                                                              (fun (_x :
                                                                     string list ->
                                                                     int
                                                                     computation)
                                                                 -> value _x))
                                                             (fun () -> _x ())
                                                         else
                                                           let rec _handled_op _x
                                                               =
                                                             (let _ys = [] in
                                                              begin match _x with
                                                              | [] -> value _ys
                                                              | _x :: _xs ->
                                                                  value
                                                                    (_x
                                                                   :: _op (* @ *)
                                                                        _xs _ys)
                                                              end)
                                                             >>= fun _i ->
                                                             let rec _handled_toNum
                                                                 _x =
                                                               let rec _handled_parseNum
                                                                   (_l, _v) =
                                                                 begin match
                                                                   _l
                                                                 with
                                                                 | [] -> value _v
                                                                 | _x :: _xs ->
                                                                     begin match
                                                                       _x
                                                                     with
                                                                     | "0" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 0
                                                                               )
                                                                           )
                                                                     | "1" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 1
                                                                               )
                                                                           )
                                                                     | "2" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 2
                                                                               )
                                                                           )
                                                                     | "3" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 3
                                                                               )
                                                                           )
                                                                     | "4" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 4
                                                                               )
                                                                           )
                                                                     | "5" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 5
                                                                               )
                                                                           )
                                                                     | "6" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 6
                                                                               )
                                                                           )
                                                                     | "7" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 7
                                                                               )
                                                                           )
                                                                     | "8" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 8
                                                                               )
                                                                           )
                                                                     | "9" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 9
                                                                               )
                                                                           )
                                                                     | _ ->
                                                                         _fail ()
                                                                     end
                                                                 end
                                                                 >>= fun _i ->
                                                                 value
                                                                   (fun
                                                                     (_s :
                                                                       string list)
                                                                   ->
                                                                     begin match
                                                                       _s
                                                                     with
                                                                     | [] ->
                                                                         _fail ()
                                                                     | _x :: _xs
                                                                       ->
                                                                         if
                                                                           "*"
                                                                           = _x
                                                                         then
                                                                           _term
                                                                             ( (),
                                                                               fun 
                                                                                 (_j :
                                                                                  int)
                                                                               ->
                                                                                 _k
                                                                                  (
                                                                                  _i
                                                                                * _j
                                                                                  )
                                                                             )
                                                                           >>=
                                                                           fun _b
                                                                           ->
                                                                           _b _xs
                                                                         else
                                                                           _fail
                                                                             ()
                                                                     end)
                                                               in
                                                               _handled_parseNum
                                                                 (_x, 0)
                                                             in
                                                             _handled_toNum _i
                                                           in
                                                           _handled_op (_x :: []))
                                                   in
                                                   _handled_many _many1)
                                                  >>= fun _b -> _b _xs
                                                else _fail ()
                                            end)
                                      else _checkNums _xs)
                              end
                            in
                            _checkNums
                              [ "0"; "1"; "2"; "3"; "4"; "5"; "6"; "7"; "8"; "9" ]
                          in
                          _handled_many1 ()
                        else
                          value (fun (_s : string list) ->
                              begin match _s with
                              | [] -> _fail ()
                              | _x :: _xs ->
                                  if "(" = _x then
                                    _handled_expr
                                      ( (),
                                        fun (_j : int) ->
                                          value (fun (_s : string list) ->
                                              begin match _s with
                                              | [] -> _fail ()
                                              | _x :: _xs ->
                                                  if ")" = _x then
                                                    begin match _xs with
                                                    | [] -> _fail ()
                                                    | _x :: _xs ->
                                                        if "*" = _x then
                                                          _term
                                                            ( (),
                                                              fun (_j : int) ->
                                                                _k (_j * _j) )
                                                          >>= fun _b -> _b _xs
                                                        else _fail ()
                                                    end
                                                  else _fail ()
                                              end) )
                                    >>= fun _b -> _b _xs
                                  else _fail ()
                              end))
                  in
                  _factor ()
                else
                  let rec _factor _x =
                    call (Decide ()) (fun (_y : bool) ->
                        if _y then
                          let rec _handled_many1 _x =
                            let rec _checkNums _x =
                              begin match _x with
                              | [] ->
                                  _fail () >>= fun _x ->
                                  let rec _handled_many _x =
                                    call (Decide ()) (fun (_y : bool) ->
                                        if _y then
                                          (handler
                                             {
                                               value_clause =
                                                 (fun (_xs : string list) ->
                                                   let rec _handled_op _x =
                                                     begin match _x with
                                                     | [] -> value _xs
                                                     | _x :: _xs ->
                                                         value
                                                           (_x
                                                          :: _op (* @ *) _xs _xs)
                                                     end
                                                     >>= fun _i ->
                                                     let rec _handled_toNum _x =
                                                       let rec _handled_parseNum
                                                           (_l, _v) =
                                                         begin match _l with
                                                         | [] -> value _v
                                                         | _x :: _xs ->
                                                             begin match _x with
                                                             | "0" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 0) )
                                                             | "1" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 1) )
                                                             | "2" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 2) )
                                                             | "3" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 3) )
                                                             | "4" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 4) )
                                                             | "5" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 5) )
                                                             | "6" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 6) )
                                                             | "7" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 7) )
                                                             | "8" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 8) )
                                                             | "9" ->
                                                                 _parseNum
                                                                   ( _xs,
                                                                     _createNumber
                                                                       (_v, 9) )
                                                             | _ -> _fail ()
                                                             end
                                                         end
                                                         >>= fun _y -> _k _y
                                                       in
                                                       _handled_parseNum (_x, 0)
                                                     in
                                                     _handled_toNum _i
                                                   in
                                                   _handled_op (_x :: []));
                                               effect_clauses =
                                                 (fun (type c)
                                                   (op : c Effect.t)
                                                   (k : (c, _) continuation)
                                                 ->
                                                   match op with
                                                   | Symbol (_c : string) ->
                                                       let _k y =
                                                         resume_copy k y
                                                       in
                                                       value
                                                         (fun
                                                           (_s : string list) ->
                                                           begin match _s with
                                                           | [] -> _fail ()
                                                           | _x :: _xs ->
                                                               if _c = _x then
                                                                 _k _x
                                                                 >>= fun _b ->
                                                                 _b _xs
                                                               else _fail ()
                                                           end)
                                                   | _ -> forward op k);
                                             }
                                             (fun (_x :
                                                    string list -> int computation)
                                                -> value _x)) (fun () -> _x ())
                                        else
                                          let rec _handled_op _x =
                                            (let _ys = [] in
                                             begin match _x with
                                             | [] -> value _ys
                                             | _x :: _xs ->
                                                 value (_x :: _op (* @ *) _xs _ys)
                                             end)
                                            >>= fun _i ->
                                            let rec _handled_toNum _x =
                                              let rec _handled_parseNum (_l, _v) =
                                                begin match _l with
                                                | [] -> value _v
                                                | _x :: _xs ->
                                                    begin match _x with
                                                    | "0" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 0)
                                                          )
                                                    | "1" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 1)
                                                          )
                                                    | "2" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 2)
                                                          )
                                                    | "3" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 3)
                                                          )
                                                    | "4" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 4)
                                                          )
                                                    | "5" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 5)
                                                          )
                                                    | "6" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 6)
                                                          )
                                                    | "7" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 7)
                                                          )
                                                    | "8" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 8)
                                                          )
                                                    | "9" ->
                                                        _parseNum
                                                          ( _xs,
                                                            _createNumber (_v, 9)
                                                          )
                                                    | _ -> _fail ()
                                                    end
                                                end
                                                >>= fun _y -> _k _y
                                              in
                                              _handled_parseNum (_x, 0)
                                            in
                                            _handled_toNum _i
                                          in
                                          _handled_op (_x :: []))
                                  in
                                  _handled_many _many1
                              | _x :: _xs ->
                                  call (Decide ()) (fun (_y : bool) ->
                                      if _y then
                                        value (fun (_s : string list) ->
                                            begin match _s with
                                            | [] -> _fail ()
                                            | _x :: _xs ->
                                                if _x = _x then
                                                  (let rec _handled_many _x =
                                                     call (Decide ())
                                                       (fun (_y : bool) ->
                                                         if _y then
                                                           (handler
                                                              {
                                                                value_clause =
                                                                  (fun (_xs :
                                                                         string
                                                                         list)
                                                                  ->
                                                                    let rec _handled_op
                                                                        _x =
                                                                      begin match
                                                                        _x
                                                                      with
                                                                      | [] ->
                                                                          value
                                                                            _xs
                                                                      | _x :: _xs
                                                                        ->
                                                                          value
                                                                            (_x
                                                                           :: _op
                                                                                (* @ *)
                                                                                _xs
                                                                                _xs
                                                                            )
                                                                      end
                                                                      >>=
                                                                      fun _i ->
                                                                      let rec _handled_toNum
                                                                          _x =
                                                                        let rec _handled_parseNum
                                                                            ( _l,
                                                                              _v
                                                                            ) =
                                                                          begin match
                                                                            _l
                                                                          with
                                                                          | [] ->
                                                                              value
                                                                                _v
                                                                          | _x
                                                                            :: _xs
                                                                            ->
                                                                              begin match
                                                                                _x
                                                                              with
                                                                              | "0"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  0
                                                                                  )
                                                                                  )
                                                                              | "1"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  1
                                                                                  )
                                                                                  )
                                                                              | "2"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  2
                                                                                  )
                                                                                  )
                                                                              | "3"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  3
                                                                                  )
                                                                                  )
                                                                              | "4"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  4
                                                                                  )
                                                                                  )
                                                                              | "5"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  5
                                                                                  )
                                                                                  )
                                                                              | "6"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  6
                                                                                  )
                                                                                  )
                                                                              | "7"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  7
                                                                                  )
                                                                                  )
                                                                              | "8"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  8
                                                                                  )
                                                                                  )
                                                                              | "9"
                                                                                ->
                                                                                  _parseNum
                                                                                  ( 
                                                                                  _xs,
                                                                                  _createNumber
                                                                                  ( 
                                                                                  _v,
                                                                                  9
                                                                                  )
                                                                                  )
                                                                              | _
                                                                                ->
                                                                                  _fail
                                                                                  ()
                                                                              end
                                                                          end
                                                                          >>=
                                                                          fun _y
                                                                          -> _k _y
                                                                        in
                                                                        _handled_parseNum
                                                                          (_x, 0)
                                                                      in
                                                                      _handled_toNum
                                                                        _i
                                                                    in
                                                                    _handled_op
                                                                      (_x :: []));
                                                                effect_clauses =
                                                                  (fun (type c)
                                                                    (op :
                                                                      c Effect.t)
                                                                    (k :
                                                                      ( c,
                                                                        _ )
                                                                      continuation)
                                                                  ->
                                                                    match op with
                                                                    | Symbol
                                                                        (_c :
                                                                          string)
                                                                      ->
                                                                        let _k y =
                                                                          resume_copy
                                                                            k y
                                                                        in
                                                                        value
                                                                          (fun
                                                                            (_s :
                                                                              string
                                                                              list)
                                                                          ->
                                                                            begin match
                                                                              _s
                                                                            with
                                                                            | []
                                                                              ->
                                                                                _fail
                                                                                  ()
                                                                            | _x
                                                                              :: _xs
                                                                              ->
                                                                                if
                                                                                  _c
                                                                                  = 
                                                                                  _x
                                                                                then
                                                                                  _k
                                                                                  _x
                                                                                  >>=
                                                                                  fun 
                                                                                  _b
                                                                                  ->
                                                                                  _b
                                                                                  _xs
                                                                                else
                                                                                  _fail
                                                                                  ()
                                                                            end)
                                                                    | _ ->
                                                                        forward op
                                                                          k);
                                                              }
                                                              (fun (_x :
                                                                     string list ->
                                                                     int
                                                                     computation)
                                                                 -> value _x))
                                                             (fun () -> _x ())
                                                         else
                                                           let rec _handled_op _x
                                                               =
                                                             (let _ys = [] in
                                                              begin match _x with
                                                              | [] -> value _ys
                                                              | _x :: _xs ->
                                                                  value
                                                                    (_x
                                                                   :: _op (* @ *)
                                                                        _xs _ys)
                                                              end)
                                                             >>= fun _i ->
                                                             let rec _handled_toNum
                                                                 _x =
                                                               let rec _handled_parseNum
                                                                   (_l, _v) =
                                                                 begin match
                                                                   _l
                                                                 with
                                                                 | [] -> value _v
                                                                 | _x :: _xs ->
                                                                     begin match
                                                                       _x
                                                                     with
                                                                     | "0" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 0
                                                                               )
                                                                           )
                                                                     | "1" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 1
                                                                               )
                                                                           )
                                                                     | "2" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 2
                                                                               )
                                                                           )
                                                                     | "3" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 3
                                                                               )
                                                                           )
                                                                     | "4" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 4
                                                                               )
                                                                           )
                                                                     | "5" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 5
                                                                               )
                                                                           )
                                                                     | "6" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 6
                                                                               )
                                                                           )
                                                                     | "7" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 7
                                                                               )
                                                                           )
                                                                     | "8" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 8
                                                                               )
                                                                           )
                                                                     | "9" ->
                                                                         _parseNum
                                                                           ( _xs,
                                                                             _createNumber
                                                                               ( _v,
                                                                                 9
                                                                               )
                                                                           )
                                                                     | _ ->
                                                                         _fail ()
                                                                     end
                                                                 end
                                                                 >>= fun _y ->
                                                                 _k _y
                                                               in
                                                               _handled_parseNum
                                                                 (_x, 0)
                                                             in
                                                             _handled_toNum _i
                                                           in
                                                           _handled_op (_x :: []))
                                                   in
                                                   _handled_many _many1)
                                                  >>= fun _b -> _b _xs
                                                else _fail ()
                                            end)
                                      else _checkNums _xs)
                              end
                            in
                            _checkNums
                              [ "0"; "1"; "2"; "3"; "4"; "5"; "6"; "7"; "8"; "9" ]
                          in
                          _handled_many1 ()
                        else
                          value (fun (_s : string list) ->
                              begin match _s with
                              | [] -> _fail ()
                              | _x :: _xs ->
                                  if "(" = _x then
                                    _handled_expr
                                      ( (),
                                        fun (_j : int) ->
                                          value (fun (_s : string list) ->
                                              begin match _s with
                                              | [] -> _fail ()
                                              | _x :: _xs ->
                                                  if ")" = _x then
                                                    _k _j >>= fun _b -> _b _xs
                                                  else _fail ()
                                              end) )
                                    >>= fun _b -> _b _xs
                                  else _fail ()
                              end))
                  in
                  _factor ())
          in
          _term ((), fun (_y : int) -> _k _y))
  
  let _handled_expr = _handled_expr
  
  let _parseTest =
   fun (() : unit) ->
    (closed_handler
       {
         value_clause =
           (fun (_x : string list -> int computation) ->
             (closed_handler
                {
                  value_clause = (fun (_x : int) -> _x :: []);
                  effect_clauses =
                    (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
                      match op with
                      | Decide (_ : unit) ->
                          let _k y = resume_copy k y in
                          _op (* @ *) (_k true) (_k false)
                      | Fail (_ : unit) -> []
                      | _ -> assert false);
                }
                (fun (_x : int list) -> _x)) (fun () ->
                 _x [ "4"; "3"; "*"; "("; "3"; "+"; "3"; ")" ]));
         effect_clauses =
           (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
             match op with
             | Decide (_ : unit) ->
                 let _k y = resume_copy k y in
                 _op (* @ *) (_k true) (_k false)
             | Fail (_ : unit) -> []
             | _ -> assert false);
       }
       (fun (_x : int list) -> _x)) (fun () ->
        _handled_expr
          ( (),
            fun (_y : int) ->
              value (fun (_s : string list) ->
                  begin match _s with [] -> value _y | _ -> _fail ()
                  end) ))
  
  let parseTest = _parseTest
  let _x = _parseTest ()
  let x = _x
  ======================================================================
  codegen/pm-1_fails.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Decide : unit -> bool Effect.t
  
  let _two = 2
  let two = _two
  let _three = 3
  let three = _three
  
  type intlist = IntNil | IntCons of (int * intlist);;
  
  _top_handler (fun () ->
      value
        ((let rec _concat _x (_x : intlist) =
            begin match _x with
            | IntNil -> _x
            | IntCons (_z, _zs) -> IntCons (_z, _concat _zs _x)
            end
          in
          closed_handler
            {
              value_clause = (fun (_x : int) -> IntCons (_x, IntNil));
              effect_clauses =
                (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
                  match op with
                  | Decide (() : unit) ->
                      let _k y = resume_copy k y in
                      _concat (_k true) (_k false)
                  | _ -> assert false);
            }
            (fun (_x : intlist) -> _x)) (fun () ->
             let rec _f _x =
               call (Decide ()) (fun (_y : bool) ->
                   if _y then value 2 else value 3)
             in
             _f ())))
  ======================================================================
  codegen/pm-2_passes.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Decide : unit -> bool Effect.t
  
  let _two = 2
  let two = _two
  let _three = 3
  let three = _three
  
  type intlist = IntNil | IntCons of (int * intlist);;
  
  _top_handler (fun () ->
      value
        (let rec _concat _x (_x : intlist) =
           begin match _x with
           | IntNil -> _x
           | IntCons (_z, _zs) -> IntCons (_z, _concat _zs _x)
           end
         in
         let rec _f _x =
           let _k =
            fun (_y : bool) ->
             if _y then IntCons (2, IntNil) else IntCons (3, IntNil)
           in
           _concat (_k true) (_k false)
         in
         _f ()))
  ======================================================================
  codegen/pm-3_passes.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Decide : unit -> bool Effect.t
  type intlist = IntNil | IntCons of (int * intlist);;
  
  _top_handler (fun () ->
      value
        (let rec _concat _x (_x : intlist) =
           begin match _x with
           | IntNil -> _x
           | IntCons (_z, _zs) -> IntCons (_z, _concat _zs _x)
           end
         in
         let _k =
          fun (_y : bool) ->
           if _y then
             let _k =
              fun (_y : bool) ->
               if _y then IntCons (10 - 0, IntNil) else IntCons (10 - 5, IntNil)
             in
             _concat (_k true) (_k false)
           else
             let _k =
              fun (_y : bool) ->
               if _y then IntCons (20 - 0, IntNil) else IntCons (20 - 5, IntNil)
             in
             _concat (_k true) (_k false)
         in
         _concat (_k true) (_k false)))
  ======================================================================
  codegen/poly_bind.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  let _f = fun (_ : 'ty) -> 5
  let f = _f
  ======================================================================
  codegen/queens.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Decide : unit -> bool Effect.t
  type _ Effect.t += Fail : unit -> empty Effect.t
  type queen = int * int
  type rows = RowsEmpty | RowsCons of (int * rows)
  type solution = SolutionEmpty | SolutionPlace of ((int * int) * solution)
  type solutions = SolutionsNil | SolutionsCons of (solution * solutions)
  type optional_solution = None | Some of solution
  type void = Void
  
  let _absurd = fun (_void : 'ty) -> match _void with _ -> assert false
  let absurd = _absurd
  
  let rec _op (* @ *) _x (_ys : solutions) =
    begin match _x with
    | SolutionsNil -> _ys
    | SolutionsCons (_x, _xs) -> SolutionsCons (_x, _op (* @ *) _xs _ys)
    end
  
  let _op (* @ *) = _op (* @ *)
  
  let _no_attack =
   fun ((_x, _y) : int * int) ((_x', _y') : int * int) ->
    _x <> _x' && _y <> _y' && abs (_x - _x') <> abs (_y - _y')
  
  let no_attack = _no_attack
  
  let rec _not_attacked _x (_qs : solution) =
    begin match _qs with
    | SolutionEmpty -> true
    | SolutionPlace (_x, _xs) -> _no_attack _x _x && _not_attacked _x _xs
    end
  
  let not_attacked = _not_attacked
  
  let _available =
   fun (_number_of_queens : int) (_x : int) (_qs : solution) ->
    let rec _loop (_possible, _y) =
      if _y < 1 then _possible
      else if _not_attacked (_x, _y) _qs then
        _loop (RowsCons (_y, _possible), _y - 1)
      else _loop (_possible, _y - 1)
    in
    _loop (RowsEmpty, _number_of_queens)
  
  let available = _available
  
  let rec _choose _x =
    begin match _x with
    | RowsEmpty ->
        call (Fail ()) (fun (_y : empty) -> match _y with _ -> assert false)
    | RowsCons (_x, _xs') ->
        call (Decide ()) (fun (_y : bool) ->
            if _y then value _x else _choose _xs')
    end
  
  let choose = _choose
  
  let _queens =
   fun (_number_of_queens : int) ->
    let rec _place (_x, _qs) =
      if _x > _number_of_queens then value _qs
      else
        _choose (_available _number_of_queens _x _qs) >>= fun _y ->
        _place (_x + 1, SolutionPlace ((_x, _y), _qs))
    in
    _place (1, SolutionEmpty)
  
  let queens = _queens
  
  let _queens_one_option =
   fun (_number_of_queens : int) ->
    let rec _place (_x, _qs) =
      if _x > _number_of_queens then Some _qs
      else
        let rec _handled_choose _x =
          begin match _x with
          | RowsEmpty -> None
          | RowsCons (_x, _xs') ->
              let _k =
               fun (_y : bool) ->
                if _y then _place (_x + 1, SolutionPlace ((_x, _x), _qs))
                else _handled_choose _xs'
              in
              begin match _k true with Some _x -> Some _x | None -> _k false
              end
          end
        in
        _handled_choose
          (let rec _loop (_possible, _y) =
             if _y < 1 then _possible
             else if _not_attacked (_x, _y) _qs then
               _loop (RowsCons (_y, _possible), _y - 1)
             else _loop (_possible, _y - 1)
           in
           _loop (RowsEmpty, _number_of_queens))
    in
    _place (1, SolutionEmpty)
  
  let queens_one_option = _queens_one_option
  
  let _queens_all =
   fun (_number_of_queens : int) ->
    let rec _place (_x, _qs) =
      if _x > _number_of_queens then SolutionsCons (_qs, SolutionsNil)
      else
        let rec _handled_choose _x =
          begin match _x with
          | RowsEmpty -> SolutionsNil
          | RowsCons (_x, _xs') ->
              let _k =
               fun (_y : bool) ->
                if _y then _place (_x + 1, SolutionPlace ((_x, _x), _qs))
                else _handled_choose _xs'
              in
              _op (* @ *) (_k true) (_k false)
          end
        in
        _handled_choose
          (let rec _loop (_possible, _y) =
             if _y < 1 then _possible
             else if _not_attacked (_x, _y) _qs then
               _loop (RowsCons (_y, _possible), _y - 1)
             else _loop (_possible, _y - 1)
           in
           _loop (RowsEmpty, _number_of_queens))
    in
    _place (1, SolutionEmpty)
  
  let queens_all = _queens_all
  
  let _queens_one_cps =
   fun (_number_of_queens : int) ->
    (let rec _place (_x, _qs) =
       if _x > _number_of_queens then
         coer_arrow coer_refl_ty (coer_return coer_refl_ty)
           (fun (_ : unit -> solution computation) -> _qs)
       else
         let rec _handled_choose _x (_x : unit -> solution computation) =
           begin match _x with
           | RowsEmpty -> _x ()
           | RowsCons (_x, _xs') ->
               let _k =
                fun (_y : bool) ->
                 if _y then _place (_x + 1, SolutionPlace ((_x, _x), _qs))
                 else _handled_choose _xs'
               in
               _k true (fun (_ : unit) -> _k false _x)
           end
         in
         _handled_choose
           (let rec _loop (_possible, _y) =
              if _y < 1 then _possible
              else if _not_attacked (_x, _y) _qs then
                _loop (RowsCons (_y, _possible), _y - 1)
              else _loop (_possible, _y - 1)
            in
            _loop (RowsEmpty, _number_of_queens))
     in
     value (_place (1, SolutionEmpty)))
    >>= fun _b ->
    _b (fun (() : unit) ->
        call (Fail ()) (fun (_y : empty) -> match _y with _ -> assert false))
  
  let queens_one_cps = _queens_one_cps
  ======================================================================
  codegen/range.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Fetch : unit -> int Effect.t
  type int_list = Nil | Cons of (int * int_list)
  
  let _test =
   fun (_n : int) ->
    let rec _range (_x, _k) =
      begin match _x with
      | 0 -> _k Nil
      | _ -> _range (_x - 1, fun (_b : int_list) -> _k (Cons (42, _b)))
      end
    in
    _range (_n, fun (_x : int_list) -> _x)
  
  let test = _test
  
  type _ Effect.t += GeneratorPut : int -> unit Effect.t
  type _ Effect.t += GeneratorGet : unit -> int Effect.t
  type _ Effect.t += GeneratorProduce : int -> int Effect.t
  
  let _testGenerator =
   fun (_m : int) ->
    let rec _sum _x (_x : int) =
      if _x = 0 then _x else _sum (_x - 1) (_x + (_x mod 42))
    in
    _sum _m _m
  
  let testGenerator = _testGenerator
  ======================================================================
  codegen/rec1.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  ;;
  
  _top_handler (fun () ->
      value
        (let rec _f _x = () in
         _f 1))
  ======================================================================
  codegen/rec2.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  ;;
  
  _top_handler (fun () -> value 10)
  ======================================================================
  codegen/redefine_local.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Ping : unit -> unit Effect.t
  
  let _test_simple = fun (_x : 'ty) -> ((), 1)
  let test_simple = _test_simple
  let _test_simple2 = fun (() : unit) -> ()
  let test_simple2 = _test_simple2
  ======================================================================
  codegen/reuse_toplevel_handler.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  let _h =
   fun _cmd ->
    handler
      {
        value_clause = (fun (_x : 'ty) -> value _x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with _ -> forward op k);
      }
      (fun (_x : 'ty) -> value _x)
      _cmd
  
  let h = _h;;
  
  _top_handler (fun () -> value 1);;
  _top_handler (fun () -> value (1, 2))
  ======================================================================
  codegen/substitution.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  let _decide_func = fun (_bl : bool) -> if _bl then 10 else 20
  let decide_func = _decide_func
  ======================================================================
  codegen/test-handle_effect_skip.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  ;;
  
  _top_handler (fun () -> call (Print "hello\n") (fun (_y : unit) -> value 42))
  ======================================================================
  codegen/test1.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Op : int -> int Effect.t
  ======================================================================
  codegen/test10.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Op : int -> int Effect.t
  ======================================================================
  codegen/test11.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Op1 : int -> int Effect.t
  type _ Effect.t += Op2 : int -> int Effect.t
  ======================================================================
  codegen/test12.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Op1 : int -> int Effect.t
  type _ Effect.t += Op2 : int -> int Effect.t;;
  
  _top_handler (fun () ->
      value
        (handler
           {
             value_clause = (fun (_x : int) -> value _x);
             effect_clauses =
               (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
                 match op with
                 | Op1 (_n : int) ->
                     let _k y = resume k y in
                     value 1
                 | Op2 (_n : int) ->
                     let _k y = resume k y in
                     value 2
                 | _ -> forward op k);
           }
           (fun (_x : int) -> value _x)))
  ======================================================================
  codegen/test13.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Op1 : int -> int Effect.t
  type _ Effect.t += Op2 : int -> int Effect.t;;
  
  _top_handler (fun () -> value 1)
  ======================================================================
  codegen/test14.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type integer = int
  type _ Effect.t += Op : unit -> int Effect.t;;
  
  _top_handler (fun () ->
      value (fun (_y : int) -> call (Op ()) (fun (_y : int) -> value (_y + _y))))
  ======================================================================
  codegen/test15.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type foo = A | B of bar
  and bar = { x : foo }
  
  type _ Effect.t += Op1 : int -> bar Effect.t
  type _ Effect.t += Op2 : bar -> foo Effect.t
  type _ Effect.t += Op3 : foo -> int Effect.t;;
  
  _top_handler (fun () ->
      value (fun (_a : int) ->
          call (Op1 10) (fun (_y : bar) ->
              call (Op2 _y) (fun (_y : foo) ->
                  call (Op3 _y) (fun (_y : int) -> value (_a + _y))))))
  ======================================================================
  codegen/test16.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Get : unit -> int Effect.t
  type _ Effect.t += Put : int -> unit Effect.t;;
  
  _top_handler (fun () ->
      value
        (let rec _loop _x (_x : int) =
           if 0 < _x then _loop (_x - 1) (_x + 1) else ()
         in
         _loop 10 0))
  ======================================================================
  codegen/test17.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type my_ty = Cons of my_ty;;
  
  _top_handler (fun () -> value (fun (Cons _argmnt : my_ty) -> Cons _argmnt))
  ======================================================================
  codegen/test18.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type nat = Zero | Succ of nat;;
  
  _top_handler (fun () ->
      value
        (let rec _add _x (_x : nat) =
           begin match _x with Zero -> _x | Succ _n -> Succ (_add _x _n)
           end
         in
         _add))
  ======================================================================
  codegen/test19.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type nat = Zero | Succ of nat;;
  
  _top_handler (fun () ->
      value (fun ((_w, _k, _num) : nat * nat * int) (_x : nat * nat * int) ->
          begin match _x with
          | Zero, Zero, 0 -> (_w, _k, Zero, 0, 0)
          | Zero, _z, _n -> (Zero, _z, Zero, _num, _n)
          | _x, Zero, _n -> (Zero, _w, _x, 1, _n)
          | _, _, _ -> (Zero, Zero, Zero, 0, 0)
          end))
  ======================================================================
  codegen/test2.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Op : int -> int Effect.t
  ======================================================================
  codegen/test20.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  let rec _even _x = _x = 0 || _odd (_x - 1)
  and _odd _x = if _x = 0 then false else _even (_x - 1)
  
  let even, odd = (_even, _odd)
  ======================================================================
  codegen/test21.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  ;;
  
  _top_handler (fun () -> value (1, true))
  ======================================================================
  codegen/test3.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  ;;
  
  _top_handler (fun () ->
      value
        (handler
           {
             value_clause = (fun (_x : 'ty) -> value _x);
             effect_clauses =
               (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
                 match op with _ -> forward op k);
           }
           (fun (_x : 'ty) -> value _x)))
  ======================================================================
  codegen/test4.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  ;;
  
  _top_handler (fun () -> value 1)
  ======================================================================
  codegen/test5.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Op : int -> int Effect.t;;
  
  _top_handler (fun () ->
      value
        (handler
           {
             value_clause = (fun (_id : int) -> value _id);
             effect_clauses =
               (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
                 match op with
                 | Op (_n : int) ->
                     let _k y = resume k y in
                     value 2
                 | _ -> forward op k);
           }
           (fun (_x : int) -> value _x)))
  ======================================================================
  codegen/test6.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Op : int -> int Effect.t;;
  
  _top_handler (fun () -> value 1)
  ======================================================================
  codegen/test7.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Op : int -> int Effect.t;;
  
  _top_handler (fun () -> value 2)
  ======================================================================
  codegen/test8.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Op : int -> int Effect.t;;
  
  _top_handler (fun () -> value 2)
  ======================================================================
  codegen/test9.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Op : int -> int Effect.t;;
  
  _top_handler (fun () -> value 1)
  ======================================================================
  codegen/top-letrec_fails.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Decide : unit -> bool Effect.t
  type intlist = IntNil | IntCons of (int * intlist)
  
  let rec _concat _x (_x : intlist) =
    begin match _x with
    | IntNil -> _x
    | IntCons (_z, _zs) -> IntCons (_z, _concat _zs _x)
    end
  
  let concat = _concat;;
  
  _top_handler (fun () -> value IntNil)
  ======================================================================
  codegen/tree.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type tree = Empty | Node of (tree * int * tree)
  type _ Effect.t += Choose : unit -> bool Effect.t
  
  let _tester =
   fun (_k : int) ->
    let _leaf = fun (_a : int) -> Node (Empty, _a * _k, Empty) in
    let _bot =
     fun (_t : tree) (_t2 : tree) ->
      Node
        ( Node (Node (_t, 0, _t2), 2, _leaf 13),
          5,
          Node (_leaf 9, 7, Node (_t2, 3, Node (_leaf 3, 5, _t2))) )
    in
    _bot
      (Node (_bot (_leaf 3) (_leaf 4), 10, _bot (_leaf 1) (_leaf 3)))
      (_bot
         (Node (_bot (_leaf 3) (_leaf 4), 10, _bot (_leaf 1) (_leaf 3)))
         (_leaf 10))
  
  let tester = _tester
  let _max = fun (_a : 'ty) (_b : 'ty) -> if _a > _b then _a else _b
  let max = _max
  
  let _effect_max =
   fun (_m : int) ->
    let rec _find_max (_x, _k) =
      begin match _x with
      | Empty -> _k 0
      | Node (Empty, _x, Empty) -> _k _x
      | Node (_left, _x, _right) ->
          let _k =
           fun (_y : bool) ->
            if _y then _find_max (_left, fun (_next : int) -> _k (_x + _next))
            else _find_max (_right, fun (_next : int) -> _k (_x + _next))
          in
          _max (_k true) (_k false)
      end
    in
    _find_max (_tester _m, fun (_x : int) -> _x)
  
  let effect_max = _effect_max
  let _test_max = fun (_m : int) -> _effect_max _m
  let test_max = _test_max
  let _op = fun (_x : int) (_y : int) -> _x - (3 * _y)
  let op = _op
  let _max = fun (_a : 'ty) (_b : 'ty) -> if _a > _b then _a else _b
  let max = _max
  
  type intlist = Nil | Cons of (int * intlist)
  
  let rec _op (* @ *) _x (_ys : intlist) =
    begin match _x with
    | Nil -> _ys
    | Cons (_x, _xs) -> Cons (_x, _op (* @ *) _xs _ys)
    end
  
  let _op (* @ *) = _op (* @ *)
  
  let _test_general =
   fun (_m : int) ->
    let rec _maxl _x (_x : intlist) =
      begin match _x with Nil -> _x | Cons (_x, _xs) -> _maxl (_max _x _x) _xs
      end
    in
    _maxl 0
      (let rec _explore (_x, _k) =
         begin match _x with
         | Empty -> _k 0
         | Node (_left, _x, _right) ->
             let _k =
              fun (_y : bool) ->
               if _y then _explore (_left, fun (_b : int) -> _k (_x - (3 * _b)))
               else _explore (_right, fun (_b : int) -> _k (_x - (3 * _b)))
             in
             _op (* @ *) (_k true) (_k false)
         end
       in
       _explore (_tester _m, fun (_x : int) -> Cons (_x, Nil)))
  
  let test_general = _test_general
  
  let _test_general_loop =
   fun (_m : int) ->
    let rec _maxl _x (_x : intlist) =
      begin match _x with Nil -> _x | Cons (_x, _xs) -> _maxl (_max _x _x) _xs
      end
    in
    let ____t = _tester _m in
    let rec _looper _x (_s : int) =
      if _x = 0 then _s
      else
        _looper (_x - 1)
          (_s
          + _maxl 0
              (let rec _explore (_x, _k) =
                 begin match _x with
                 | Empty -> _k 0
                 | Node (_left, _x, _right) ->
                     let _k =
                      fun (_y : bool) ->
                       if _y then
                         _explore (_left, fun (_b : int) -> _k (_x - (3 * _b)))
                       else _explore (_right, fun (_b : int) -> _k (_x - (3 * _b)))
                     in
                     _op (* @ *) (_k true) (_k false)
                 end
               in
               _explore (____t, fun (_x : int) -> Cons (_x, Nil))))
    in
    _looper 100 0
  
  let test_general_loop = _test_general_loop
  
  type _ Effect.t += Get : unit -> int Effect.t
  
  let _absurd = fun (_void : 'ty) -> match _void with _ -> assert false
  let absurd = _absurd
  
  let _test_leaf_state =
   fun (_m : int) ->
    let rec _maxl _x (_x : intlist) =
      begin match _x with Nil -> _x | Cons (_x, _xs) -> _maxl (_max _x _x) _xs
      end
    in
    let rec _populate_leafs _x (_n : int) =
      if _x = _n then Nil else Cons (_x * 3, _populate_leafs (_x + 1) _n)
    in
    _maxl 0
      (let rec _explore (_x, _k) =
         begin match _x with
         | Empty -> call (Get ()) (fun (_y : int) -> _k _y)
         | Node (_left, _x, _right) ->
             let _k =
              fun (_y : bool) ->
               if _y then _explore (_left, fun (_b : int) -> _k (_x - (3 * _b)))
               else _explore (_right, fun (_b : int) -> _k (_x - (3 * _b)))
             in
             (_k true >>= fun _b -> value (_op (* @ *) _b)) >>= fun _b ->
             _k false >>= fun _b -> value (_b _b)
         end
       in
       let rec _explore (_x, _k) =
         begin match _x with
         | Empty ->
             fun (_s : intlist) ->
               begin match _s with
               | Cons (_x, _rest) ->
                   (closed_handler
                      {
                        value_clause =
                          (fun (_y : intlist) -> fun (_ : intlist) -> _y);
                        effect_clauses =
                          (fun (type c)
                            (op : c Effect.t)
                            (k : (c, _) continuation)
                          ->
                            match op with
                            | Get (() : unit) ->
                                let _k y = resume_copy k y in
                                fun (_s : intlist) ->
                                  begin match _s with
                                  | Cons (_x, _rest) -> _k _x _rest
                                  | Nil -> Nil
                                  end
                            | _ -> assert false);
                      }
                      (fun (_x : intlist -> intlist) -> _x))
                     (fun () -> _k _x)
                     _rest
               | Nil -> Nil
               end
         | Node (_left, _x, _right) ->
             let _k =
              fun (_y : bool) ->
               if _y then _explore (_left, fun (_b : int) -> _k (_x - (3 * _b)))
               else _explore (_right, fun (_b : int) -> _k (_x - (3 * _b)))
             in
             (closed_handler
                {
                  value_clause =
                    (fun (_b : intlist) ->
                      let rec _handled_op _x =
                        (closed_handler
                           {
                             value_clause =
                               (fun (_b : intlist) ->
                                 let _y =
                                   begin match _x with
                                   | Nil -> _b
                                   | Cons (_x, _xs) ->
                                       Cons (_x, _op (* @ *) _xs _b)
                                   end
                                 in
                                 fun (_ : intlist) -> _y);
                             effect_clauses =
                               (fun (type c)
                                 (op : c Effect.t)
                                 (k : (c, _) continuation)
                               ->
                                 match op with
                                 | Get (() : unit) ->
                                     let _k y = resume_copy k y in
                                     fun (_s : intlist) ->
                                       begin match _s with
                                       | Cons (_x, _rest) -> _k _x _rest
                                       | Nil -> Nil
                                       end
                                 | _ -> assert false);
                           }
                           (fun (_x : intlist -> intlist) -> _x)) (fun () ->
                            _k false)
                      in
                      _handled_op _b);
                  effect_clauses =
                    (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
                      match op with
                      | Get (() : unit) ->
                          let _k y = resume_copy k y in
                          fun (_s : intlist) ->
                            begin match _s with
                            | Cons (_x, _rest) -> _k _x _rest
                            | Nil -> Nil
                            end
                      | _ -> assert false);
                }
                (fun (_x : intlist -> intlist) -> _x)) (fun () -> _k true)
         end
       in
       _explore
         (_tester _m, fun (_x : int) -> value (Cons (_x, Nil)))
         (_populate_leafs 0 154))
  
  let test_leaf_state = _test_leaf_state
  
  let _test_leaf_state_loop =
   fun (_m : int) ->
    let rec _maxl _x (_x : intlist) =
      begin match _x with Nil -> _x | Cons (_x, _xs) -> _maxl (_max _x _x) _xs
      end
    in
    let rec _populate_leafs _x (_n : int) =
      if _x = _n then Nil else Cons (_x * 3, _populate_leafs (_x + 1) _n)
    in
    let ____leafs = _populate_leafs 0 154 in
    let ____t = _tester _m in
    let rec _looper _x (_s : int) =
      if _x = 0 then _s
      else
        _looper (_x - 1)
          (_s
          + _maxl 0
              (let rec _explore (_x, _k) =
                 begin match _x with
                 | Empty -> call (Get ()) (fun (_y : int) -> _k _y)
                 | Node (_left, _x, _right) ->
                     let _k =
                      fun (_y : bool) ->
                       if _y then
                         _explore (_left, fun (_b : int) -> _k (_x - (3 * _b)))
                       else _explore (_right, fun (_b : int) -> _k (_x - (3 * _b)))
                     in
                     (_k true >>= fun _b -> value (_op (* @ *) _b)) >>= fun _b ->
                     _k false >>= fun _b -> value (_b _b)
                 end
               in
               let rec _explore (_x, _k) =
                 begin match _x with
                 | Empty ->
                     fun (_s : intlist) ->
                       begin match _s with
                       | Cons (_x, _rest) ->
                           (closed_handler
                              {
                                value_clause =
                                  (fun (_y : intlist) -> fun (_ : intlist) -> _y);
                                effect_clauses =
                                  (fun (type c)
                                    (op : c Effect.t)
                                    (k : (c, _) continuation)
                                  ->
                                    match op with
                                    | Get (() : unit) ->
                                        let _k y = resume_copy k y in
                                        fun (_s : intlist) ->
                                          begin match _s with
                                          | Cons (_x, _rest) -> _k _x _rest
                                          | Nil -> Nil
                                          end
                                    | _ -> assert false);
                              }
                              (fun (_x : intlist -> intlist) -> _x))
                             (fun () -> _k _x)
                             _rest
                       | Nil -> Nil
                       end
                 | Node (_left, _x, _right) ->
                     let _k =
                      fun (_y : bool) ->
                       if _y then
                         _explore (_left, fun (_b : int) -> _k (_x - (3 * _b)))
                       else _explore (_right, fun (_b : int) -> _k (_x - (3 * _b)))
                     in
                     (closed_handler
                        {
                          value_clause =
                            (fun (_b : intlist) ->
                              let rec _handled_op _x =
                                (closed_handler
                                   {
                                     value_clause =
                                       (fun (_b : intlist) ->
                                         let _y =
                                           begin match _x with
                                           | Nil -> _b
                                           | Cons (_x, _xs) ->
                                               Cons (_x, _op (* @ *) _xs _b)
                                           end
                                         in
                                         fun (_ : intlist) -> _y);
                                     effect_clauses =
                                       (fun (type c)
                                         (op : c Effect.t)
                                         (k : (c, _) continuation)
                                       ->
                                         match op with
                                         | Get (() : unit) ->
                                             let _k y = resume_copy k y in
                                             fun (_s : intlist) ->
                                               begin match _s with
                                               | Cons (_x, _rest) -> _k _x _rest
                                               | Nil -> Nil
                                               end
                                         | _ -> assert false);
                                   }
                                   (fun (_x : intlist -> intlist) -> _x))
                                  (fun () -> _k false)
                              in
                              _handled_op _b);
                          effect_clauses =
                            (fun (type c)
                              (op : c Effect.t)
                              (k : (c, _) continuation)
                            ->
                              match op with
                              | Get (() : unit) ->
                                  let _k y = resume_copy k y in
                                  fun (_s : intlist) ->
                                    begin match _s with
                                    | Cons (_x, _rest) -> _k _x _rest
                                    | Nil -> Nil
                                    end
                              | _ -> assert false);
                        }
                        (fun (_x : intlist -> intlist) -> _x)) (fun () -> _k true)
                 end
               in
               _explore
                 (____t, fun (_x : int) -> value (Cons (_x, Nil)))
                 ____leafs))
    in
    _looper 100 0
  
  let test_leaf_state_loop = _test_leaf_state_loop
  
  type _ Effect.t += Set : int -> unit Effect.t
  
  let _test_leaf_state_update =
   fun (_m : int) ->
    let rec _maxl _x (_x : intlist) =
      begin match _x with Nil -> _x | Cons (_x, _xs) -> _maxl (_max _x _x) _xs
      end
    in
    _maxl 0
      (let rec _explore (_x, _k) =
         begin match _x with
         | Empty -> call (Get ()) (fun (_y : int) -> _k _y)
         | Node (_left, _x, _right) ->
             call
               (Set (_x * _x))
               (fun (_y : unit) ->
                 let _k =
                  fun (_y : bool) ->
                   if _y then
                     _explore (_left, fun (_b : int) -> _k (_x - (3 * _b)))
                   else _explore (_right, fun (_b : int) -> _k (_x - (3 * _b)))
                 in
                 (_k true >>= fun _b -> value (_op (* @ *) _b)) >>= fun _b ->
                 _k false >>= fun _b -> value (_b _b))
         end
       in
       let rec _explore (_x, _k) (_x : int) =
         begin match _x with
         | Empty ->
             (closed_handler
                {
                  value_clause = (fun (_y : intlist) -> fun (_ : int) -> _y);
                  effect_clauses =
                    (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
                      match op with
                      | Get (() : unit) ->
                          let _k y = resume_copy k y in
                          fun (_s : int) -> _k _s _s
                      | Set (_s : int) ->
                          let _k y = resume_copy k y in
                          fun (_ : int) -> _k () _s
                      | _ -> assert false);
                }
                (fun (_x : int -> intlist) -> _x))
               (fun () -> _k _x)
               _x
         | Node (_left, _x, _right) ->
             (let _k =
               fun (_y : bool) ->
                if _y then _explore (_left, fun (_b : int) -> _k (_x - (3 * _b)))
                else _explore (_right, fun (_b : int) -> _k (_x - (3 * _b)))
              in
              (closed_handler
                 {
                   value_clause =
                     (fun (_b : intlist) ->
                       let rec _handled_op _x =
                         (closed_handler
                            {
                              value_clause =
                                (fun (_b : intlist) ->
                                  let _y =
                                    begin match _x with
                                    | Nil -> _b
                                    | Cons (_x, _xs) ->
                                        Cons (_x, _op (* @ *) _xs _b)
                                    end
                                  in
                                  fun (_ : int) -> _y);
                              effect_clauses =
                                (fun (type c)
                                  (op : c Effect.t)
                                  (k : (c, _) continuation)
                                ->
                                  match op with
                                  | Get (() : unit) ->
                                      let _k y = resume_copy k y in
                                      fun (_s : int) -> _k _s _s
                                  | Set (_s : int) ->
                                      let _k y = resume_copy k y in
                                      fun (_ : int) -> _k () _s
                                  | _ -> assert false);
                            }
                            (fun (_x : int -> intlist) -> _x)) (fun () ->
                             _k false)
                       in
                       _handled_op _b);
                   effect_clauses =
                     (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
                       match op with
                       | Get (() : unit) ->
                           let _k y = resume_copy k y in
                           fun (_s : int) -> _k _s _s
                       | Set (_s : int) ->
                           let _k y = resume_copy k y in
                           fun (_ : int) -> _k () _s
                       | _ -> assert false);
                 }
                 (fun (_x : int -> intlist) -> _x)) (fun () -> _k true))
               (_x * _x)
         end
       in
       _explore (_tester _m, fun (_x : int) -> value (Cons (_x, Nil))) (( ~- ) 1))
  
  let test_leaf_state_update = _test_leaf_state_update
  
  let _test_leaf_state_update_loop =
   fun (_m : int) ->
    let rec _maxl _x (_x : intlist) =
      begin match _x with Nil -> _x | Cons (_x, _xs) -> _maxl (_max _x _x) _xs
      end
    in
    let ____t = _tester _m in
    let rec _looper _x (_s : int) =
      if _x = 0 then _s
      else
        _looper (_x - 1)
          (_s
          + _maxl 0
              (let rec _explore (_x, _k) =
                 begin match _x with
                 | Empty -> call (Get ()) (fun (_y : int) -> _k _y)
                 | Node (_left, _x, _right) ->
                     call
                       (Set (_x * _x))
                       (fun (_y : unit) ->
                         let _k =
                          fun (_y : bool) ->
                           if _y then
                             _explore (_left, fun (_b : int) -> _k (_x - (3 * _b)))
                           else
                             _explore
                               (_right, fun (_b : int) -> _k (_x - (3 * _b)))
                         in
                         (_k true >>= fun _b -> value (_op (* @ *) _b))
                         >>= fun _b ->
                         _k false >>= fun _b -> value (_b _b))
                 end
               in
               let rec _explore (_x, _k) (_x : int) =
                 begin match _x with
                 | Empty ->
                     (closed_handler
                        {
                          value_clause =
                            (fun (_y : intlist) -> fun (_ : int) -> _y);
                          effect_clauses =
                            (fun (type c)
                              (op : c Effect.t)
                              (k : (c, _) continuation)
                            ->
                              match op with
                              | Get (() : unit) ->
                                  let _k y = resume_copy k y in
                                  fun (_s : int) -> _k _s _s
                              | Set (_s : int) ->
                                  let _k y = resume_copy k y in
                                  fun (_ : int) -> _k () _s
                              | _ -> assert false);
                        }
                        (fun (_x : int -> intlist) -> _x))
                       (fun () -> _k _x)
                       _x
                 | Node (_left, _x, _right) ->
                     (let _k =
                       fun (_y : bool) ->
                        if _y then
                          _explore (_left, fun (_b : int) -> _k (_x - (3 * _b)))
                        else
                          _explore (_right, fun (_b : int) -> _k (_x - (3 * _b)))
                      in
                      (closed_handler
                         {
                           value_clause =
                             (fun (_b : intlist) ->
                               let rec _handled_op _x =
                                 (closed_handler
                                    {
                                      value_clause =
                                        (fun (_b : intlist) ->
                                          let _y =
                                            begin match _x with
                                            | Nil -> _b
                                            | Cons (_x, _xs) ->
                                                Cons (_x, _op (* @ *) _xs _b)
                                            end
                                          in
                                          fun (_ : int) -> _y);
                                      effect_clauses =
                                        (fun (type c)
                                          (op : c Effect.t)
                                          (k : (c, _) continuation)
                                        ->
                                          match op with
                                          | Get (() : unit) ->
                                              let _k y = resume_copy k y in
                                              fun (_s : int) -> _k _s _s
                                          | Set (_s : int) ->
                                              let _k y = resume_copy k y in
                                              fun (_ : int) -> _k () _s
                                          | _ -> assert false);
                                    }
                                    (fun (_x : int -> intlist) -> _x)) (fun () ->
                                     _k false)
                               in
                               _handled_op _b);
                           effect_clauses =
                             (fun (type c)
                               (op : c Effect.t)
                               (k : (c, _) continuation)
                             ->
                               match op with
                               | Get (() : unit) ->
                                   let _k y = resume_copy k y in
                                   fun (_s : int) -> _k _s _s
                               | Set (_s : int) ->
                                   let _k y = resume_copy k y in
                                   fun (_ : int) -> _k () _s
                               | _ -> assert false);
                         }
                         (fun (_x : int -> intlist) -> _x)) (fun () -> _k true))
                       (_x * _x)
                 end
               in
               _explore
                 (____t, fun (_x : int) -> value (Cons (_x, Nil)))
                 (( ~- ) 1)))
    in
    _looper 100 0
  
  let test_leaf_state_update_loop = _test_leaf_state_update_loop
  
  let _test_leaf_state_update_merged_handler =
   fun (_m : int) ->
    let rec _maxl _x (_x : intlist) =
      begin match _x with Nil -> _x | Cons (_x, _xs) -> _maxl (_max _x _x) _xs
      end
    in
    _maxl 0
      (let rec _explore (_x, _k) (_x : int) =
         begin match _x with
         | Empty -> _k _x _x
         | Node (_left, _x, _right) ->
             (let _k =
               fun (_y : bool) ->
                if _y then _explore (_left, fun (_b : int) -> _k (_x - (3 * _b)))
                else _explore (_right, fun (_b : int) -> _k (_x - (3 * _b)))
              in
              fun (_s : int) -> _op (* @ *) (_k true _s) (_k false _s))
               (_x * _x)
         end
       in
       _explore
         (_tester _m, fun (_y : int) (_ : int) -> Cons (_y, Nil))
         (( ~- ) 1))
  
  let test_leaf_state_update_merged_handler =
    _test_leaf_state_update_merged_handler
  
  let _test_leaf_state_update_merged_handler_loop =
   fun (_m : int) ->
    let rec _maxl _x (_x : intlist) =
      begin match _x with Nil -> _x | Cons (_x, _xs) -> _maxl (_max _x _x) _xs
      end
    in
    let ____t = _tester _m in
    let rec _looper _x (_s : int) =
      if _x = 0 then _s
      else
        _looper (_x - 1)
          (_s
          + _maxl 0
              (let rec _explore (_x, _k) (_x : int) =
                 begin match _x with
                 | Empty -> _k _x _x
                 | Node (_left, _x, _right) ->
                     (let _k =
                       fun (_y : bool) ->
                        if _y then
                          _explore (_left, fun (_b : int) -> _k (_x - (3 * _b)))
                        else
                          _explore (_right, fun (_b : int) -> _k (_x - (3 * _b)))
                      in
                      fun (_s : int) -> _op (* @ *) (_k true _s) (_k false _s))
                       (_x * _x)
                 end
               in
               _explore
                 (____t, fun (_y : int) (_ : int) -> Cons (_y, Nil))
                 (( ~- ) 1)))
    in
    _looper 100 0
  
  let test_leaf_state_update_merged_handler_loop =
    _test_leaf_state_update_merged_handler_loop
  ======================================================================
  codegen/two_inputs.eff
  ----------------------------------------------------------------------
  (* primitive effect *)
  type _ Effect.t += Print : string -> unit Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Read : unit -> string Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Raise : string -> empty Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomInt : int -> int Effect.t
  
  (* primitive effect *)
  type _ Effect.t += RandomFloat : float -> float Effect.t
  
  (* primitive effect *)
  type _ Effect.t += Write : (string * string) -> unit Effect.t
  
  let _top_handler c =
    closed_handler
      {
        value_clause = (fun x -> x);
        effect_clauses =
          (fun (type c) (op : c Effect.t) (k : (c, _) continuation) ->
            match op with
            | Print s ->
                print_string s;
                resume k ()
            | Read () -> resume k (read_line ())
            | Raise _ -> failwith "Not supported"
            | RandomInt i -> resume k (Random.int i)
            | RandomFloat f -> resume k (Random.float f)
            | Write _ -> failwith "Not supported"
            | _ -> failwith "Unhandled operation");
      }
      (fun x -> x)
      c
  
  type _ Effect.t += Decide : unit -> bool Effect.t
  type int_list = Nil | Cons of (int * int_list);;
  
  _top_handler (fun () ->
      value
        (let rec _op (* @ *) _x (_ys : int_list) =
           begin match _x with
           | Nil -> _ys
           | Cons (_x, _xs) -> Cons (_x, _op (* @ *) _xs _ys)
           end
         in
         let _k =
          fun (_y : bool) -> if _y then Cons (10, Nil) else Cons (20, Nil)
         in
         _op (* @ *) (_k true) (_k false)))
-------------------------------------------------------------------------------
