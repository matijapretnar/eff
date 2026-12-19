module Primitives = Language.Primitives

let primitive_source = function
  | Primitives.CompareEq -> "( = )"
  | Primitives.CompareGe -> "( >= )"
  | Primitives.CompareGt -> "( > )"
  | Primitives.CompareLe -> "( <= )"
  | Primitives.CompareLt -> "( < )"
  | Primitives.CompareNe -> "( <> )"
  | Primitives.FloatAcos -> "acos"
  | Primitives.FloatAdd -> "( +. )"
  | Primitives.FloatAsin -> "asin"
  | Primitives.FloatAtan -> "atan"
  | Primitives.FloatCos -> "cos"
  | Primitives.FloatDiv -> "( /. )"
  | Primitives.FloatExp -> "exp"
  | Primitives.FloatExpm1 -> "expm1"
  | Primitives.FloatInfinity -> "infinity"
  | Primitives.FloatLog -> "log"
  | Primitives.FloatLog1p -> "log1p"
  | Primitives.FloatMul -> "( *. )"
  | Primitives.FloatNaN -> "nan"
  | Primitives.FloatNeg -> "( ~-. )"
  | Primitives.FloatNegInfinity -> "neg_infinity"
  | Primitives.FloatOfInt -> "float_of_int"
  | Primitives.FloatSin -> "sin"
  | Primitives.FloatSqrt -> "sqrt"
  | Primitives.FloatSub -> "( -. )"
  | Primitives.FloatTan -> "tan"
  | Primitives.IntegerAdd -> "( + )"
  | Primitives.IntegerDiv -> "( / )"
  | Primitives.IntegerMod -> "( mod )"
  | Primitives.IntegerMul -> "( * )"
  | Primitives.IntegerNeg -> "( ~- )"
  | Primitives.IntegerAbs -> "abs"
  | Primitives.IntegerPow -> "( ** )"
  | Primitives.IntegerSub -> "( - )"
  | Primitives.IntOfFloat -> "int_of_float"
  | Primitives.StringConcat -> "( ^ )"
  | Primitives.StringLength -> "String.length"
  | Primitives.StringOfFloat -> "string_of_float"
  | Primitives.StringOfInt -> "string_of_int"
  | Primitives.StringSub -> "sub"
  | Primitives.ToString -> "to_string"

(* How the top-level handler runs a primitive operation: the parameter and
   the body of its clause, which resumes the continuation [k] *)
let top_level_handler_source = function
  | Primitives.Print -> ("s", "print_string s; resume k ()")
  | Primitives.RandomInt -> ("i", "resume k (Random.int i)")
  | Primitives.RandomFloat -> ("f", "resume k (Random.float f)")
  | Primitives.Read -> ("()", "resume k (read_line ())")
  | Primitives.Raise -> ("_", "failwith \"Not supported\"")
  | Primitives.Write -> ("_", "failwith \"Not supported\"")
