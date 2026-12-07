import SQLean.SelectContract.ScalarSignatures

namespace SQLean.AssignmentContract
open SelectContract

/-- This fragment admits implicit casts, assignment coercion among built-in
integer types (pg_cast.dat), untyped NULL, and raw string literals
assigned to collatable string types. Other assignment-only casts and literal
input functions need further rules. Actual conversion can fail at runtime. -/
def assignable (expr : Advanced.Expr) (type : ExprType) (target : ScalarType) : Bool :=
  match expr, type with
  | .null, none => true
  | .literal (.text _), _ => target.isString
  | _, some t => implicitCast t.base target ||
    ([ScalarType.smallInt, .int32, .int64].contains t.base && [.smallInt, .int32, .int64].contains target)
  | _, none => false

end SQLean.AssignmentContract
