import SQLean.AdvancedSyntax
import SQLean.PostgresGrammar.Entry

namespace SQLean.PostgresGrammar.TypedModes
open Advanced

inductive AssignmentMode where
  | one | two | three
  deriving Repr, BEq, DecidableEq, Inhabited

def AssignmentMode.entry : AssignmentMode → RawParseMode
  | .one => .plpgsqlAssign1 | .two => .plpgsqlAssign2 | .three => .plpgsqlAssign3

def AssignmentMode.nameCount : AssignmentMode → Nat
  | .one => 1 | .two => 2 | .three => 3

inductive TargetRoot where
  | variable (name : Name) | parameter (number : Nat)
  deriving Repr, BEq, Inhabited

structure Assignment where
  target : TargetRoot
  indirection : List RoutineNameStep
  colonEquals : Bool
  value : Advanced.Query
  deriving Repr, BEq, Inhabited

/-- PostgreSQL wraps expression-mode output as SelectStmt. The assign mode
sets nnames independently of the number of components actually written. -/
inductive Fragment : RawParseMode → Type where
  | typeName (type : RoutineTargetType) : Fragment .typeName
  | expression (query : Advanced.Query) : Fragment .plpgsqlExpr
  | assignment (mode : AssignmentMode) (cmd : Assignment) : Fragment mode.entry
  deriving Repr

end SQLean.PostgresGrammar.TypedModes
