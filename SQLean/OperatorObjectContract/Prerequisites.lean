import SQLean.OperatorObjectContract.Spec
import SQLean.ObjectPrerequisites

namespace SQLean.OperatorObjectContract
open Advanced
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15, complete type identities and overloads in the indicated search path, roles and deletion dependencies.",
  "An unguarded postfix operator cannot resolve. Operand or namespace checks can fail first."]

structure Inspection (source : String) (cmd : Cmd) where
  context : ObjectPrerequisites.Compact source
  blocked : Bool
  checked : postfixConflict cmd = blocked

def inspect? (source : String) (cmd : Cmd) : Option (Inspection source cmd) := do
  match cmd with
  | .alter .. | .alterDefinition .. => none
  | _ => return ⟨← ObjectPrerequisites.compact? source,_,rfl⟩

theorem Inspection.refutes (r : Inspection source cmd) (bad : r.blocked = true) :
    ¬ Nonempty (Certificate state cmd) :=
  noPostfix (r.checked.trans bad)

private def operator (id : WrittenOperatorIdentity) : Json :=
  Json.mkObj [("path",toJson id.path), ("left",toJson id.left.isSome), ("right",toJson id.right.isSome)]

private def aggregate (path : List Name) (direct : Nat) (ordered : Option Nat) : Json :=
  Json.mkObj [("path",toJson path), ("direct",toJson direct), ("ordered",toJson ordered)]

private def describe : Cmd → String × Bool × Bool × List Json
  | .dropOperatorDefinitions g c xs => ("pg_operator",g,c,xs.map operator)
  | .dropOperators g c xs => ("pg_operator",g,c,xs.map fun x => operator (asWritten x))
  | .dropAggregateDefinitions g c xs =>
    ("pg_proc",g,c,xs.map fun x => aggregate x.path x.direct.length (x.ordered.map List.length))
  | .dropAggregates g c xs =>
    ("pg_proc",g,c,xs.map fun x =>
      aggregate (x.ref.schema.toList ++ [x.ref.name]) x.direct.length (x.ordered.map List.length))
  | .alter .. | .alterDefinition .. => ("pg_operator",false,false,[])

def Inspection.json (r : Inspection source cmd) : Json :=
  let (catalog,g,c,xs) := describe cmd
  Json.mkObj [("kind",toJson "operator-drop-prerequisites"), ("stage",toJson "catalog-check"),
    ("status",toJson (if r.blocked then "invalid" else "unsupported")),
    ("resolution",toJson (if r.blocked then "postfix" else "lookup")),
    ("catalog",toJson catalog), ("ifExists",toJson g), ("cascade",toJson c), ("targets",toJson xs),
    ("conditions",toJson conditions), ("obligations",Lean.Json.arr #[Json.mkObj [
      ("field",toJson "operatorObjectState"), ("type",toJson "OperatorObjectContract.State")]])]

end SQLean.OperatorObjectContract
