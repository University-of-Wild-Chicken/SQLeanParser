import SQLean.StructuredTypeContract.Spec
import SQLean.BaseTypeContract.Checker
import SQLean.CollationVersionContract.Json
namespace SQLean.StructuredTypeContract
open Advanced SelectContract
open Lean (Json toJson FromJson ToJson fromJson?)
deriving instance FromJson, ToJson for Opclass, RangeRow, Constructor, Cast, Attribute, Composite, AlterRelation, State

def decode (source : String) : Except String (Option State) := do
  let some val := (← (← Json.parse source).getObj?).get? "structuredTypeState" | return none
  let s : State ← fromJson? val
  unless toJson s == val do throw "Unexpected or missing structured type catalog fields"
  return some s

private def failure : Issue → Failure
  | .sql code => invalid ("postgresql." ++ code) "The PostgreSQL structured type declaration precondition failed"
  | .outside msg => unsupported "structured_type.coverage" msg

private def observe (r : Result α) : Except Failure {x // r = .ok x} := do
  match h : r with
  | .ok x => return ⟨x,h⟩
  | .error e => throw (failure e)

private def run (s : State) : (c : StructuredTypeDDL) → Except Failure {r // Transition s c r}
  | .range ns opts => do let ⟨r,h⟩ ← observe (range s ns opts); return ⟨r,.range h⟩
  | .composite ns fields => do let ⟨r,h⟩ ← observe (composite s ns fields); return ⟨r,.composite h⟩
  | .alterComposite ns cmds => do let ⟨r,h⟩ ← observe (alterComposite s ns cmds); return ⟨r,.alterComposite h⟩

def check (input : Option State) (c : StructuredTypeDDL) (fuel : Nat := 1024) : Except Failure (Certificate input c) := do
  if fuel == 0 then throw exhausted
  match h : input with
  | none => throw (failure (.outside "Supply structuredTypeState"))
  | some s =>
    if valid : legal s then
      let ⟨after,step⟩ ← run s c
      if shape : WellShaped c then
        if validOut : legal after then return ⟨s,h,valid,after,shape,step,validOut⟩
      else
        throw (failure (.outside "catalog inconsistent with PostgreSQL type definition constraints"))
    throw (failure (.outside "Consistent type, collation, namespace and allocation catalogs"))

end SQLean.StructuredTypeContract
