import SQLean.CallableDefinitionContract.Spec
import SQLean.OperatorObjectContract.Json
import SQLean.SelectContract.ExpressionChecker

namespace SQLean.CallableDefinitionContract
open Advanced SelectContract
open Lean (Json toJson FromJson ToJson fromJson?)
deriving instance FromJson, ToJson for AggregateRow, State
deriving instance ToJson for Dependency

def decode (source : String) : Except String (Option State) := do
  let some val := (← (← Json.parse source).getObj?).get? "callableDefinitionState" | return none
  let state : State ← fromJson? val
  unless toJson state == val do throw "Unexpected or missing callable definition state fields"
  return some state

private def failure : Issue → Failure
  | .sql code => invalid ("postgresql." ++ code) "A PostgreSQL aggregate or operator declaration precondition failed"
  | .outside msg => unsupported "callable_definition.coverage" msg

private def observe (r : Result α) : Except Failure {x // r = .ok x} := do
  match h : r with
  | .ok x => return ⟨x,h⟩
  | .error e => throw (failure e)

private def run (s : State) : (c : CallableDefinition) → Except Failure {after // Transition s c after}
  | .operator path opts => do
    let ⟨r,n⟩ ← observe (names s path)
    let ⟨after,h⟩ ← observe (operator s r opts)
    return ⟨after,.operator n h⟩
  | .aggregate repl path decl opts => do
    let ⟨r,n⟩ ← observe (names s path)
    let ⟨after,h⟩ ← observe (aggregate s repl r decl opts)
    return ⟨after,.aggregate n h⟩

def check (input : Option State) (c : CallableDefinition) (fuel : Nat := 1024) : Except Failure (Certificate input c) := do
  if fuel == 0 then throw exhausted
  match h : input with
  | none => throw (failure (.outside "Supply callableDefinitionState"))
  | some s =>
    if valid : legal s then
      let ⟨after,step⟩ ← run s c
      if validOut : legal after then return ⟨s,h,valid,after,step,validOut⟩
    throw (failure (.outside "Consistent callable catalogs, permissions, links and OIDs"))

end SQLean.CallableDefinitionContract
