import SQLean.BaseTypeContract.Spec
import SQLean.SelectContract.ExpressionChecker
import Lean.Data.Json

namespace SQLean.BaseTypeContract
open Advanced SelectContract
open Lean (FromJson ToJson Json fromJson? toJson)
deriving instance FromJson, ToJson for Namespace
deriving instance FromJson, ToJson for Routine
deriving instance FromJson, ToJson for TypeRow
deriving instance FromJson, ToJson for State
deriving instance ToJson for Dependency

def decode (source : String) : Except String (Option State) := do
  let some val := (← (← Json.parse source).getObj?).get? "baseTypeState" | return none
  let s : State ← fromJson? val
  unless toJson s == val do throw "Unexpected or missing PostgreSQL base type snapshot fields"
  return some s

private def failure : Issue → Failure
  | .outside msg => unsupported "base_type.coverage" msg
  | .sql code => invalid ("postgresql." ++ code) "The PostgreSQL type definition precondition failed"

private def observe (r : Result α) : Except Failure {x // r = .ok x} := do
  match h : r with
  | .ok x => return ⟨x,h⟩
  | .error e => throw (failure e)

private def run (s : State) : (c : BaseTypeDDL) → Except Failure {r // Transition s c r}
  | ⟨path,.shell⟩ => do
    let ⟨(ns,n),target⟩ ← observe (creation s path)
    let ⟨none,fresh⟩ ← observe (occupied s ns.name n true) | throw (failure (.outside "shell namespace"))
    let ⟨(_oid,_next),alloc⟩ ← observe (allocate s)
    return ⟨_,.shell target fresh alloc⟩
  | ⟨path,.define opts⟩ => do
    let ⟨(ns,n),target⟩ ← observe (creation s path)
    let ⟨some old,found⟩ ← observe (occupied s ns.name n false) | throw (failure (.outside "shell OID"))
    let ⟨_base,defn⟩ ← observe (define s old opts)
    let ⟨_a,name⟩ ← observe (arrayName s ns.name n)
    let ⟨(_oid,_next),alloc⟩ ← observe (allocate s)
    return ⟨_,.define target found defn name alloc⟩
  | ⟨path,.settings opts⟩ => do
    let ⟨old,found⟩ ← observe (lookupType s path)
    let ⟨changed,edit⟩ ← observe (settings s old opts)
    let ⟨after,children⟩ ← observe (propagate s old changed opts)
    return ⟨after,.settings found edit children⟩

def check (input : Option State) (c : BaseTypeDDL) (fuel : Nat := 1024) : Except Failure (Certificate input c) := do
  if fuel == 0 then throw exhausted
  match h : input with
  | none => throw (failure (.outside "Supply baseTypeState"))
  | some s =>
    if valid : legal s then
      let ⟨r,step⟩ ← run s c
      if final : legal r then return ⟨s,h,valid,r,step,final⟩
    throw (failure (.outside "Consistent type names, support signatures and fresh OIDs"))

end SQLean.BaseTypeContract
