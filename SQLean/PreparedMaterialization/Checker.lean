import SQLean.PreparedMaterialization.Spec
import SQLean.PreparedContract.Checker
import Lean.Data.Json

namespace SQLean.PreparedMaterialization
open Advanced SelectContract
open Lean (FromJson ToJson Json fromJson? toJson)
deriving instance FromJson, ToJson for Space
deriving instance FromJson, ToJson for Site
deriving instance ToJson for Placement

def decode (source : String) : Except String (Option Site) := do
  let some value := (← (← Json.parse source).getObj?).get? "executeIntoState" | return none
  let s : Site ← fromJson? value
  unless toJson s == value do throw "Unexpected or missing CREATE TABLE AS EXECUTE metadata"
  return some s

private def failure : Issue → Failure
  | .outside msg => unsupported "execute_into.coverage" msg
  | .sql code => invalid ("postgresql." ++ code) "The PostgreSQL CREATE TABLE AS EXECUTE precondition failed"

private def observe (result : Result α) : Except Failure {v // result = .ok v} := do
  match h : result with
  | .error e => throw (failure e)
  | .ok v => return ⟨v,h⟩

def check (p : Profile) (st : Option State) (site : Option Site) (reg : PreparedContract.Registry)
    (c : ExecuteInto) (run : Bool) (fuel : Nat := 1024) (explained : Bool := false) : Except Failure (Certificate p st site reg c run explained) := do
  if fuel == 0 then throw exhausted
  match hs : st, hx : site with
  | some s, some x =>
    unless (reg.map (·.definition.name) ++ x.otherPrepared).Nodup do
      throw (invalid "execute_into.catalog" "Prepared names must identify one session entry")
    if wf : legal x s then
      let ⟨id,resolved⟩ ← observe (target s x c)
      if occupied : MaterializationContract.occupied s id = true then
        if g : c.guarded then
          return ⟨s,hs,x,hx,wf,id,resolved,_,none,.skipped occupied g⟩
        throw (failure (.sql "42P07"))
      else
        match found : PreparedContract.named reg c.prepared with
        | [] =>
          if x.otherPrepared.contains c.prepared then throw (failure (.outside "non-SELECT prepared statement"))
          throw (failure (.sql "26000"))
        | [e] =>
          let cert ← PreparedContract.check p (MaterializationContract.catalog s) reg (.execute c.prepared c.args) fuel
          let ⟨vals,args⟩ ← observe (arguments c e)
          if plan : explained = true then
            match write : e.definition.body with
            | .mutation (.insert ins) =>
              let ⟨(after,phys),effects⟩ ← observe (explainInsert s x c id vals ins e.output run)
              if shape : cert.output = e.output then
                if final : after.all MaterializationContract.legal = true then
                  return ⟨s,hs,x,hx,wf,id,resolved,_,_,.insert plan (by simpa using occupied)
                    found write cert shape args effects final⟩
              throw (invalid "execute_into.catalog" "Inconsistent updated heap or prepared INSERT descriptor")
            | .mutation _ => throw (failure (.outside "EXPLAIN needs the effects of the prepared write"))
            | _ => pure ()
          let ⟨q,bound⟩ ← observe (boundDefinition s vals e.definition.body)
          if running : run then
            let ⟨(after,phys),stored⟩ ← observe (storage s x c id q e.output)
            if shape : cert.output = e.output then
              if final : MaterializationContract.legal after then
                return ⟨s,hs,x,hx,wf,id,resolved,_,_,running ▸ Valid.created (by simpa using occupied) found cert shape args bound stored final⟩
            throw (invalid "execute_into.catalog" "Inconsistent prepared result or successor catalog")
          else
            have planOnly : run = false := by simpa using running
            return ⟨s,hs,x,hx,wf,id,resolved,_,_,planOnly ▸ Valid.planned (by simpa using occupied) found cert args bound⟩
        | _ => throw (invalid "execute_into.catalog" "Duplicate prepared statement name")
    else throw (invalid "execute_into.catalog" "Inconsistent physical defaults or materialization state")
  | _, _ => throw (failure (.outside "Supply the materialization catalog, effective tablespaces, access method and session namespace"))

end SQLean.PreparedMaterialization
