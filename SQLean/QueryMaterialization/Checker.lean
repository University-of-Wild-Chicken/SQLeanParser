import SQLean.QueryMaterialization.Spec
import SQLean.SelectContract.Checker

namespace SQLean.QueryMaterialization
open Advanced SelectContract PreparedMaterialization

private def sql (code : String) := invalid ("postgresql." ++ code) "Query materialization failed a PostgreSQL precondition"
private def gap (reason : String) := unsupported "query_materialization.coverage" reason
private def observe (result : Result α) : Except Failure {v // result = .ok v} := do
  match h : result with
  | .error (.sql code) => throw (sql code)
  | .error (.outside reason) => throw (gap reason)
  | .ok v => return ⟨v,h⟩

def check (p : Profile) (st : Option State) (site : Option Site) (c : QueryInto) (mode : Mode)
    (fuel : Nat := 1024) (standalone : Bool := true) :
    Except Failure (Certificate p st site c mode) := do
  if fuel == 0 then throw exhausted
  if single : c.innerInto = none then
    match hs : st, hx : site with
    | some s, some x =>
      if wf : legal x s then
        let typed ← checkQuery p (MaterializationContract.catalog s) [] c.query fuel
        let ⟨bound,hbind⟩ ← (show Except Failure {q // MaterializationContract.bindDefinition s c.query = some q} from
          match MaterializationContract.bindDefinition s c.query with
          | none => .error (gap "bound source dependencies")
          | some q => .ok ⟨q,rfl⟩)
        let ⟨source,refs⟩ ← observe (sourceRelation s bound)
        if perm : !c.materialized || (c.destination.persistence != .unlogged && source.all (fun r => x.temporarySchema != some r.id.schema)) then
          let ⟨id,resolved⟩ ← observe (destinationTarget s x c.destination)
          let mk := fun {after physical} (proof : Transition s x c id bound typed.output source mode after physical) =>
            Certificate.mk s hs x hx wf single typed.output typed.valid bound hbind source refs perm id resolved after physical proof
          if occ : MaterializationContract.occupied s id then
            if guarded : c.destination.guarded then return mk (.skipped occ guarded)
            throw (sql "42P07")
          else
            have absent : MaterializationContract.occupied s id = false := by simpa using occ
            if planning : mode = .plan then
              if readable : source.all (fun r => s.superuser || r.owner == s.actor || r.readers.contains s.actor) then
                return mk (planning ▸ Transition.plan absent readable)
              throw (sql "42501")
            else
              if readable : (mode == .create && !c.withData) || source.all (fun r => s.superuser || r.owner == s.actor || r.readers.contains s.actor) then
                let ⟨(after,phys),stored⟩ ← observe (createStorage s x c id bound typed.output)
                if final : MaterializationContract.legal after then return mk (.created planning absent readable stored final)
                throw (gap "successor relation inventory")
              throw (sql "42501")
        throw (sql "0A000")
      throw (invalid "query_materialization.catalog" "Inconsistent relation inventory or physical defaults")
    | _, _ =>
      if view : c.materialized = true then
        if persist : c.destination.persistence = .unlogged then
          if standalone && mode == .create && standaloneSource c.query then
            if let .ok _ := checkQuery p [] [] c.query fuel then
              have _refuted : ¬ Nonempty (Certificate p st site c mode) := unlogged_no_certificate view persist
              throw (sql "0A000")
      throw (gap "Supply the relation inventory and effective physical defaults")
  throw (sql "42601")

end SQLean.QueryMaterialization
