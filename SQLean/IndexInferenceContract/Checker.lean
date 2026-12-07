import SQLean.IndexInferenceContract.Spec
import SQLean.ZippedProjection.Checker

namespace SQLean.IndexInferenceContract
open Advanced SelectContract CatalogStatementContract.Rows

def profileName := "sqlean-pg16-partial-arbiter-v0.1"
private def gap := Failure.unsupported ⟨"partial_unique_index", "A typed array projection and a matching catalog-backed unique index are required"⟩
private def required {α : Type} (v : Option α) : Except Failure {x // v = some x} :=
  match v with | some x => .ok ⟨x,rfl⟩ | none => .error gap
private def need (p : Prop) [Decidable p] : Except Failure (PLift p) := if h : p then .ok ⟨h⟩ else .error gap

def check (p : Profile) (s : NominalContract.Snapshot) (cat : Catalog) (ps : SelectContract.ParameterEnv) (state : State)
    (cmd : Advanced.Statement) : Except Failure (Certificate p s cat ps state cmd) := do
  match form : cmd with
  | .insert ⟨name,alias,cols,.query q,some ⟨some (.columns indexes),.nothing,some pred⟩,[],schema,none⟩ =>
    match binding : cat.filter (fun t => t.matchesReference name schema) with
    | [tab] =>
      let ⟨fields,resolved⟩ ← required (tab.columns.mapM (field s tab))
      let source ← ZippedProjection.check p s ps q
      let ⟨written,targets⟩ ← required (CatalogStatementContract.Writes.targets fields cols source.output.length)
      let ⟨assignments⟩ ← need (source.output.length = written.length ∧ (source.output.zip written).all (fun (a,b) => accepts a b))
      let ⟨arbiter⟩ ← need (infers state tab ⟨tab,alias,fields⟩ indexes pred = true)
      let ⟨env⟩ ← need (WellFormedEnvironment cat ps ∧ CatalogStatementContract.Declared s cat ps ∧ CollationEnvironment p cat)
      let ⟨order⟩ ← need (ParameterOrder source.uses)
      return ⟨source.uses,env.1,env.2.1,env.2.2,form.symm ▸ Body.insert binding resolved source.valid targets assignments arbiter,order⟩
    | _ => throw gap
  | _ => throw gap
end SQLean.IndexInferenceContract
