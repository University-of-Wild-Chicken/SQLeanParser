import SQLean.ExplainContract.CommandSpec
import SQLean.MutationContract.Checker
import SQLean.MutationTreeContract.Checker
import SQLean.WithContract.Checker
import SQLean.CursorContract.Checker
import SQLean.MaterializationContract.Checker
import SQLean.PreparedContract.Checker
import SQLean.PreparedMaterialization.Checker
import SQLean.QueryMaterialization.Checker

namespace SQLean.ExplainContract
open Advanced SelectContract

private def requireProof (p : Prop) [Decidable p] (f : Failure) : Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error f

def checkCommand (i : Inputs) (options : List ExplainOption) (child : ExplainChild) (fuel : Nat) :
    Except Failure (CommandCertificate i options child) := do
  if fuel == 0 then throw exhausted
  if let some code := explainOptionError options then throw (invalid ("postgresql." ++ code) "Invalid EXPLAIN option or argument")
  let ⟨ok⟩ ← requireProof (OptionsValid options) (invalid "postgresql.22023" "Conflicting EXPLAIN instrumentation options")
  let parameterGap := unsupported "explain.parameters" "The child needs additional external-parameter binding rules"
  match h : child with
  | .mutationTree t => return h ▸ ⟨none,ok,.mutationTree (← MutationTreeContract.check i.profile i.catalog i.params t fuel).valid⟩
  | .insert x => return h ▸ ⟨none,ok,.insert (← MutationContract.check i.profile i.catalog i.params (.insert x) fuel).valid⟩
  | .update x => return h ▸ ⟨none,ok,.update (← MutationContract.check i.profile i.catalog i.params (.update x) fuel).valid⟩
  | .delete x => return h ▸ ⟨none,ok,.delete (← MutationContract.check i.profile i.catalog i.params (.delete x) fuel).valid⟩
  | .merge x => return h ▸ ⟨none,ok,.merge (← MutationContract.check i.profile i.catalog i.params (.merge x) fuel).valid⟩
  | .withStatement w => return h ▸ ⟨none,ok,.withStatement (← WithContract.check i.profile i.catalog i.params w fuel).valid⟩
  | .declare d => return h ▸ ⟨none,ok,.declare (← CursorContract.checkDefinition i.profile i.catalog i.params d fuel).property⟩
  | .queryInto c =>
    let ⟨localArgs⟩ ← requireProof (i.params = []) parameterGap
    let cert ← QueryMaterialization.check i.profile i.materialization i.physical c (QueryMaterialization.explainMode options) fuel
    return h ▸ ⟨_,ok,.queryInto localArgs cert⟩
  | .selectInto t q =>
    let ⟨localArgs⟩ ← requireProof (i.params = []) parameterGap
    let cert ← QueryMaterialization.check i.profile i.materialization i.physical
      (QueryMaterialization.selectCommand t q) (QueryMaterialization.explainMode options) fuel
    return h ▸ ⟨_,ok,.selectInto localArgs cert⟩
  | .executeInto c =>
    let ⟨localArgs⟩ ← requireProof (i.params = []) parameterGap
    let cert ← PreparedMaterialization.check i.profile i.materialization i.physical i.prepared c (explainFlag options .analyze) fuel true
    return h ▸ ⟨_,ok,.executeInto localArgs cert⟩
  | .execute n args =>
    let ⟨localArgs⟩ ← requireProof (i.params = []) parameterGap
    return h ▸ ⟨none,ok,.execute localArgs (← PreparedContract.check i.profile i.catalog i.prepared (.execute n args) fuel)⟩
  | .materialization (.refresh _ ns n _) =>
    let ⟨name⟩ ← requireProof ((CursorContract.nameValid n && ns.all CursorContract.nameValid) = true)
      (unsupported "explain.name" "Refresh target requires identifier normalization")
    return h ▸ ⟨none,ok,.refresh name⟩
  | .materialization (.create mv guarded ns n aliases q data) =>
    if analyze : explainFlag options .analyze = true then
      let ⟨localArgs⟩ ← requireProof (i.params = []) parameterGap
      let cert ← MaterializationContract.check i.profile i.materialization (.create mv guarded ns n aliases q data) fuel
      return h ▸ ⟨_,ok,.runCreate analyze localArgs cert⟩
    else
      let gap := unsupported "explain.creation_namespace" "Supply the effective creation namespace and relation inventory"
      match hs : i.materialization with
      | none => throw gap
      | some s => do
        let ⟨legal⟩ ← requireProof (MaterializationContract.legal s = true) gap
        match addr : MaterializationContract.target s ns n with
        | none => do
          unless QueryMaterialization.standaloneSource q do throw gap
          let _ ← checkQuery i.profile (MaterializationContract.catalog s) i.params q fuel
          throw (invalid "postgresql.3F000" "No destination schema is selected")
        | some id => do
          let ⟨schema⟩ ← requireProof (id.schema ∈ s.usableSchemas) gap
          let ⟨closed⟩ ← requireProof (n ∈ s.closedNames) gap
          let typed ← checkQuery i.profile (MaterializationContract.catalog s) i.params q fuel
          let ⟨bound⟩ ← requireProof (mv = false ∨ (i.params = [] ∧ (MaterializationContract.definitionFor s mv q).isSome = true))
            (unsupported "explain.materialized_definition" "The stored view requires resolved permanent query sources")
          let ⟨free⟩ ← requireProof (MaterializationContract.occupied s id = false ∨ guarded = true)
            (invalid "postgresql.42P07" "The output relation already exists")
          return h ▸ ⟨none,ok,.planCreate (by simpa using analyze) hs legal addr schema closed free typed.valid bound⟩

end SQLean.ExplainContract
