import SQLean.ExplainContract.Spec
import SQLean.MutationContract.Spec
import SQLean.WithContract.Spec
import SQLean.CursorContract.Spec
import SQLean.MaterializationContract.Spec
import SQLean.PreparedContract.Spec
import SQLean.MutationTreeContract.Spec
import SQLean.QueryMaterialization.Spec

namespace SQLean.ExplainContract
open Advanced SelectContract

structure Inputs where
  profile : Profile
  catalog : Catalog
  params : SelectContract.ParameterEnv
  prepared : PreparedContract.Registry
  materialization : Option MaterializationContract.State
  physical : Option PreparedMaterialization.Site := none

/-- A successor is exposed only when ANALYZE runs a creating utility.
Ordinary writes affect rows outside the structural table catalog. -/
inductive ChildValid (i : Inputs) (opts : List ExplainOption) :
    ExplainChild → Option MaterializationContract.State → Type where
  | mutationTree (proof : MutationTreeContract.Valid i.profile i.catalog i.params tree out) :
      ChildValid i opts (.mutationTree tree) none
  | insert (proof : MutationContract.Valid i.profile i.catalog i.params (.insert x) out) :
      ChildValid i opts (.insert x) none
  | update (proof : MutationContract.Valid i.profile i.catalog i.params (.update x) out) :
      ChildValid i opts (.update x) none
  | delete (proof : MutationContract.Valid i.profile i.catalog i.params (.delete x) out) :
      ChildValid i opts (.delete x) none
  | merge (proof : MutationContract.Valid i.profile i.catalog i.params (.merge x) out) :
      ChildValid i opts (.merge x) none
  | withStatement (proof : WithContract.Valid i.profile i.catalog i.params w out uses) :
      ChildValid i opts (.withStatement w) none
  | declare (proof : CursorContract.DefinitionValid i.profile i.catalog i.params d out) :
      ChildValid i opts (.declare d) none
  | execute (localArgs : i.params = [])
      (proof : PreparedContract.Certificate i.profile i.catalog i.prepared (.execute n args)) :
      ChildValid i opts (.execute n args) none
  | executeInto (localArgs : i.params = [])
      (proof : PreparedMaterialization.Certificate i.profile i.materialization i.physical i.prepared c (explainFlag opts .analyze) true) :
      ChildValid i opts (.executeInto c) proof.after
  | queryInto (localArgs : i.params = [])
      (proof : QueryMaterialization.Certificate i.profile i.materialization i.physical c (QueryMaterialization.explainMode opts)) :
      ChildValid i opts (.queryInto c) proof.after
  | selectInto (localArgs : i.params = [])
      (proof : QueryMaterialization.Certificate i.profile i.materialization i.physical
        (QueryMaterialization.selectCommand t q) (QueryMaterialization.explainMode opts)) :
      ChildValid i opts (.selectInto t q) proof.after
  | refresh (name : CursorContract.nameValid n && ns.all CursorContract.nameValid) :
      ChildValid i opts (.materialization (.refresh concurrently ns n data)) none
  | planCreate (planOnly : explainFlag opts .analyze = false)
      (registered : i.materialization = some s) (inventory : MaterializationContract.legal s = true)
      (resolved : MaterializationContract.target s ns n = some dest)
      (schema : dest.schema ∈ s.usableSchemas) (covered : n ∈ s.closedNames)
      (openName : MaterializationContract.occupied s dest = false ∨ guarded = true)
      (typed : SelectValid i.profile (MaterializationContract.catalog s) i.params q out)
      (storedQuery : mv = false ∨ (i.params = [] ∧ (MaterializationContract.definitionFor s mv q).isSome)) :
      ChildValid i opts (.materialization (.create mv guarded ns n aliases q data)) none
  | runCreate (executed : explainFlag opts .analyze = true) (localArgs : i.params = [])
      (proof : MaterializationContract.Certificate i.profile i.materialization (.create mv g ns n as_ q d)) :
      ChildValid i opts (.materialization (.create mv g ns n as_ q d)) (some proof.after)

structure CommandCertificate (i : Inputs) (options : List ExplainOption) (child : ExplainChild) where
  after : Option MaterializationContract.State
  optionsValid : OptionsValid options
  childValid : ChildValid i options child after

private def ChildValid.placement? : {child : ExplainChild} → {after : Option MaterializationContract.State} →
    ChildValid i opts child after → Option PreparedMaterialization.Placement
  | _, _, .executeInto _ proof => proof.physical
  | _, _, .queryInto _ proof => proof.physical
  | _, _, .selectInto _ proof => proof.physical
  | _, _, _ => none

def CommandCertificate.placement? (c : CommandCertificate i opts child) : Option PreparedMaterialization.Placement :=
  c.childValid.placement?

def CommandCertificate.output (_c : CommandCertificate i opts child) : List PlanColumn :=
  [⟨"QUERY PLAN",resultType opts,false⟩]

end SQLean.ExplainContract
