import SQLean.DestinationPrerequisites

namespace SQLean.Tests.DestinationPrerequisites
open Advanced SQLean.DestinationPrerequisites

private def q : Advanced.Query := { body := .select {items := []} }
private def d : IntoDestination :=
  ⟨{name := "t"},.permanent,false,[],none,[],false,some .drop,none⟩
private def cmd : QueryInto := ⟨d,false,q,true,none⟩

#guard ((inspect? "{\"tables\":[]}" (.queryInto cmd)).bind Report.problem?).map Prod.fst == some "on-commit"
#guard ((inspect? "{\"tables\":[]}" (.explainCommand [] (.queryInto cmd))).bind Report.problem?).isNone
#guard ((inspect? "{\"tables\":[],\"rawModeVariables\":[]}" (.materialization
  (.create false false none "t" ["x"] q true))).bind Report.problem?).map Prod.fst == some "aliases"
#guard (inspect? "{\"tables\":[],\"materializationState\":{}}" (.queryInto cmd)).isNone
#guard (excess? (.create true true none "t" ["a"] q true)).isNone
#guard (QueryMaterialization.obstruction {d with guarded := true}).isNone
#guard (QueryMaterialization.obstruction {d with persistence := .temporary}).isNone
#guard (QueryMaterialization.obstruction {d with onCommit := none, storage := [⟨none,"vacuum_truncate",none⟩]}).isNone
#guard QueryMaterialization.obstruction {d with onCommit := none, storage := [⟨none,"bogus",none⟩]} == some .heapFlag

example : ¬ Nonempty (MaterializationContract.Certificate p st
    (.create false false none "t" ["x"] q true)) := excess_excludes (.empty rfl)

example : ¬ Nonempty (QueryMaterialization.Certificate p st site cmd .create) :=
  QueryMaterialization.obstructed_destination (issue := .onCommit) rfl (by decide)

example (report : Report src stmt) (problem : report.problem? = some reason) :
    Excluded report.plan.mode report.plan.request := (report.excludes problem).2

end SQLean.Tests.DestinationPrerequisites
