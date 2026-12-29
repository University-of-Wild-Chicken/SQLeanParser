import SQLean.SchemaPrerequisites
import SQLean.SchemaOuterChildren

namespace SQLean.Tests.SchemaPrerequisites
open Advanced SchemaElementContract

private def header : CreateSchema := ⟨false,.named "bundle" none⟩
private def seq1 : SequenceDDL := ⟨true,false,⟨none,"s"⟩,[],.permanent⟩
private def singleIndex : CreateIndex :=
  ⟨false,false,false,none,none,"t",false,none,[⟨"id",none,none,none,none⟩],[],none⟩

#guard (defect? [.sequence seq1,.sequence seq1]) == some .sequenceName
#guard (defect? [.sequence seq1,.sequence {seq1 with conditional := true}]).isNone
#guard (defect? [.index singleIndex]) == some .relation
#guard (defect? [.index {singleIndex with concurrently := true}]).isNone
#guard (defect? [.index {singleIndex with schema := some "other"}]).isNone

#guard (SQLean.SchemaPrerequisites.inspect? "{\"tables\":[]}" header []).isSome
#guard (SQLean.SchemaPrerequisites.inspect? "{\"tables\":[],\"schemaState\":{}}" header []).isNone

example (r : SQLean.SchemaPrerequisites.Report source h es) (bad : r.issue = some issue) :
    ¬ Nonempty (Certificate p env outer h es layout) :=
  r.excludes bad

example (r : SQLean.SchemaPrerequisites.Report source h es) (bad : r.issue = some issue)
    (c : SchemaOuterChildren.Certificate p source env h es) : False := by
  have clash := r.inspected.trans bad
  rw [c.admitted] at clash
  contradiction

example (s : SchemaOuterChildren.Tables) (ns : Name) :
    (s.install ns).searchPath = ns :: s.names.searchPath := rfl

end SQLean.Tests.SchemaPrerequisites
