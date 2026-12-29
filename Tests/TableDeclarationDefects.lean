import SQLean.DDLContract.CreationRequirementJson

namespace SQLean.Tests.TableDeclarationDefects
open Advanced DDLContract DDLContract.CreationPrerequisites

private def field : Column := { name := "k", type := ⟨.int,[]⟩ }
private def relation (o : CreateTableOptions) : CreateTable := { name := "t", columns := [field], options := o }
private def fill (s : String) := relation { writtenStorage := [⟨["fillfactor"], some (.number s)⟩] }
private def computed := relation { declarations := [.column field
  [⟨none,.generated (.literal (.int 9)) true,[]⟩,⟨none,.identity true [],[]⟩]] }
private def uniqueAt (name : Name) : CreateTable :=
  { name := "t", columns := [{field with unique := true},{field with name := "v"}],
    options := { partitionBy := some ("range",[⟨.column name,none,none⟩]) } }

example : ¬ Nonempty (TableStorage.Certificate p ts ps s st computed) :=
  TableStorage.excludesCertificate (issue := .columnRules) (by decide)
#guard defect (fill "8") matches some .heapValue
example : ¬ Admissible computed := excludes (issue := .columnRules) (by decide)
#guard defect (uniqueAt "v") matches some .partitionRules

-- A guard can skip the invalid definition. A fresh target cannot do so.
example : Admissible {computed with ifNotExists := true} := .skip rfl
example : ¬ Fresh computed := fun h => excludes (issue := .columnRules) (c := computed)
    (by decide) (.create h)
#guard (defect (uniqueAt "k")).isNone
#guard (defect (fill "10")).isNone
#guard (defect (fill "100")).isNone
#guard (defect (fill "1e2")).isNone
example : defect (relation {accessMethod := some "other",storage := [("fillfactor", some "0")]}) = none :=
  by decide

end SQLean.Tests.TableDeclarationDefects
