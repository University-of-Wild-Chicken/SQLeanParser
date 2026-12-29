import SQLean.DDLContract.CreationRequirementJson

namespace SQLean.Tests.TableRequirements
open Advanced DDLContract DDLContract.CreationPrerequisites

private def root : TableDefinitionRef := ⟨none,"r"⟩
private def table (options : CreateTableOptions) : CreateTable :=
  {name := "r", columns := [], options}

private def checked : CreateTable := table {declarations := [.rule ⟨none,.check .setToDefault,[]⟩]}
private def typed : CreateTable := table {
  origin := .typed root
  declarations := [.overrideColumn "f" false [],.overrideColumn "f" true []]}
private def child : CreateTable := table {origin := .partition root .fallback,persistence := .temporary}
private def badRange : CreateTable := table
  {origin := .partition root (.range [.minimum] [.value .setToDefault])}

example : ¬ Nonempty (TableStorage.Certificate p tables ps s st checked) :=
  TableStorage.excludesCertificate (issue := .defaultCheck) rfl

example : ¬ Admissible typed := excludes (issue := .repeatedOverride) rfl
example : ¬ Admissible child := excludes (issue := .temporaryParent) rfl
example : ¬ Admissible badRange := excludes (issue := .defaultBound) rfl
example : ¬ Admissible (table {inherits := [root,root]}) := excludes (issue := .repeatedParent) rfl

example (r : Report source c) (bad : r.result = some issue) :
    ¬ Nonempty (TableStorage.Certificate p tables ps s st c) := r.excludes bad

-- PostgreSQL can skip an occupied guarded target before column expansion.
example : Admissible {typed with ifNotExists := true} := .skip rfl

-- The same name in a different schema can supply an inherited table or a
-- partition parent. A typed table can be created in the temporary schema
-- selected by the search path even if TEMP is absent.
example : defect (table {inherits := [root]}) = none := rfl
example : defect (table {origin := .partition root .fallback}) = none := rfl
example : defect (table {origin := .typed root,onCommit := some .drop}) = none := rfl

end SQLean.Tests.TableRequirements
