import SQLean.DDLContract.CreationRequirementJson

namespace SQLean.Tests.TableParents
open Advanced DDLContract DDLContract.CreationPrerequisites DDLContract.TableStorage

private def root : TableDefinitionRef := ⟨some "schema","root"⟩
private def base : TableDefinitionRef := ⟨none,"base"⟩
private def partition : CreateTable :=
  {name := "child",columns := [],options.origin := .partition root (.list [.null])}
private def inherits : CreateTable :=
  {name := "child",columns := [],options.inherits := [base,root]}
private def rows : Catalog := [{name := "base",columns := []}]

example : ¬ Nonempty (TableStorage.Certificate p [] ps s st partition) :=
  Missing.excludes ⟨.partition root,by simp [parents,partition],by simp⟩
example : ¬ Nonempty (TableStorage.Certificate p rows ps s st inherits) :=
  Missing.excludes ⟨.inherited root,by simp [parents,inherits],by simp [rows,root,Parent.ref]⟩
example {completed : Catalog} (known : ∀ t ∈ completed, t.name = "base") :
    ¬ Nonempty (TableStorage.Certificate p completed ps s st inherits) := by
  have missing : Missing rows inherits :=
    ⟨.inherited root,by simp [parents,inherits],by simp [rows,root,Parent.ref]⟩
  apply missing.excludesCompletion
  intro t member _
  simp [rows,known t member]

example (c : CreateTable) : parentsRegistered st {c with ifNotExists := true} = true := by
  simp [parentsRegistered,parents]

#guard (missingParent? "{\"tables\":[]}" partition).isSome
#guard (missingParent? "{\"tables\":[]}" {inherits with ifNotExists := true}).isNone
#guard (missingParent? "{\"tables\":[]}" {partition with options.origin := .typed root}).isNone
#guard (missingParent? "{\"tables\":[],\"other\":true}" partition).isNone
#guard (missingParent? "{}" partition).isNone

end SQLean.Tests.TableParents
