import SQLean.DDLContract.CreationRequirementJson

namespace SQLean.Tests.TableForeignKeys
open Advanced DDLContract DDLContract.CreationPrerequisites DDLContract.TableStorage

private def ref : TableDefinitionRef := ⟨some "public","master"⟩
private def req : ForeignKeyRequest := ⟨["x"],ref,["id"]⟩
private def x : Column := {name := "x", type := ⟨.int,[]⟩}
private def inlineKey : TableRule := ⟨none,.references [] ref ["id"] [],[]⟩
private def child : CreateTable :=
  {name := "child", columns := [x], options.declarations := [.column x [inlineKey]]}
private def composite : CreateTable :=
  {name := "child", columns := [], options.declarations :=
    [.rule ⟨none,.references ["y","x"] ref ["b","a"] [],[]⟩]}
private def incomplete : Catalog := [{name := "master",columns := [x]}]

example : ¬ Nonempty (TableStorage.Certificate p [] ps s st child) :=
  MissingReference.excludes ⟨req, by exact List.mem_cons_self, rfl, by decide, by simp⟩

example : ¬ Nonempty (TableStorage.Certificate p incomplete ps s st child) :=
  MissingReference.excludes ⟨req, by exact List.mem_cons_self, rfl, by decide, by decide⟩

example {completed : Catalog} (h : ∀ t ∈ completed, t.name ≠ "master") :
    ¬ Nonempty (TableStorage.Certificate p completed ps s st child) := by
  let w : MissingReference [] child := ⟨req, by exact List.mem_cons_self, rfl, by decide, by simp⟩
  apply w.excludesCompletion
  exact fun t member same => (h t member same).elim

private def empty := "{\"tables\":[]}"
private def absent := "{\"tables\":[{\"name\":\"master\",\"columns\":[{\"name\":\"x\",\"type\":\"int\"}]}]}"
private def present := "{\"tables\":[{\"name\":\"master\",\"columns\":[{\"name\":\"id\",\"type\":\"int\"}]}]}"

#guard foreignKeys child == [req]
#guard foreignKeys composite == [⟨["y","x"],ref,["b","a"]⟩]
#guard (missingReference? empty child).map (·.diagnostic.code) == some "ddl.reference_table"
#guard (missingReference? absent child).map (·.diagnostic.code) == some "ddl.reference_columns"
#guard (missingReference? present child).isNone
#guard (missingReference? empty {child with name := "master"}).isNone
#guard (missingReference? empty {child with ifNotExists := true}).isNone
#guard (missingReference? "{}" child).isNone
#guard (missingReference? "{\"tables\":[],\"tableStorage\":{}}" child).isNone

end SQLean.Tests.TableForeignKeys
