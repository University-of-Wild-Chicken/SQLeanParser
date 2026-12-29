import SQLean.DDLContract.CreationLookup

namespace SQLean.Tests.CreationShape
open Advanced DDLContract DDLContract.CreationLookup DDLContract.TableStorage

private def ns : TableNamespace.State :=
  ⟨"public",["pg_catalog","public","later"],["pg_catalog","public","later"],["public"],
    [("later","source")],[("later","source")]⟩
private def occupied : TableNamespace.State :=
  {ns with relations := [("public","source"),("later","source")]}
private def parent : CatalogTable :=
  {name := "source",schema := some "later",columns := [{name := "x",type := ⟨.int,[]⟩}]}
private def likeSource : CreateTableElement := .like ⟨none,"source"⟩ []
private def copying : CreateTable :=
  {name := "source",columns := [],options := {declarations := [likeSource,likeSource]}}
private def ordinary := site ns copying true true none false

#guard placement? ns [parent] copying none |>.isSome
#guard (placement? ns [parent] {copying with options.persistence := .temporary} none).isNone
#guard (placement? {ns with creationSchema := "pg_catalog"} [parent] copying none).isNone
#guard copiedNames? [parent] ns copying == some ["x","x"]
#guard copiedNames? [{parent with columns := []}] ns copying == some []
#guard (copiedNames? [] ns copying).isNone
#guard (copiedNames? [parent] occupied copying).isNone
#guard (copiedNames? [parent] ns {copying with options.inherits := [⟨none,"source"⟩]}).isNone
#guard obstruction [parent] ns copying ordinary "public" matches some .repeatedColumn
#guard obstruction [parent] occupied copying ordinary "public" matches some .occupied
#guard (obstruction [parent] occupied {copying with ifNotExists := true} ordinary "public").isNone
#guard (obstruction [{parent with columns := []}] ns copying ordinary "public").isNone
#guard obstruction [parent] ns {copying with options.onCommit := some .preserveRows} ordinary "public"
  matches some .permanentCommit
#guard obstruction [parent] ns {copying with ifNotExists := true, options.storage := [("unknown",none)]}
  ordinary "public" matches some (.declaration .heapOption)

example {st : TableStorage.State} (stock : st.builtinNamespace = true)
    (distinct : st.tempSchema ≠ some ns.creationSchema) :
    ¬ Nonempty (TableStorage.Certificate p [parent] [] ns st copying) :=
  obstruction_excludes (x := ordinary) (target := "public") (issue := .repeatedColumn)
    (by rfl) (by rfl) (ordinary_site st ns copying stock rfl (by decide) distinct)

end SQLean.Tests.CreationShape
