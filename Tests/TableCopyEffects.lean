import SQLean.DDLContract.TableCopyEffects

namespace SQLean.Tests.TableCopyEffects
open Advanced TableNamespace DDLContract.TableCopyEffects

private def s : State :=
  ⟨"public",["public","pg_catalog","d"],["pg_catalog","public","d"],["public"],
    [("d","src"),("d","seq"),("d","pk"),("public","dest_i_seq"),("public","dest_i_seq1")],
    [("d","src")]⟩

private def t : CatalogTable := {
  name := "src", schema := some "d"
  columns := [
    {name := "i", type := ⟨.smallInt,[]⟩, nullable := some false},
    {name := "q", type := ⟨.int,[]⟩, defaultValue := some (.literal (.int 3))},
    {name := "ok", type := ⟨.bool,[]⟩}]
  primaryKey := ["i"]
  namedKeys := [("pk",["i"])]}

private def seq : Identity :=
  ⟨"i","d","seq","smallint",31,-2,-100,31,3,true⟩

private def test : Generated := ⟨"ok","q",">",0⟩
private def src : Effects := ⟨("d","src"),[seq],[test]⟩
private def r : DDLContract.TableSources.Registry := ⟨[],[(src.id,true)],[]⟩
private def opts : List (Bool × Name) := [(true,"all"),(false,"indexes"),(false,"defaults")]

#guard legal s [t] r [src]
#guard !legal s [t] r [src,src]
#guard !legal s [t,{name := "seq", schema := some "d", columns := []}] r [src]
#guard !legal s [t] {r with plainCopies := [src.id]} [src]
#guard !legalEffects s t {src with identities := [{seq with cache := 0}]}
#guard !legalEffects s t {src with identities := [{seq with start := 32}]}
#guard !legalEffects s t {src with identities := [{seq with min := -32769}]}
#guard !legalEffects s t {src with identities := [{seq with sequence := "missing"}]}
#guard !legalEffects s t {src with generated := [{test with input := "i"}]}
#guard !legalEffects s t {src with generated := [{test with input := "ok"}]}
#guard !legalEffects s t {src with generated := [{test with operator := "+"}]}
#guard !legalEffects s t {src with generated := [{test with constant := 2147483648}]}

#guard (properties t src opts).keys.isEmpty
#guard (properties t src opts).identities == [seq]
#guard (properties t src opts).generated == [test]
#guard (properties t src opts).columns.map Column.nullable == [some false,some true,some true]
#guard (properties t src opts).columns.all (fun c => c.defaultValue.isNone)
#guard (properties t src [(true,"indexes")]).keys == [.primaryKey ["i"]]
#guard (properties t src [(true,"identity")]).generated.isEmpty
#guard (properties t src [(true,"generated")]).identities.isEmpty
#guard (properties t src (opts ++ [(true,"defaults")])).columns.map Column.defaultValue ==
  [none,some (.literal (.int 3)),none]

#guard rename? s ("public","dest") seq ==
  some {seq with sequence := "dest_i_seq2", width := "bigint"}
#guard (rename? s ("public",String.ofList (List.replicate 62 'a')) seq).isNone
#guard restore ("public","dest") (properties t src []) t == t

private def copied : CreateTableElement := .like ⟨none,"src"⟩ opts
private def more : CreateTableElement := .column {name := "extra", type := ⟨.int,[]⟩} []
#guard ((collect s [t] r [src] [more,copied]).toOption.map
  fun f => f.columns.map Column.name) == some ["extra","i","q","ok"]
#guard (match collect s [t] {r with tables := [(src.id,false)]} [src] [copied] with
  | .error .denied => true | _ => false)
#guard (match collect s [t] r [] [copied] with
  | .error .outside => true | _ => false)

private def allEffects := properties t src [(true, "all")]
private def two := DDLContract.TableCopyEffects.append allEffects allEffects
#guard (conflict? two [seq, seq]).map Subtype.val == some "42P07"
#guard (conflict? two [seq]).map Subtype.val == some "42701"
#guard (conflict? {two with columns := t.columns} [seq]).map Subtype.val == some "42P16"
#guard (conflict? allEffects [seq]).isNone

end SQLean.Tests.TableCopyEffects
