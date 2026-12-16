import SQLean.SelectContract.Spec

namespace SQLean.Tests

open Advanced SelectContract

private def ordinalSource : XmlTableSpec := ⟨[],none,none,[.ordinality "n"]⟩
private def rowPath : Advanced.Expr := .literal (.text "/r")

example : SourceValid profile catalog [] env (some (.xmlTable ordinalSource [rowPath,.null] none [] false))
    (Scope.ofFunction "xmltable" false [⟨"n",⟨.int32,false⟩,none⟩]) [] := by
  apply SourceValid.xmlTable
  refine ⟨⟨[some ⟨.text,false⟩,none], [some ⟨.text,false⟩,none], [.none,.none], ?_, ?_, rfl⟩⟩
  · exact .cons .text (.cons .null .nil)
  · exact .cons (.atom .text .text) (.cons (.atom .null .null) .nil)

example : XmlTableRefuted [] Scope.empty ordinalSource [rowPath,.literal (.int 1)] none [] "42804" :=
  ⟨⟨[some ⟨.text,false⟩,some ⟨.int32,false⟩],[],.wrongType,
    .cons .text (.cons (.int (by decide)) .nil),rfl,rfl⟩⟩

example : XmlTail a (.join .cross b (.join .cross c (.xmlTable spec args alias names lateral) .none) .none)
    (.join .cross (.join .cross a b .none) c .none) (.xmlTable spec args alias names lateral) :=
  .nested (.nested .last)

example (valid : SourceValid profile cat ps env (some (.join .cross a b .none)) earlier us)
    (typed : XmlTableValid profile ps earlier spec args alias names result vs)
    (distinct : JoinAliasesDistinct earlier result) :
    SourceValid profile cat ps env
      (some (.join .cross a (.join .cross b (.xmlTable spec args alias names lateral) .none) .none))
      (earlier ++ result) (us ++ vs) :=
  .xmlTableNested (.nested .last) valid typed distinct

end SQLean.Tests
