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

end SQLean.Tests
