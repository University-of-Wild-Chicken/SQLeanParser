import SQLean.PLpgSQL.CompositeInto

namespace SQLean.Tests.PLpgSQLCompositeInto
open PLpgSQL.CompositeInto
open Lean (Json toJson)

private def leftCol : Field := ⟨2,.integer 16⟩
private def flag : Field := ⟨4,.boolean⟩
private def code : Field := ⟨7,.bounded true 2⟩
private def pair := [leftCol,flag]
private def demo (values : Values) (found := true) (strict := false) : PLpgSQL.CompositeInto.Query :=
  ⟨values,strict,found⟩
private def failure : Outcome → Option Failure
  | .ok _ => none
  | .error bad => some bad

#guard (transfer [leftCol,flag,code] [some "-32768",some "yes",some "界"]).toOption ==
  some [toJson (-32768 : Int),toJson true,.str "界 "]
#guard (transfer [code] [some "x  ",some "0"]).toOption == some [.str "x "]
#guard failure (transfer [code] [some "x x"]) == some ⟨"22001",some 7⟩
#guard failure (assign true pair (demo [some "32768"])) == some ⟨"22003",some 2⟩
#guard failure (assign true pair (demo [some "1",some "2",some "3"])) == some ⟨"22P02",some 4⟩
#guard failure (assign true pair (demo [some "1"])) == some ⟨"42804",none⟩
#guard failure (assign false pair (demo [some "x"] false true)) == some ⟨"P0002",none⟩
#guard (assign true pair (demo [some "x"] false)).toOption == some [.null,.null]
#guard (assign false pair (demo [some "12"])).toOption == some [toJson 12,.null]
#guard (assign false pair (demo [none,some "0",some "x"])).toOption == some [.null,toJson false]

private def batch := [demo [none,some "true"], demo [some "1"],demo [some "invalid"]]
#guard (run true pair batch).completed == [(true,[.null,toJson true])]
#guard (run true pair batch).failure == some ⟨"42804",none⟩
#guard (run false pair batch).failure == some ⟨"22P02",some 2⟩

example (h : Transfer fields vs (.ok row)) : row.length = fields.length :=
  live_width fields vs row ((transfer_iff ..).mp h)

example (h : Transfer fields vs (.error bad)) :
    assign true fields ⟨vs,false,true⟩ = .error bad :=
  conversion_first true false h

end SQLean.Tests.PLpgSQLCompositeInto
