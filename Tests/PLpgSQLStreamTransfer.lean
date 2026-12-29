import SQLean.PLpgSQL.RowCalls

namespace SQLean.Tests.PLpgSQLStreamTransfer
open SQLean SelectContract SequenceContract PLpgSQL PLpgSQL.StreamTransfer
open Lean (Json toJson)

private def initial : Parameters := {max := 2}
private def last : Parameters := {initial with last := 2, called := true}
private def result : StreamTransfer.Outcome → Json
  | .ok rows => toJson rows
  | .error state => toJson state
private def parsed (s : String) := (Json.parse s).toOption.getD .null
private def first := fields [.int32,.int64]
private def swapped := fields [.int64,.int32]
private def output := fields [.text,.int32,.bool]
private def one : Candidate := ⟨.text,.text⟩
private def two : Candidate := ⟨.varchar [],.int64⟩
private def three : Candidate := ⟨.char [],.int32⟩
private def unrelated : Candidate := ⟨.int32,.text⟩
private def projected (cs : List Candidate) (keys : List Int := []) (calls : Observations := []) :=
  (project cs output keys calls).map result

#guard acceptsNext first
#guard !acceptsNext swapped
#guard result (run false [] initial).1 == parsed "[]"
#guard result (run false [1,2,3] initial).1 == .str "42804"
#guard (run false [1,2,3] initial).2.values == [1]
#guard result (run true [1,2,3] initial).1 == .str "2200H"
#guard (run true [1,2,3] initial).2.values == [1,2]
#guard result (run false [1,2,3] last).1 == .str "2200H"
#guard (run false [1,2,3] last).2.values.isEmpty
#guard result (run true [-7,-6] initial).1 == parsed "[[-7,1],[-6,2]]"
#guard result (beforeNext true [] "42P01") == .str "22004"
#guard result (beforeNext false [] "42P01") == parsed "[]"
#guard result (beforeNext false [0,1] "42P01") == .str "42P01"
#guard lookup? "seq" (parsed "{\"sequence\":\"seq\",\"lookup\":\"table\"}") == some "42809"
#guard lookup? "seq" (parsed "{\"sequence\":\"other\",\"lookup\":\"table\"}") == none
#guard lookup? "seq" (parsed "{\"sequence\":\"seq\",\"lookup\":\"unknown\"}") == none

#guard projected [] == some (.str "42883")
#guard projected [unrelated] == some (.str "42883")
#guard projected [unrelated,two] == some (.str "42804")
#guard projected [unrelated,two,three] == some (.str "42725")
#guard projected [unrelated,two,one,three] == some (parsed "[]")
#guard projected [two] [-8] [("-8",toJson 1)] == none
#guard projected [one] [-8] [("8",toJson "x")] == none
#guard projected [one] [-8] [("-8",toJson false)] == none
#guard projected [one] [-8] [("-8",.null)] == some (parsed "[[null,-8,false]]")
#guard projected [one] [2] [("2",toJson "𐌀")] == some (parsed "[[\"𐌀\",2,true]]")
#guard (project [two] (fields [.int64,.int32,.bool]) [0] [("0",toJson 9)]).map result ==
  some (parsed "[[9,0,false]]")
#guard (project [two] (fields [.int64,.int32,.bool]) [0] [("0",toJson (2^63))]).isNone
#guard (project [two] (fields [.int64,.int32,.bool]) [0] []).isNone

example (h : Loop fits indices p (.error "42804") t) :
    ∃ v, RowSequence.next? p = some v ∧ t = ⟨RowSequence.save p v,[v],false⟩ :=
  (first_effect h).2.2

example (h : prepare cs cols = .error state) (ok : project cs cols keys calls = some result') :
    calls = [] := ((no_calls h).mp ok).1

end SQLean.Tests.PLpgSQLStreamTransfer
