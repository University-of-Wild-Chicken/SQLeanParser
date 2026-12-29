import SQLean.SequenceContract.Lookup

namespace SQLean.Tests.SequenceLookup
open Advanced SequenceContract SequenceContract.Lookup

private def ns : TableNamespace.State := ⟨"public",["public","pg_catalog"],
  ["pg_catalog","public"],["public"],[("public","t")],[("pg_catalog","text")]⟩
private def target : NominalContract.Identity := ⟨"public","t"⟩
private def ref : SequenceName := ⟨none,"t"⟩
private def old : Row := ⟨target,"owner",{last := 10, called := true},none,false,.permanent⟩
private def result (s : Site) (create guard : Bool) (opts : List SequenceOption) :=
  (Lookup.decide? ns s ⟨create,guard,ref,opts,.permanent⟩).map Subtype.val

#guard result (.create target true true false) true true [.cache 0] == some .skip
#guard result (.create target false true false) true true [.cache 0] == some (.refuse "42501")
#guard result (.create target false true false) true false [.cache 0] == some (.refuse "22023")
#guard result (.create target true false false) true false [] == none
#guard result (.create target true false true) true false [.increment (-2)] ==
  some (.insert target {increment := -2, min := lower .bigint, max := -1, start := -1, last := -1} .permanent)
#guard result .missing false true [.start 2,.start 3] == some .skip
#guard result .missing false false [.start 2,.start 3] == some (.refuse "42P01")
#guard result (.table target) false true [.asNamed ["absent"]] == some (.refuse "42809")
#guard result (.counter old) false true [.asNamed ["absent"]] == some (.refuse "42704")
#guard result (.counter old) false true [.asNamed ["text"]] == some (.refuse "22023")
#guard result (.counter old) false true [.asNamed ["int8"]] == none
#guard result (.counter old) false false [.start 2] ==
  some (.update old {old.params with start := 2})
#guard result (.counter old) false false [.start 2,.restart none] ==
  some (.update old {old.params with start := 2, last := 2, called := false})
#guard result (.counter old) false false [.maximum (some 8)] == some (.refuse "22023")
#guard result (.counter old) false false [.owned none] == none

example (d : Decision path place cmd action) (h : Matches s ts actor grants cmd place) :
    Realized s ts actor grants cmd action := d.transfer h

end SQLean.Tests.SequenceLookup
