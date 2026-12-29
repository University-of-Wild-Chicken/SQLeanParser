import SQLean.PLpgSQL.RowCalls

namespace Tests.PLRowCoercion
open SQLean SQLean.PLpgSQL SQLean.SelectContract Lean
open RowCoercion

private def observe : Option Result → Option (String × List Json)
  | some (.ok values) => some ("00000", values)
  | some (.error code) => some (code,[])
  | none => none

-- Assignment reads left to right. A bare input in an explicit cast
-- is resolved first even if the earlier integer cannot fit smallint.
#guard observe (row? false false ⟨32768,"bad"⟩ [.smallInt, .int32]) == some ("22003",[])
#guard observe (row? true true ⟨32768,"bad"⟩ [.smallInt, .int32]) == some ("22P02",[])
#guard observe (row? true false ⟨32768,"bad"⟩ [.smallInt, .int32]) == some ("22003",[])
#guard observe (row? true false ⟨32768,"bad"⟩ [.smallInt, .int32, .text]) == some ("42846",[])

#guard observe (row? false false ⟨1,"abc"⟩ [.bool, .varchar [2]]) == some ("22001",[])
#guard observe (row? false false ⟨1,"a"⟩ [.bool, .char [2], .int64]) == some ("00000",[.bool true,.str "a ",.null])
#guard observe (row? false false ⟨1,"abc"⟩ [.text]) == some ("00000",[.str "1"])
#guard observe (row? true true ⟨2,"æ𐌀好"⟩ [.bool, .char [2]]) == some ("00000",[.bool true,.str "æ𐌀"])
#guard observe (row? true true ⟨1,"0x1"⟩ [.bool,.int32]) == none

open RowSequence
private def up : SequenceContract.Parameters :=
  {min := -3, max := 3, increment := 2, last := -2}
private def down : SequenceContract.Parameters :=
  {up with increment := -2, last := 2, called := true, cycle := true}

example : (RowSequence.take 4 up).exhausted = true := rfl
example : (RowSequence.take 4 up).after.last = 2 := rfl
example : (RowSequence.take 4 up).values = [-2,0,2] := rfl
example : (RowSequence.take 4 down).values = [0,-2,3,1] := rfl
example : (RowSequence.take 0 down).after = down := rfl
example : (RowSequence.take 4096 up).after.legal = true :=
  (takes_iff.mpr rfl).preserves rfl

end Tests.PLRowCoercion
