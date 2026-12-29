import SQLean.PLpgSQL.PreparedParameters

namespace SQLean.Tests.PLpgSQLPreparedParameters
open Advanced SelectContract PLpgSQL.PreparedParameters

private def i4 : DataType := ⟨.int,[]⟩
private def i8 : DataType := ⟨.bigInt,[]⟩
private def text : DataType := ⟨.text,[]⟩
private def num : DataType := ⟨.numeric,[]⟩
private def ref (i : Nat) : Advanced.Expr := .parameter (.numbered i)
private def sig (refs : List Use) (start : ParameterEnv := []) : Option (List DataType) := do
  let checked ← infer? start refs
  signature checked.val (indexes checked.val)

#guard sig [⟨1,some i4⟩,⟨1,some text⟩] == some [i4]
#guard sig [⟨2,some i8⟩,⟨1,some text⟩] == some [text,i8]
#guard sig [⟨1,none⟩,⟨1,some i4⟩] == none
#guard sig [⟨1,some i4⟩,⟨1,none⟩] == some [i4]
#guard sig [⟨2,some i4⟩] == none
#guard sig [⟨2,some i4⟩] [⟨1,i8,true⟩] == some [i8,i4]
#guard sig [⟨1,some i4⟩,⟨2,some i8⟩] [⟨1,text,true⟩] == some [text,i8]
#guard (infer? [] [⟨0,some i8⟩]).isNone
#guard (infer? [] [⟨65536,some i8⟩]).isNone
#guard uses 2 (.cast (ref 3) ⟨.numeric,[6,2]⟩) == some [⟨3,some num⟩]
#guard uses 2 (.binary .add (ref 1) (.literal (.int 4))) == some [⟨1,some i4⟩]
#guard uses 2 (.binary .lt (.literal (.int 2147483648)) (ref 2)) == some [⟨2,some i8⟩]
#guard uses 2 (.unary .not (ref 1)) == some [⟨1,some ⟨.bool,[]⟩⟩]
#guard uses 2 (.parameter (.anonymous 1)) == none

private def query (items : List Advanced.SelectItem) : PreparedQuery :=
  ⟨"p",[],.query {body := .select {items}},[]⟩
private def first := query [.expression (.cast (ref 1) i4)]
private def gap := query [.expression (.cast (ref 2) i8)]
private def target (d : PreparedQuery) : Option String := do
  let s ← scan? d
  match ← outcome? .basicV37 s 256 with
  | .installed .. => return "00000"
  | .missing .. => return "42P18"

#guard target first == some "00000"
#guard target gap == some "42P18"
#guard target (query [.expression (ref 1)]) == none
#guard target (query [.expression (.cast (ref 257) text)]) == none
#guard target (query [.expression (.cast (ref 1) i4),.expression (.column none "not_present")]) == none

example (two : Inference env us result) (one : Inference env us prior) :
    result = prior := two.unique one

example (s : Scan d) : Supplies s.env s.refs ∧ ¬ Supplies [] s.refs :=
  ⟨s.supplies,s.noStandalone⟩

example (s : Scan d) (ts : List DataType) (needed : ts ≠ [])
    (ok : PreparedContract.DefinitionValid p [] (inferred d ts) cols) :
    ∀ out after, ¬ PreparedContract.Transition p [] [⟨inferred d ts,cols⟩]
      (.execute d.name []) out after := (s.lifecycle needed ok).2

end SQLean.Tests.PLpgSQLPreparedParameters
