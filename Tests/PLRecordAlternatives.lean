import SQLean.PLpgSQL.RecordAlternatives

namespace SQLean.Tests.PLRecordAlternatives
open Advanced SelectContract PLpgSQL.RecordAlternatives
open PLpgSQL.ConcreteEntry (Tuple RowPlan)

private def pair : Tuple := ⟨[(.int32,1),(.int32,2)]⟩
private def text : Tuple := ⟨[(.text,"x")]⟩
private def ints : List OutputColumn := [{name := "x", type := ⟨.int32,false⟩},{name := "y", type := ⟨.int32,false⟩}]
private def separated := RowPlan.threshold false 0 pair text
private def repeated := RowPlan.cases [(1,pair),(1,text),(2,pair)] pair

#guard descriptors separated .nullable == [[25],[23,23]]
#guard descriptors separated .present == [[25],[23,23]]
#guard descriptors separated (.fixed none) == [[25]]
#guard descriptors separated (.fixed (some 1)) == [[23,23]]
#guard decide? separated .nullable .anonymous = some .valid
#guard decide? separated .present (.columns ints) = none
#guard decide? separated (.fixed (some 1)) (.columns ints) = some .valid
#guard decide? separated (.fixed none) (.columns ints) = some .mismatch
#guard decide? separated .present (.columns [{name := "z", type := ⟨.int64,false⟩}]) = some .mismatch
#guard descriptors repeated .nullable == [[23,23]]
#guard decide? repeated .nullable (.columns ints) = some .valid
#guard decide? (.threshold true 0 pair text) .nullable .target = some .materialization
#guard decide? (.threshold true 0 pair text) .nullable .anonymous = some .missing
#guard decide? (.threshold true 2147483647 text pair) .nullable (.columns ints) = some .valid
#guard decide? (.threshold true 2147483646 text pair) .nullable (.columns ints) = none
#guard !Inputs.present.allows none
#guard !Inputs.nullable.allows (some (-2147483649))
#guard !Inputs.nullable.allows (some 2147483648)
#guard Inputs.nullable.allows (some (-2147483648))

private def accepted (body : String) (source := "{\"tables\":[]}") (attrs := "") : Bool := Id.run do
  let sql := "CREATE FUNCTION f(n int) RETURNS record LANGUAGE plpgsql " ++ attrs ++ " AS $$" ++ body ++ "$$"
  let .ok (.routine r) := Advanced.parse sql | return false
  let some p := certify r source none "plpgsql_return_record" | return false
  return decide (p.outcome = some .valid)

private def program := "BEGIN RETURN CASE n WHEN 1 THEN ROW(1, 2) ELSE ROW('abc'::text) END; END"
private def branch (stmt : String) :=
  "DECLARE v record; BEGIN IF n > 2 THEN SELECT INTO v 5,6; RETURN v; ELSE " ++ stmt ++ "; RETURN v; END IF; END"

#guard accepted program
#guard accepted program "{\"tables\":[],\"routineInvocationNulls\":[true]}"
#guard accepted (branch "SELECT INTO v 1 AS x, 'x'::text AS x")
#guard !accepted (branch "SELECT INTO v 1 AS x WHERE false")
#guard !accepted (branch "SELECT INTO v 1 AS x FROM src")
#guard !accepted (branch "SELECT INTO v 1 AS x; v.x := 9")
#guard !accepted (branch "SELECT INTO v 1, n")
#guard !accepted (branch "SELECT INTO STRICT v 1, 2")
#guard !accepted program "{}"
#guard !accepted program "{\"tables\":[],\"routineInvocationNulls\":[false,true]}"
#guard !accepted program "{\"tables\":[],\"routineResultContext\":\"other\"}"
#guard !accepted program "{\"tables\":[],\"routineInvocationArguments\":[1]}"
#guard !accepted program "{\"tables\":[],\"plpgsqlExpectedRecord\":[]}"
#guard !accepted program "{\"tables\":[]}" "STRICT"
#guard !accepted "BEGIN RETURN CASE n WHEN 1 THEN ROW(n) ELSE ROW(0) END; END"
#guard !accepted "BEGIN RETURN CASE n WHEN 1 THEN ROW(0) END; END"
#guard !accepted "BEGIN RETURN CASE n WHEN 1 THEN ROW(2147483648) ELSE ROW(0) END; END"

end SQLean.Tests.PLRecordAlternatives
