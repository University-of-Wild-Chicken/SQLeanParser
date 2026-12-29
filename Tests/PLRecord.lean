import SQLean.PLpgSQL.AssignmentEntry
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import SQLean.RoutineContract.Checker
import SQLean.CallContract.Spec
import Tests.Support

namespace SQLean.Tests
open Advanced PLpgSQL SelectContract

private def table : CatalogTable := {name := "t", schema := some "public", columns := [
  {name := "id", type := ⟨.int,[]⟩, nullable := some false},
  {name := "s", type := ⟨.text,[]⟩, nullable := some true}]}

example : (tableRow? [table] (some "public") "t").map (List.map (fun c => c.type.nullable)) = some [true,true] := rfl

example : rowResultAccepts (.named [⟨"a",⟨.int32,true⟩,none⟩]) [⟨"b",⟨.int32,false⟩,none⟩] = true := rfl

example : CallContract.compatibleResult (.scalar ⟨.named none "t",[]⟩) (.scalar ⟨.named (some "public") "t",[]⟩) [table] = true := rfl

open AssignmentEntry

example (w : AssignmentEntry.Witness cat caller schema r)
    (same : w.plan.shape = .recordLoop p) :
    w.code = if p.descriptor p.iterations == some p.returned then none else some "42703" :=
  w.recordLoop same

example : RecordLoop.count false 3 2 = 0 := rfl
example : RecordLoop.count true 3 2 = 2 := rfl

example : RecordLoop.issue ⟨"a","a","b","a",0⟩ = none := by decide
example : RecordLoop.issue ⟨"a","a","b","b",1⟩ = none := by decide
example : RecordLoop.issue ⟨"a","a","b","b",2⟩ = some "42703" := by decide
example : RecordLoop.issue ⟨"a","a","a","a",2147483648⟩ = none := by decide
example : RecordLoop.issue ⟨"a","a","b","b",2147483648⟩ = some "42703" := by decide

private def recordLoopTests : IO Unit := do
  for (bounds,label,result,code) in [
    ("1..2","b","b",some "42703"), ("1..1","b","b",none), ("1..1","b","a",some "42703"),
    ("2..1","b","a",none), ("REVERSE 2..1","b","b",some "42703"),
    ("REVERSE 2..1","a","a",none), ("0..2147483647","b","b",some "42703")] do
    let sql := "CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS $$DECLARE v RECORD; BEGIN " ++
      "SELECT 1 AS a INTO v; FOR i IN " ++ bounds ++ " LOOP SELECT v.a AS " ++ label ++
      " INTO v; END LOOP; RETURN v." ++ result ++ "; END$$"
    let .routine r ← expectOk sql (Advanced.parse sql) | throw (IO.userError sql)
    let some cert := AssignmentEntry.check? [] {} "{\"tables\":[]}" r | throw (IO.userError sql)
    SQLean.Tests.assert (cert.code == code && (cert.plan.shape matches .recordLoop _)) sql

def plRecordTests : IO Unit := do
  recordLoopTests
  for (body,success) in [
    ("DECLARE x public.t%ROWTYPE; BEGIN x.id:=7; RETURN x; END",true),
    ("DECLARE x RECORD; BEGIN SELECT id,s INTO x FROM t; RETURN x; END",true),
    ("DECLARE x RECORD; BEGIN SELECT id INTO x FROM t; RETURN x; END",false),
    ("BEGIN RETURN ROW(1,'ok')::public.t; END",true),
    ("DECLARE x public.t; BEGIN x:=ROW(4,'hi'); RETURN x; END",true),
    ("DECLARE x public.t; BEGIN IF found THEN RETURN x; END IF; END",false)] do
    let src := "CREATE FUNCTION f() RETURNS public.t LANGUAGE plpgsql AS $$" ++ body ++ "$$"
    let q ← expectOk src (Advanced.parse src)
    SQLean.Tests.assert ((← expectOk body (Advanced.parse (Advanced.renderPostgres q))) == q) body
    let .routine r := q | throw (IO.userError body)
    SQLean.Tests.assert ((RoutineContract.check .basicV37 [table] r).isOk == success) body

end SQLean.Tests
