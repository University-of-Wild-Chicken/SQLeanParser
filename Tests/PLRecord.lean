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

def plRecordTests : IO Unit := do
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
