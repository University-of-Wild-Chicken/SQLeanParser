import SQLean.RoutineContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced RoutineContract

example (h : GeneralCommand p catalog r caller atomic (.truncate d) cols uses) : False := by cases h

example (h : GeneralCommand p catalog r caller true (.utility (.notify n msg)) cols uses) : False := by
  cases h with | notify impossible _ => cases impossible

def routineCommandTests : IO Unit := do
  let t : CatalogTable := {name := "t", columns := [{name := "x",type := ⟨.int,[]⟩,nullable := some true}]}
  for (sql,success) in [
    ("CREATE FUNCTION f() RETURNS int LANGUAGE sql BEGIN ATOMIC WITH d AS (DELETE FROM t RETURNING x) SELECT x FROM d; END",true),
    ("CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'WITH d AS (DELETE FROM t RETURNING x) SELECT x FROM d;'",true),
    ("CREATE FUNCTION f() RETURNS int LANGUAGE sql BEGIN ATOMIC NOTIFY chan; RETURN 1; END",false),
    ("CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'NOTIFY chan; SELECT 1;'",true),
    ("CREATE FUNCTION f() RETURNS int LANGUAGE sql BEGIN ATOMIC TRUNCATE t; RETURN 1; END",false),
    ("CREATE FUNCTION f() RETURNS int LANGUAGE sql BEGIN ATOMIC EXPLAIN SELECT x FROM t; SELECT 1; END",false)] do
    let q ← expectOk sql (Advanced.parse sql)
    SQLean.Tests.assert ((← expectOk sql (Advanced.parse (Advanced.renderPostgres q))) == q) sql
    let .routine r := q | throw (IO.userError sql)
    SQLean.Tests.assert ((RoutineContract.check .basicV37 [t] r).isOk == success) sql

end SQLean.Tests
