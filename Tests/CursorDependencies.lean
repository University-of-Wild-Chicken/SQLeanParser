import SQLean.CursorContract.DependencyLookup
import SQLean.SequenceContract.TargetLookup
import SQLean.AdvancedParser

namespace SQLean.Tests.CursorDependencies
open Advanced

private def empty := "{\"tables\":[]}"
private def present := "{\"tables\":[{\"name\":\"t\",\"columns\":[{\"name\":\"x\",\"type\":\"int\"}]}]}"

private def required? (source sql : String) (fuel := 32) : Option (List Name) := do
  let .cursor (.declare d) ← (Advanced.parse ("DECLARE c CURSOR FOR " ++ sql)).toOption | none
  let result ← CursorContract.DependencyLookup.exclude? source d fuel
  return result.miss.schema.toList ++ [result.miss.name]

#guard required? empty "SELECT x FROM t" == some ["t"]
#guard required? empty "SELECT * FROM ONLY app.t AS a" == some ["app","t"]
#guard required? empty "SELECT * FROM t TABLESAMPLE SYSTEM (10)" == some ["t"]
#guard required? empty "SELECT count(*) FROM t" == some ["t"]
#guard required? empty "SELECT rank() OVER (ORDER BY x) FROM t" == some ["t"]
#guard required? empty "SELECT * FROM t ORDER BY x FETCH FIRST 2 ROWS WITH TIES" == some ["t"]
#guard required? present "SELECT x FROM t UNION ALL SELECT x FROM u" == some ["u"]
#guard required? present "SELECT * FROM t JOIN u USING (x)" == some ["u"]
#guard required? present "SELECT * FROM t CROSS JOIN u" == some ["u"]
#guard required? present "SELECT * FROM t, (SELECT x FROM u) AS v" == some ["u"]
#guard required? empty "WITH t AS (SELECT 1) SELECT * FROM t" == none
#guard required? empty "SELECT * FROM pg_attribute" == none
#guard required? empty "SELECT * FROM pg_temp.t" == none
#guard required? empty "SELECT * FROM generate_series(1,3) AS t" == none
#guard required? empty "SELECT * FROM t" 0 == none
#guard required? present "SELECT * FROM t" == none
#guard required? "{\"tables\":[],\"cursorPortals\":{}}" "SELECT x FROM t" == none

private def sequence? (source sql : String) : Option String := do
  let .sequenceDDL cmd ← (Advanced.parse sql).toOption | none
  let decision ← SequenceContract.Target.inspect? source cmd
  return decision.result.code.getD "skip"

#guard sequence? empty "ALTER SEQUENCE t CACHE 1" == some "sequence.missing_relation"
#guard sequence? empty "ALTER SEQUENCE IF EXISTS t CACHE 0" == some "skip"
#guard sequence? empty "ALTER SEQUENCE IF EXISTS private.t CACHE 1" == none
#guard sequence? empty "ALTER SEQUENCE IF EXISTS pg_class CACHE 1" == none
#guard sequence? empty "CREATE SEQUENCE fresh OWNED BY t.x" == some "sequence.missing_owner"
#guard sequence? empty "CREATE SEQUENCE IF NOT EXISTS fresh OWNED BY t.x" == none
#guard sequence? present "ALTER SEQUENCE t OWNED BY missing.x" == some "sequence.missing_owner"
#guard sequence? present "ALTER SEQUENCE IF EXISTS t OWNED BY missing.x" == none
#guard sequence? present "ALTER SEQUENCE t CACHE 1" == none
#guard sequence? present "CREATE SEQUENCE fresh OWNED BY t.x" == none
#guard sequence? "{\"tables\":[],\"sequenceState\":{}}" "ALTER SEQUENCE t RESTART" == none

end SQLean.Tests.CursorDependencies
