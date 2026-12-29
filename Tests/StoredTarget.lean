import SQLean.StoredTarget.Checker
import SQLean.AdvancedParser

namespace SQLean.Tests.StoredTarget
open Advanced SQLean.StoredTarget

private def schema := "{\"tables\":[{\"name\":\"t\",\"columns\":[{\"name\":\"a\",\"type\":\"integer\"}]}]}"
private def empty := "{\"tables\":[]}"

private def issue (env sql : String) : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  let some c := check? env stmt | return "open"
  return c.why.code

#guard issue empty "CREATE INDEX IF NOT EXISTS i ON t(a)" == "stored.missing_table"
#guard issue empty "CREATE INDEX CONCURRENTLY i ON t USING hash (a)" == "stored.missing_table"
#guard issue empty "CREATE INDEX i ON t ((a+1)) WHERE a > 0" == "stored.missing_table"
#guard issue empty "CREATE STATISTICS IF NOT EXISTS s ON a,b FROM t" == "stored.missing_table"
#guard issue schema "CREATE INDEX i ON t (a,b)" == "stored.missing_key"
#guard issue schema "CREATE INDEX i ON t (a) INCLUDE (b)" == "stored.missing_include"
#guard issue schema "CREATE INDEX i ON t (a)" == "open"
#guard issue schema "CREATE INDEX i ON t (ctid)" == "open"
#guard issue schema "CREATE STATISTICS IF NOT EXISTS s ON a,b FROM t" == "open"
#guard issue empty "CREATE INDEX i ON pg_class (oid)" == "open"
#guard issue empty "CREATE INDEX i ON pg_temp.t (x)" == "open"
#guard issue "{\"tables\":[],\"extra\":true}" "CREATE INDEX i ON t (a)" == "open"

end SQLean.Tests.StoredTarget
