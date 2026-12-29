import SQLean.ClosedAlter.Checker
import SQLean.AdvancedParser

namespace SQLean.Tests.ClosedAlter
open SQLean.ClosedAlter

private def empty := "{\"tables\":[]}"
private def present := "{\"tables\":[{\"name\":\"t\",\"columns\":[{\"name\":\"a\",\"type\":\"int\"}]}]}"

private def skipped? (source sql : String) : Option Bool := do
  match ← (Advanced.parse sql).toOption with
  | .relationAlteration cmd => return (← actions? source cmd).skipped
  | .relationSettings cmd => return (← settings? source cmd).skipped
  | _ => none

#guard skipped? empty "ALTER TABLE t SET (fillfactor=80)" == some false
#guard skipped? empty "ALTER TABLE IF EXISTS t SET (fillfactor=80)" == some true
#guard skipped? empty "ALTER TABLE ONLY ns.t REPLICA IDENTITY NOTHING" == some false
#guard skipped? empty "ALTER TABLE IF EXISTS t ENABLE ROW LEVEL SECURITY" == some true
#guard skipped? empty "ALTER TABLE t DROP CONSTRAINT IF EXISTS c" == some false
#guard skipped? empty "ALTER TABLE ns.t ADD CONSTRAINT ck CHECK (a > 0)" == some false
#guard skipped? empty "ALTER TABLE IF EXISTS ns.t SET (fillfactor=80)" == none
#guard skipped? empty "ALTER TABLE IF EXISTS ns.t ENABLE ROW LEVEL SECURITY" == none
#guard skipped? empty "ALTER TABLE IF EXISTS t ALTER COLUMN 0 SET STATISTICS 2" == none
#guard skipped? empty "ALTER TABLE t INHERIT t" == none
#guard skipped? empty "ALTER TABLE pg_class ENABLE ROW LEVEL SECURITY" == none
#guard skipped? empty "ALTER TABLE pg_temp.t SET (fillfactor=80)" == none
#guard skipped? empty "ALTER INDEX t SET (fillfactor=80)" == some false
#guard skipped? empty "ALTER INDEX IF EXISTS t SET (fillfactor=80)" == some true
#guard skipped? empty "ALTER MATERIALIZED VIEW t SET (fillfactor=80)" == some false
#guard skipped? empty "ALTER VIEW t RESET (security_barrier)" == some false
#guard skipped? empty "ALTER SEQUENCE t SET LOGGED" == some false
#guard skipped? empty "ALTER FOREIGN TABLE t DROP COLUMN IF EXISTS c" == some false
#guard skipped? empty "ALTER FOREIGN TABLE IF EXISTS t ADD COLUMN c int" == some true
#guard skipped? empty "ALTER VIEW IF EXISTS private.t RESET (security_barrier)" == none
#guard skipped? present "ALTER INDEX t SET (fillfactor=80)" == none
#guard skipped? present "ALTER FOREIGN TABLE IF EXISTS t ADD COLUMN c int" == none
#guard skipped? present "ALTER TABLE t SET (fillfactor=80)" == none
#guard skipped? present "ALTER TABLE IF EXISTS t ENABLE ROW LEVEL SECURITY" == none
#guard skipped? present "ALTER TABLE ns.t SET (fillfactor=80)" == none
#guard skipped? present "ALTER TABLE u SET (fillfactor=80)" == some false

end SQLean.Tests.ClosedAlter
