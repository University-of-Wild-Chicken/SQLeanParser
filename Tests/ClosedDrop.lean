import SQLean.ClosedDrop.Checker
import SQLean.AdvancedParser

namespace SQLean.Tests.ClosedDrop
open SQLean.ClosedDrop

private def empty := "{\"tables\":[]}"
private def present := "{\"tables\":[{\"name\":\"t\",\"columns\":[{\"name\":\"a\",\"type\":\"int\"}]}]}"
private def indexed :=
  "{\"tables\":[{\"name\":\"t\",\"columns\":[{\"name\":\"a\",\"type\":\"int\"}]," ++
  "\"primaryKey\":[\"a\"],\"namedKeys\":{\"idx\":[\"a\"]}}]}"

private def result? (source sql : String) : Option (Bool × List Name) := do
  let .objectRemoval cmd ← (Advanced.parse sql).toOption | none
  let result ← inspect? source cmd
  return (cmd.ifExists,result.witness)

#guard result? empty "DROP TABLE ns.t" == some (false, ["ns","t"])
#guard result? empty "DROP TABLE IF EXISTS t, t, u" == some (true, ["t"])
#guard result? empty "DROP VIEW IF EXISTS t, u" == some (true, ["t"])
#guard result? empty "DROP MATERIALIZED VIEW t" == some (false, ["t"])
#guard result? empty "DROP FOREIGN TABLE IF EXISTS t CASCADE" == some (true, ["t"])
#guard result? empty "DROP SEQUENCE t" == some (false, ["t"])
#guard result? empty "DROP INDEX CONCURRENTLY IF EXISTS idx" == some (true, ["idx"])
#guard result? empty "DROP INDEX CONCURRENTLY IF EXISTS idx CASCADE" == none
#guard result? empty "DROP INDEX CONCURRENTLY IF EXISTS idx, u" == none
#guard result? empty "DROP TRIGGER trig ON ns.t" == some (false, ["ns","t"])
#guard result? empty "DROP RULE IF EXISTS r ON t" == some (true, ["t"])
#guard result? empty "DROP POLICY IF EXISTS p ON ns.t" == none
#guard result? empty "DROP TABLE IF EXISTS t, ns.u" == none
#guard result? empty "DROP INDEX pg_temp.idx" == none
#guard result? empty "DROP INDEX db.public.idx" == none
#guard result? empty "DROP INDEX pg_class" == none
#guard result? empty "DROP SCHEMA ns" == none
#guard result? present "DROP TABLE t, missing" == some (false, ["missing"])
#guard result? present "DROP TABLE missing, t" == some (false, ["missing"])
#guard result? present "DROP TABLE IF EXISTS missing, t" == none
#guard result? present "DROP TABLE IF EXISTS t, missing" == none
#guard result? present "DROP TRIGGER IF EXISTS t ON u" == some (true, ["u"])
#guard result? present "DROP TRIGGER IF EXISTS u ON t" == none
#guard result? indexed "DROP INDEX IF EXISTS idx" == none
#guard result? indexed "DROP INDEX IF EXISTS u" == some (true, ["u"])
#guard result? "{\"tables\":[],\"unregistered\":true}" "DROP INDEX IF EXISTS u" == none

end SQLean.Tests.ClosedDrop
