import SQLean.AdvancedParser
import SQLean.InitialCatalog.IsolationUtility

namespace SQLean.Tests.IsolationUtility
open Advanced InitialCatalog.IsolationUtility

private def outcome (sql : String) (schema : Option String := none) : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  let some c := check? schema stmt | return "outside"
  if let some d := c.issue then return d.code
  return if c.unchanged then "skipped" else "admitted"

private def empty := some "{\"tables\":[]}"
private def rich := some "{\"tables\":[],\"rawModeVariables\":[\"v\"]}"

#guard outcome "VACUUM FREEZE pg_catalog.pg_inherits" == "admitted"
#guard outcome "VACUUM (FREEZE ON) pg_class" empty == "admitted"
#guard outcome "VACUUM (FREEZE false) pg_class" == "outside"
#guard outcome "VACUUM FREEZE public.pg_inherits" == "outside"
#guard outcome "VACUUM FREEZE pg_catalog.pg_inherits" rich == "outside"
#guard outcome "REINDEX TABLE CONCURRENTLY pg_toast.absent" == "postgresql.42P01"
#guard outcome "REINDEX INDEX CONCURRENTLY pg_toast.absent" empty == "postgresql.42P01"
#guard outcome "REINDEX INDEX CONCURRENTLY pg_toast.pg_toast_1260_index" == "outside"
#guard outcome "REINDEX INDEX CONCURRENTLY public.absent" == "outside"
#guard outcome "REINDEX INDEX CONCURRENTLY pg_toast.absent" rich == "outside"
#guard outcome "REINDEX (TABLESPACE other, CONCURRENTLY) TABLE pg_toast.absent" == "outside"
#guard outcome "DROP FUNCTION IF EXISTS otherschema.f()" empty == "skipped"
#guard outcome "DROP FUNCTION IF EXISTS otherschema.f()" rich == "outside"
#guard outcome "DROP FUNCTION otherschema.f()" empty == "outside"
#guard outcome "DROP FUNCTION IF EXISTS pg_catalog.now()" empty == "outside"

end SQLean.Tests.IsolationUtility
