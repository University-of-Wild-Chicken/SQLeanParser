import SQLean.InitialCatalog.StockPrivileges
import SQLean.AdvancedParser

namespace SQLean.Tests.StockPrivileges
open InitialCatalog

private def check (sql : String) : Option (String × List Access.Row × List Access.Row) := do
  let .ok s := Advanced.parse sql | none
  match ← InitialCatalog.StockPrivileges.decide? s with
  | .reject code _ _ => some (code,[],[])
  | .accept before after _ => some ("00000",before,after)

private def columns (sql : String) : Option (List String × List String) := do
  let some ("00000",before,after) := check sql | none
  return (before.filterMap (·.column),after.filterMap (·.column))

private def granted := ["oid","subdbid","subskiplsn","subname","subowner","subenabled",
  "subbinary","substream","subtwophasestate","subdisableonerr","subpasswordrequired",
  "subrunasowner","subslotname","subsynccommit","subpublications","suborigin"]

#guard SystemRelations.registered.length == 140
#guard columns "REVOKE ALL ON pg_subscription FROM public" == some (granted,[])
#guard columns "REVOKE SELECT ON pg_catalog.pg_subscription FROM public" == some (granted,[])
#guard columns "REVOKE SELECT (subdbid, suborigin) ON pg_subscription FROM public" ==
  some (granted,(granted.erase "subdbid").erase "suborigin")
#guard columns "REVOKE GRANT OPTION FOR SELECT (oid) ON pg_subscription FROM public" ==
  some (granted,granted)
#guard columns "GRANT SELECT (subconninfo) ON pg_subscription TO public" ==
  some (granted,granted.take 12 ++ ["subconninfo"] ++ granted.drop 12)

private def status (sql : String) := (check sql).map Prod.fst
#guard status "GRANT ALL ON pg_shadow TO PUBLIC WITH GRANT OPTION" == some "0LP01"
#guard status "GRANT SELECT (missing) ON pg_subscription TO PUBLIC" == some "42703"
#guard status "GRANT SELECT (missing) ON pg_shadow TO missing_role" == some "42704"
#guard status "GRANT DELETE (missing) ON pg_shadow TO PUBLIC" == some "0LP01"
#guard status "GRANT SELECT ON pg_shadow, pg_catalog.pg_shadow TO pg_monitor" == some "00000"
#guard status "GRANT USAGE ON pg_settings TO PUBLIC" == some "0LP01"
#guard status "REVOKE SELECT ON app_table FROM PUBLIC" == none
#guard status "REVOKE SELECT ON ALL TABLES IN SCHEMA app FROM PUBLIC" == none

private def noChange (sql : String) := (check sql).any fun (code,before,after) =>
  code == "00000" && before == after

#guard noChange "GRANT SELECT, UPDATE ON pg_settings TO PUBLIC"
#guard noChange "GRANT SELECT ON pg_backend_memory_contexts TO pg_read_all_stats"
#guard noChange "REVOKE ALL ON pg_shadow, pg_largeobject FROM PUBLIC"
#guard !noChange "REVOKE SELECT ON pg_stat_activity FROM PUBLIC"

end SQLean.Tests.StockPrivileges
