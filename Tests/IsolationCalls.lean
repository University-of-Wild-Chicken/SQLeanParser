import SQLean.InitialCatalog.IsolationCalls

namespace SQLean.Tests.IsolationCalls
open InitialCatalog.IsolationCalls

private def inspect (sql : String) : Option Decision := do
  let stmt ← (Advanced.parse sql).toOption
  return (← check? sql stmt).decision

private def describes (sql : String) (oids : List Nat) : Bool := Id.run do
  let some (.projection p) := inspect sql | return false
  return p.output.map (·.type.oidValue) == oids

private def installs (sql : String) (oids : List Nat) : Bool := Id.run do
  let some (.definition row plans) := inspect sql | return false
  return row.schema == "public" && (plans.flatMap (·.calls)).map (·.oid) == oids

private def locked := "SELECT pg_catalog.pg_advisory_lock(a.i,b.j),a.i,b.j " ++
  "FROM generate_series(1,3) a(i) CROSS JOIN generate_series(5,2,-1) b(j)"

#guard describes locked [2278,23,23]
#guard describes "SELECT pg_notification_queue_usage() > -1 AS pending" [16]
#guard describes "SELECT pg_advisory_lock('pg_catalog.pg_proc'::regclass::bigint)" [2278]
#guard describes "SELECT count(pg_notify('ready', x.n::text)) FROM generate_series(3,7) x(n)" [20]
#guard describes "SELECT p.relid::regclass AS t FROM pg_get_publication_tables('p','q') p ORDER BY t" [2205]
#guard (inspect (locked.replace "b(j)" "a(j)")).isNone
#guard (inspect (locked.replace "b.j" "a.j")).isNone
#guard (inspect (locked ++ " WHERE false")).isNone
#guard (inspect "SELECT pg_advisory_lock('missing'::regclass::int8)").isNone
#guard (inspect "SELECT pg_advisory_lock(2147483648,1)").isNone
#guard (inspect "SELECT pg_advisory_lock($1)").isNone
#guard (inspect "SELECT attrs::regclass FROM pg_get_publication_tables('p')").isNone
#guard (inspect "SELECT relid::regclass FROM pg_get_publication_tables('p') ORDER BY nope").isNone

private def routine := "CREATE FUNCTION public.guard_key(int,int) RETURNS int LANGUAGE SQL " ++
  "AS 'SELECT pg_advisory_xact_lock($2); SELECT 9' PARALLEL SAFE"
private def digest := "CREATE OR REPLACE FUNCTION values_digest() RETURNS text LANGUAGE SQL " ++
  "AS 'SELECT array_agg(md5(item::text))::text FROM generate_series(2,12) s(item)'"

#guard installs routine [3089]
#guard installs (routine.replace "lock($2)" "lock_shared($2,$1)") [3094]
#guard installs digest [2311,2335]
#guard (inspect (routine.replace "$2" "$3")).isNone
#guard (inspect (routine.replace "$2" "$0")).isNone
#guard (inspect (routine.replace "SELECT 9" "SELECT 1,2")).isNone
#guard (inspect (routine.replace "SELECT 9" "SELECT pg_advisory_lock(42)")).isNone
#guard (inspect (digest.replace "md5(item" "md5(unbound")).isNone
#guard (inspect (digest.replace "RETURNS text" "RETURNS int")).isNone

private def missing := "CREATE FUNCTION fresh() RETURNS int LANGUAGE SQL RETURN absent_key() + 3"
#guard inspect missing matches some (.missing "absent_key")
#guard (inspect (missing.replace "absent_key" "pg_backend_pid")).isNone
#guard (inspect (missing.replace "fresh()" "unknown_schema.fresh()")).isNone

private def mismatch : Bool := Id.run do
  let .ok stmt := Advanced.parse routine | return false
  return (check? (routine.replace "$2" "$1") stmt).isNone

#guard mismatch

end SQLean.Tests.IsolationCalls
