import SQLean.InitialCatalog.SystemView
import SQLean.AdvancedParser

namespace SQLean.Tests.SystemView
open InitialCatalog.SystemView

private def parse (sql : String) : Option Advanced.ViewStatement := do
  let .ok (.view cmd) := Advanced.parse ("CREATE VIEW v AS SELECT " ++ sql) | none
  return cmd

private def verdict (sql : String) : Option String := do
  match ← decide? (← parse sql) with
  | .accept .. => return "00000"
  | .reject state .. => return state

private def output (sql : String) : Option (List (Name × Nat × Option CollationId)) := do
  let .accept r _ ← decide? (← parse sql) | none
  return r.attrs.map fun a => (a.name,a.oid,a.collation)

private def activity := " FROM pg_stat_get_activity(NULL) a"
private def joined := " FROM pg_class c LEFT JOIN pg_index i ON c.oid=i.indrelid"
private def total := "sum(pg_stat_get_numscans(i.indexrelid))::bigint AS total"

#guard (output "* FROM pg_lock_status()").map List.length == some 16
#guard output "s.parameter_types,s.result_types FROM pg_prepared_statement() s" ==
  some [("parameter_types",2211,none),("result_types",2211,none)]
#guard output "l.kind, l.ordinality FROM pg_lock_status() WITH ORDINALITY l(kind)" ==
  some [("kind",25,some .databaseDefault),("ordinality",20,none)]
#guard output "w.pid FROM pg_stat_get_wal_receiver() w WHERE w.pid IS NOT NULL" ==
  some [("pid",23,none)]
#guard output ("a.pid,d.datname" ++ activity ++ " JOIN pg_database d ON a.datid=d.oid") ==
  some [("pid",23,none),("datname",19,some .c)]
#guard output ("CASE a.pid WHEN 1 THEN NULL ELSE a.pid END" ++ activity) == some [("pid",23,none)]
#guard output ("c.oid," ++ total ++ joined ++ " GROUP BY c.oid") ==
  some [("oid",26,none),("total",20,none)]
#guard verdict (total ++ joined) == some "00000"
#guard verdict ("c.oid," ++ total ++ joined) == some "42803"
#guard verdict ("a.pid AS backend,count(*)" ++ activity ++ " GROUP BY backend") == some "00000"
#guard verdict ("a.pid AS backend,count(*)" ++ activity ++ " GROUP BY 1") == some "00000"
#guard verdict ("a.pid AS datid" ++ activity ++ " GROUP BY datid") == some "42803"
#guard verdict ("a.pid AS x,a.datid AS x" ++ activity ++ " GROUP BY x") == some "42702"
#guard verdict ("a.pid,a.pid" ++ activity) == some "42701"
#guard verdict ("sum(max(a.datid))" ++ activity) == some "42883"
#guard verdict ("max(sum(a.pid))" ++ activity) == some "42803"
#guard verdict ("a.unknown_column" ++ activity) == some "42703"
#guard verdict ("a.pid" ++ activity ++ " WHERE a.pid") == some "42804"
#guard verdict "pid FROM pg_stat_get_activity('bad')" == some "22P02"
#guard verdict "pid FROM pg_stat_get_activity(false)" == some "42883"
#guard verdict "pid FROM public.pg_lock_status()" == none
#guard verdict "pid FROM custom_table_function()" == none
#guard verdict ("a.pid" ++ activity ++ " LIMIT 1") == none
#guard verdict "c.relname FROM pg_class c GROUP BY c.oid" == some "00000"
#guard verdict "c.relname FROM pg_class c(k) GROUP BY c.k" == some "00000"
#guard verdict "c.oid FROM pg_class c GROUP BY c.relname" == some "42803"
#guard verdict "c.oid AS xmin FROM pg_class c GROUP BY xmin" == none
#guard verdict "s.slot_name FROM pg_get_replication_slots() s JOIN pg_class c ON xmin IS NOT NULL" == none

end SQLean.Tests.SystemView
