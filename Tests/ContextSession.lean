import SQLean.AdvancedParser
import SQLean.InitialCatalog.ContextSession

namespace Tests.ContextSession
open SQLean SQLean.Advanced SQLean.InitialCatalog.ContextSession

private def review (reason sql : String) : Option Outcome := do
  let stmt ← (Advanced.parse sql).toOption
  guard (relevant stmt)
  return (← check? reason stmt).outcome

private def blocked (reason sql : String) : Bool :=
  match Advanced.parse sql with
  | .ok stmt => (check? reason stmt).isNone
  | _ => false

private def binary (sql : String) : Option Bool := do
  let .subscription value ← review "replication.catalog" sql | none
  return value

#guard binary "ALTER SUBSCRIPTION s SET (binary=0b0_1)" == some true
#guard binary "ALTER SUBSCRIPTION s SET (binary=0o0)" == some false
#guard binary "ALTER SUBSCRIPTION s SET (binary=0x1)" == some true
#guard blocked "replication.catalog" "ALTER SUBSCRIPTION s SET (binary=0x2)"
#guard blocked "replication.catalog" "ALTER SUBSCRIPTION s SET (binary='1')"
#guard blocked "replication.catalog" "ALTER SUBSCRIPTION s SET (binary=1,binary=0)"
#guard (review "replication.catalog" "CREATE PUBLICATION p FOR TABLE postgres.public.u").any
  (fun o => o.sqlstate == some "42P01")
#guard blocked "replication.catalog" "CREATE PUBLICATION p FOR TABLE other.public.u"
#guard blocked "replication.catalog" "CREATE PUBLICATION p FOR TABLE postgres.pg_catalog.pg_class"
#guard blocked "replication.catalog" "CREATE PUBLICATION p FOR TABLE postgres.public.u, public.v"
#guard (review "extension.catalog" "CREATE EXTENSION IF NOT EXISTS plpgsql").any
  (fun o => o matches .installed)
#guard blocked "extension.catalog" "CREATE EXTENSION plpgsql"
#guard blocked "extension.catalog" "CREATE EXTENSION IF NOT EXISTS other_extension"
#guard blocked "extension.catalog" "CREATE EXTENSION IF NOT EXISTS plpgsql WITH SCHEMA public"

private def protectedSet (n handler : String) :=
  "DO $$BEGIN SET effective_io_concurrency = " ++ n ++ "; EXCEPTION WHEN " ++ handler ++ " THEN END$$"

#guard (review "guc.catalog" (protectedSet "1001" "invalid_parameter_value")).any fun
  | .handled e => e.current.display == "1" && e.current == e.onCommit && e.current == e.onRollback
  | _ => false
#guard blocked "guc.catalog" (protectedSet "1000" "invalid_parameter_value")
#guard blocked "guc.catalog" (protectedSet "1001" "undefined_object")
#guard blocked "guc.catalog" "DO $$BEGIN SET effective_io_concurrency = 1001; END$$"
#guard blocked "guc.catalog" "DO $$BEGIN SET effective_io_concurrency = 1001; EXCEPTION WHEN invalid_parameter_value THEN SET effective_io_concurrency = 1; END$$"
#guard blocked "guc_name" (protectedSet "1001" "invalid_parameter_value")

#guard (review "guc_name" "RESET application_name").any fun
  | .session e out => e.current == e.reset && e.reset.display.isEmpty && out.tag == "RESET" &&
      out.columns.isEmpty && out.rows.isEmpty
  | _ => false
#guard (review "guc_name" "SHOW trace_sort").any fun
  | .session e out => e.current.display == "off" && out.tag == "SHOW" &&
      out.columns == [("trace_sort",false)] && out.rows == [[some "off"]]
  | _ => false
#guard blocked "guc_name" "SHOW trace_locks"
#guard blocked "guc_name" "RESET trace_sort"
#guard blocked "guc_name" "SHOW application_name"
#guard blocked "guc.catalog" "SHOW trace_sort"

end Tests.ContextSession
