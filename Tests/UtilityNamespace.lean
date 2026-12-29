import SQLean.InitialCatalog.UtilityNamespace
import SQLean.AdvancedParser

namespace SQLean.Tests.UtilityNamespace
open InitialCatalog.UtilityNamespace

private def compact := "{\"tables\":[]}"

private def outcome (sql : String) (schema : String := compact) : Option (String × Bool) := do
  let stmt ← (Advanced.parse sql).toOption
  let code := match stmt with
    | .refreshCollation _ => "collation_version.state"
    | .relationAlteration _ => "relation_alter.catalog"
    | .typeDefinition _ => "type_definition.catalog"
    | _ => "domain.catalog"
  let c ← check? schema code stmt
  return (c.issue.getD "00000", c.unchanged)

private def refresh := "ALTER COLLATION postgres.pg_catalog.\"default\" REFRESH VERSION"
private def moveAll := "ALTER TABLE ALL IN TABLESPACE pg_default OWNED BY sqlean_test SET TABLESPACE pg_default"
private def domain := "CREATE DOMAIN pg_catalog.ticket AS integer"

#guard outcome refresh == some ("XX000",false)
#guard outcome (refresh.replace "pg_catalog" "other_schema") == some ("3F000",false)
#guard outcome (refresh.replace "postgres.pg_catalog." "") == some ("XX000",false)
#guard (outcome (refresh.replace "postgres" "other_db")).isNone
#guard (outcome (refresh.replace "pg_catalog" "pg_temp")).isNone
#guard (outcome (refresh.replace "default" "C")).isNone
#guard (outcome (refresh.replace "pg_catalog" "public")).isNone

#guard outcome moveAll == some ("00000",true)
#guard outcome ((moveAll.replace "TABLE ALL" "INDEX ALL") ++ " NOWAIT") == some ("00000",true)
#guard outcome (moveAll.replace "TABLE ALL" "MATERIALIZED VIEW ALL") == some ("00000",true)
#guard outcome (moveAll.replace "sqlean_test" "CURRENT_USER") == some ("00000",true)
#guard (outcome (moveAll.replace "sqlean_test" "unknown_role")).isNone
#guard (outcome (moveAll.replace "pg_default" "pg_global")).isNone
#guard (outcome (moveAll.replace "SET TABLESPACE pg_default" "SET TABLESPACE other")).isNone

#guard outcome domain == some ("00000",false)
#guard outcome (domain.replace "integer" "varchar(13)") == some ("00000",false)
#guard outcome (domain.replace "integer" "numeric(6,2)") == some ("00000",false)
#guard outcome (domain.replace "integer" "int[]") == some ("00000",false)
#guard outcome (domain.replace "ticket" "box") == some ("42710",false)
#guard outcome (domain.replace "integer" "missing_base") == some ("42704",false)
#guard (outcome (domain.replace "ticket" "_int4")).isNone
#guard (outcome (domain.replace "pg_catalog" "public")).isNone
#guard (outcome (domain ++ " DEFAULT 2")).isNone
#guard (outcome (domain ++ " CHECK (VALUE > 1)")).isNone

#guard (outcome domain "{\"tables\":[],\"domainState\":{}}").isNone
#guard (outcome refresh "{\"tables\":[],\"collationVersionState\":{}}").isNone
#guard (outcome moveAll "{\"tables\":[],\"relationAlterState\":{}}").isNone
#guard (outcome moveAll "{\"tables\":[{\"name\":\"t\",\"columns\":[]}]}").isNone

end SQLean.Tests.UtilityNamespace
