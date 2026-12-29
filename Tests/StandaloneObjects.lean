import SQLean.InitialCatalog.StandaloneObjects
import SQLean.AdvancedParser

namespace SQLean.Tests.StandaloneObjects
open InitialCatalog.StandaloneObjects

private def compact := "{\"tables\":[]}"

private def inspect (reason sql : String) (schema : String := compact) : Option String := do
  let s ← (Advanced.parse sql).toOption
  let c ← check? schema reason s
  return c.issue.getD (if c.unchanged then "unchanged" else c.rule)

private def grantRole := "ALTER TYPE pg_catalog.text OWNER TO pg_read_all_data"
private def relation := "DROP INDEX CONCURRENTLY IF EXISTS pg_type_oid_index"
private def casting := "CREATE CAST (date AS uuid) WITH INOUT AS ASSIGNMENT"

#guard inspect "object_owner.catalog" grantRole == some "type-and-array-owner"
#guard inspect "object_owner.catalog" (grantRole.replace "pg_read_all_data" "CURRENT_ROLE") == some "unchanged"
#guard inspect "object_owner.catalog" "ALTER SCHEMA public OWNER TO pg_database_owner" == some "unchanged"
#guard inspect "object_owner.catalog" "ALTER SCHEMA public OWNER TO SESSION_USER" == some "owner"
#guard inspect "object_owner.catalog" "ALTER LANGUAGE plpgsql OWNER TO pg_monitor" == some "owner"
#guard (inspect "object_owner.catalog" "ALTER LANGUAGE plpgsql OWNER TO CURRENT_USER").isNone
#guard inspect "object_drop.catalog" relation == some "42501"
#guard inspect "object_drop.catalog" (relation.replace "pg_type_oid_index" "pg_type") == some "42809"
#guard (inspect "object_drop.catalog" (relation ++ " CASCADE")).isNone
#guard inspect "object_drop.catalog" "DROP COLLATION pg_catalog.\"POSIX\"" == some "2BP01"
#guard inspect "object_drop.catalog" "DROP COLLATION pg_catalog.\"fr-x-icu\"" == some "drop-collation"
#guard inspect "object_drop.catalog" "DROP EXTENSION IF EXISTS plpgsql CASCADE" == some "drop-extension"
#guard inspect "object_drop.catalog" "DROP CONVERSION iso_8859_1_to_utf8,missing" == some "42704"
#guard inspect "object_drop.catalog" "DROP CONVERSION IF EXISTS iso_8859_1_to_utf8,missing" == some "2BP01"

#guard inspect "call_environment" "DROP FUNCTION testschema.foo()" == some "3F000"
#guard inspect "routine_drop.catalog" "DROP FUNCTION count" == some "42725"
#guard inspect "routine_drop.catalog" "DROP FUNCTION IF EXISTS absent(), now()" == some "2BP01"
#guard inspect "call_environment" "CALL arbitrary_absent($1::integer)" == some "42883"
#guard (inspect "call_environment" "CALL arbitrary_absent($2::integer)").isNone

#guard inspect "comment.catalog" "COMMENT ON TABLESPACE pg_default IS NULL" == some "unchanged"
#guard inspect "comment.catalog" "COMMENT ON DATABASE postgres IS 'example'" == some "shared-comment"
#guard inspect "conversion.catalog" casting == some "cast"
#guard inspect "conversion.catalog" "DROP TRANSFORM IF EXISTS FOR int4 LANGUAGE plpgsql" == some "unchanged"
#guard (inspect "conversion.catalog" "DROP TRANSFORM IF EXISTS FOR int4 LANGUAGE missing_lang").isNone
#guard inspect "event_trigger.catalog" "CREATE EVENT TRIGGER t ON sql_drop EXECUTE FUNCTION version()" ==
  some "42P17"
#guard inspect "handler.catalog" "CREATE LANGUAGE example HANDLER version VALIDATOR missing" == some "42809"
#guard inspect "handler.catalog" "CREATE CONVERSION conv FOR 'utf8' TO 'latin1' FROM utf8_to_iso8859_1" ==
  some "registration"
#guard inspect "statistics.catalog" "CREATE STATISTICS st ON oid,relkind FROM pg_class" == some "42501"

#guard (inspect "handler.catalog" casting).isNone
#guard (inspect "conversion.catalog" casting "{\"tables\":[],\"conversionState\":{}}").isNone
#guard (inspect "object_owner.catalog" grantRole "{\"tables\":[{\"name\":\"t\",\"columns\":[]}]}").isNone
#guard (inspect "object_drop.catalog" relation "{\"tables\":[],\"objectDropState\":{}}").isNone

end SQLean.Tests.StandaloneObjects
