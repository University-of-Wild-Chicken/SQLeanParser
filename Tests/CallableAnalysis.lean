import SQLean.AdvancedParser
import SQLean.InitialCatalog.CallableAnalysis

namespace SQLean.Tests.CallableAnalysis
open InitialCatalog.CallableAnalysis

private def verdict (reason sql : String) : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  let some r := check? reason stmt | return "outside"
  match r.decision.verdict with
  | .reject code _ => return code
  | .write _ => return r.decision.rule

#guard verdict "conversion.catalog" "CREATE TRANSFORM FOR smallint LANGUAGE plpgsql (FROM SQL WITH FUNCTION x)" == "42883"
#guard verdict "conversion.catalog" "CREATE TRANSFORM FOR text LANGUAGE c (FROM SQL WITH FUNCTION x)" == "42883"
#guard verdict "conversion.catalog" "CREATE CAST (smallint AS int) WITH FUNCTION pg_catalog.abs" == "42725"
#guard verdict "conversion.catalog" "CREATE CAST (smallint AS int) WITH FUNCTION abs" == "42725"
#guard verdict "conversion.catalog" "CREATE CAST (smallint AS int) WITH FUNCTION no_such_namespace.not_installed" == "3F000"
#guard verdict "conversion.catalog" "DROP TRANSFORM FOR app.hstore LANGUAGE plpython3u" == "3F000"
#guard verdict "conversion.catalog" "DROP TRANSFORM FOR numeric LANGUAGE sql" == "42704"
#guard verdict "conversion.catalog" "CREATE TRANSFORM FOR int LANGUAGE sql (FROM SQL WITH FUNCTION prsd_lextype(internal))" == "transform-register"
#guard verdict "routine_property.state" "ALTER FUNCTION abs(integer) STRICT" == "routine-properties"
#guard verdict "routine_property.state" "ALTER FUNCTION pg_catalog.abs(integer) PARALLEL SAFE" == "routine-properties"
#guard verdict "routine_property.state" "ALTER FUNCTION abs PARALLEL SAFE" == "42725"
#guard verdict "routine_drop.catalog" "DROP FUNCTION IF EXISTS missing, left" == "2BP01"
#guard verdict "handler.catalog" "CREATE ACCESS METHOD witness_1 TYPE INDEX HANDLER pg_catalog.hashhandler" == "access-method"
#guard verdict "handler.catalog" "CREATE ACCESS METHOD demo TYPE TABLE HANDLER lower" == "42883"
#guard verdict "foreign.catalog" "CREATE FOREIGN DATA WRAPPER w HANDLER pg_catalog.postgresql_fdw_validator" == "42883"
#guard verdict "callable_definition.coverage" "CREATE OPERATOR public.~ (RIGHTARG=int,FUNCTION=int4abs)" == "prefix-operator"
#guard verdict "conversion.catalog" "CREATE CAST (integer AS bigint) WITH FUNCTION lower" == "42725"
#guard verdict "conversion.catalog" "CREATE CAST (integer AS bigint) WITH FUNCTION abs(integer)" == "outside"
#guard verdict "conversion.catalog" "CREATE CAST (integer AS bigint) WITH FUNCTION public.abs" == "outside"
#guard verdict "conversion.catalog" "CREATE CAST (integer AS missing_type) WITH FUNCTION abs" == "outside"
#guard verdict "conversion.catalog" "DROP TRANSFORM IF EXISTS FOR numeric LANGUAGE sql" == "outside"
#guard verdict "conversion.catalog" "CREATE TRANSFORM FOR int LANGUAGE plpgsql (TO SQL WITH FUNCTION int4recv(internal))" == "transform-register"
#guard verdict "conversion.catalog" "CREATE TRANSFORM FOR int LANGUAGE java (FROM SQL WITH FUNCTION prsd_lextype(internal))" == "outside"
#guard verdict "routine_property.state" "ALTER FUNCTION abs(smallint) CALLED ON NULL INPUT" == "routine-properties"
#guard verdict "routine_property.state" "ALTER FUNCTION abs(bigint) PARALLEL RESTRICTED" == "routine-properties"
#guard verdict "routine_property.state" "ALTER FUNCTION abs() STRICT" == "outside"
#guard verdict "routine_property.state" "ALTER FUNCTION public.abs(integer) STRICT" == "outside"
#guard verdict "routine_property.state" "ALTER FUNCTION abs(integer) VOLATILE" == "outside"
#guard verdict "conversion.catalog" "ALTER FUNCTION abs(integer) STRICT" == "outside"
#guard verdict "routine_drop.catalog" "DROP FUNCTION IF EXISTS missing, pg_catalog.right CASCADE" == "2BP01"
#guard verdict "routine_drop.catalog" "DROP FUNCTION IF EXISTS left, abs" == "outside"
#guard verdict "routine_drop.catalog" "DROP FUNCTION IF EXISTS missing, other_missing" == "outside"
#guard verdict "handler.catalog" "CREATE ACCESS METHOD custom TYPE INDEX HANDLER ginhandler" == "access-method"
#guard verdict "handler.catalog" "CREATE ACCESS METHOD custom TYPE TABLE HANDLER hashhandler" == "outside"
#guard verdict "handler.catalog" "CREATE ACCESS METHOD heap TYPE INDEX HANDLER hashhandler" == "outside"
#guard verdict "foreign.catalog" "CREATE FOREIGN DATA WRAPPER w VALIDATOR postgresql_fdw_validator" == "outside"
#guard verdict "callable_definition.coverage" "CREATE OPERATOR public.!! (FUNCTION=pg_catalog.int2abs,RIGHTARG=smallint)" == "prefix-operator"
#guard verdict "callable_definition.coverage" "CREATE OPERATOR pg_catalog.~ (RIGHTARG=int,FUNCTION=int4abs)" == "outside"
#guard verdict "callable_definition.coverage" "CREATE OPERATOR public.~ (LEFTARG=int,FUNCTION=int4abs)" == "outside"

end SQLean.Tests.CallableAnalysis
