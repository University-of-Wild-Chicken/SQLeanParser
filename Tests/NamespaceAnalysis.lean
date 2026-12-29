import SQLean.InitialCatalog.NamespaceAnalysis
import SQLean.AdvancedParser

namespace SQLean.Tests.NamespaceAnalysis
open InitialCatalog.NamespaceAnalysis

private def inspect (reason sql : String) : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  let some r := check? reason stmt | return "outside"
  if let some d := r.issue then return (d.code.dropPrefix "postgresql.").toString
  let .ok changes := r.json.getObjVal? "changes" >>= Lean.Json.getArr? | return "bad changes"
  if !changes.isEmpty then
    let ids := changes.toList.map fun x => (x.getObjValAs? Nat "oid").toOption.getD 0
    return toString ids
  return (r.json.getObjValAs? String "rule").toOption.getD "bad rule"

private def rename := inspect "rename.catalog"
private def move := inspect "schema_move.catalog"
private def mapping := inspect "textsearch.catalog"
private def domain := inspect "type_definition.catalog"
private def enumType := inspect "type_catalog_missing"

#guard rename "ALTER TYPE pg_catalog.int4 RENAME TO int_orig" == "[23, 1007]"
#guard rename "ALTER TYPE int8 RENAME TO large_int" == "[20, 1016]"
#guard rename "ALTER FUNCTION abs(int) RENAME TO alias_abs" == "[1397]"
#guard rename "ALTER FUNCTION pg_catalog.abs(int8) RENAME TO abs64" == "[1396]"
#guard rename "ALTER LANGUAGE c RENAME TO sql" == "42710"
#guard rename "ALTER LANGUAGE sql RENAME TO orig_sql" == "[14]"
#guard rename "ALTER SCHEMA public RENAME TO app" == "[2200]"
#guard rename "ALTER SCHEMA x RENAME TO pg_hidden" == "3F000"
#guard rename "ALTER INDEX IF EXISTS pg_type_oid_index RENAME TO other" == "42501"
#guard move "ALTER AGGREGATE missing.fresh(missing) SET SCHEMA missing" == "42704"
#guard move "ALTER EXTENSION not_installed SET SCHEMA pg_temp" == "42704"
#guard move "ALTER TYPE _int4 SET SCHEMA pg_temp" == "42809"
#guard mapping "ALTER TEXT SEARCH CONFIGURATION english ADD MAPPING FOR tag WITH app.custom" == "3F000"
#guard domain "CREATE DOMAIN public.\"void\" AS integer" == "create-domain"
#guard enumType "CREATE TYPE pg_temp.int8 AS ENUM ('shadow')" == "create-enum"
#guard enumType "CREATE TYPE pg_temp.colors AS ENUM ('a','b')" == "create-enum"

-- A partial projection cannot displace an occupied array or function name.
#guard rename "ALTER TYPE pg_catalog.int4 RENAME TO int8" == "outside"
#guard rename "ALTER TYPE public.int4 RENAME TO x" == "outside"
#guard rename "ALTER FUNCTION abs(int) RENAME TO round" == "outside"
#guard rename "ALTER FUNCTION abs(text) RENAME TO x" == "outside"
#guard rename "ALTER INDEX IF EXISTS public.pg_type_oid_index RENAME TO x" == "outside"
#guard rename "ALTER SCHEMA public RENAME TO pg_private" == "outside"
#guard move "ALTER TYPE _fake SET SCHEMA pg_temp" == "outside"
#guard move "ALTER EXTENSION plpgsql SET SCHEMA pg_temp" == "outside"
#guard mapping "ALTER TEXT SEARCH CONFIGURATION english ADD MAPPING FOR bogus WITH app.custom" == "outside"
#guard mapping "ALTER TEXT SEARCH CONFIGURATION english ADD MAPPING FOR tag WITH simple" == "outside"
#guard domain "CREATE DOMAIN pg_catalog.\"void\" AS integer" == "outside"
#guard enumType "CREATE TYPE pg_temp.bad AS ENUM ('x','x')" == "outside"
#guard enumType "CREATE TYPE public.colors AS ENUM ('a','b')" == "outside"
#guard rename "ALTER TYPE _int4 SET SCHEMA pg_temp" == "outside"

end SQLean.Tests.NamespaceAnalysis
