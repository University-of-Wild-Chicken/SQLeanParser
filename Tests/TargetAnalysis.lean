import SQLean.InitialCatalog.TargetAnalysis

namespace SQLean.Tests.TargetAnalysis
open InitialCatalog.TargetAnalysis

private def verdict (reason sql : String) : String := Id.run do
  let .ok s := Advanced.parse sql | return "parse"
  let some c := check? reason s | return "outside"
  return c.answer.state.getD (if c.answer.unchanged then "skip" else "install")

private def projected (schema code sql : String) : Bool := Id.run do
  let .ok s := Advanced.parse sql | return false
  return (project? schema code s).isSome

#guard verdict "object_drop.catalog" "DROP INDEX IF EXISTS pg_temp.idx" == "skip"
#guard verdict "object_drop.catalog" "DROP INDEX pg_temp.idx" == "3F000"
#guard verdict "object_drop.catalog" "DROP INDEX IF EXISTS other.pg_temp.idx" == "0A000"
#guard verdict "object_drop.catalog" "DROP INDEX IF EXISTS pg_class_oid_index" == "outside"
#guard verdict "object_drop.catalog" "DROP INDEX CONCURRENTLY IF EXISTS x.idx CASCADE" == "outside"
#guard verdict "object_drop.catalog" "DROP TABLE IF EXISTS pg_temp_7.x" == "outside"
#guard verdict "object_drop.catalog" "DROP INDEX x, y" == "outside"
#guard verdict "view_namespace" "DROP VIEW IF EXISTS pg_temp.v" == "skip"
#guard verdict "comment.catalog" "COMMENT ON TABLE pg_temp.x IS NULL" == "3F000"
#guard verdict "object_address.catalog" "COMMENT ON RULE r ON postgres.public.t IS NULL" == "42P01"
#guard verdict "acl.state" "GRANT SELECT ON pg_temp.a TO missing" == "3F000"
#guard verdict "acl.state" "GRANT ALL ON postgres.public.a TO missing" == "42P01"
#guard verdict "acl.state" "GRANT SELECT ON other.public.a TO PUBLIC" == "0A000"
#guard verdict "acl.state" "GRANT SELECT ON information_schema.columns TO PUBLIC" == "outside"
#guard verdict "acl.state" "GRANT SELECT ON pg_catalog.pg_class TO PUBLIC" == "outside"
#guard verdict "acl.state" "GRANT SELECT ON x TO PUBLIC WITH GRANT OPTION" == "outside"
#guard verdict "cursor_environment" "DECLARE c CURSOR FOR SELECT * FROM pg_temp.src" == "42P01"
#guard verdict "cursor_environment" "DECLARE c CURSOR FOR SELECT missing" == "42703"
#guard verdict "cursor_environment" "DECLARE c CURSOR FOR SELECT 1 UNION ALL SELECT x FROM t" == "42P01"
#guard verdict "cursor_environment" "DECLARE c CURSOR FOR SELECT y UNION ALL SELECT x FROM t" == "outside"
#guard verdict "cursor_environment" "DECLARE c CURSOR FOR SELECT * FROM pg_catalog.pg_type" == "outside"
#guard verdict "with_recursive_dependency"
  "WITH RECURSIVE d AS (DELETE FROM x USING a), a AS (SELECT 1) SELECT 1" == "42P01"
#guard verdict "with_recursive_dependency"
  "WITH RECURSIVE d AS (DELETE FROM d USING a), a AS (SELECT 1) SELECT 1" == "outside"
#guard verdict "rule.catalog" "CREATE RULE r AS ON DELETE TO pg_settings DO INSTEAD NOTHING" == "install"
#guard verdict "rule.catalog" "CREATE RULE r AS ON DELETE TO public.pg_settings DO INSTEAD NOTHING" == "42P01"
#guard verdict "foreign_table.catalog" "CREATE FOREIGN TABLE x (i int COLLATE \"C\") SERVER s" == "42804"
#guard verdict "foreign_table.catalog" "CREATE FOREIGN TABLE x (v varchar(0)) SERVER s" == "22023"
#guard verdict "foreign_table.catalog" "CREATE FOREIGN TABLE x (v varchar(5)) SERVER s" == "42704"
#guard verdict "foreign_table.catalog" "CREATE FOREIGN TABLE x (v varchar(5), v int) SERVER s" == "outside"

#guard projected "{\"tables\":[]}" "object_drop.catalog" "DROP TYPE IF EXISTS pg_temp.absent"
#guard !(projected "{\"tables\":[],\"rawModeVariables\":[\"v\"]}" "object_drop.catalog" "DROP TYPE IF EXISTS pg_temp.absent")
#guard !(projected "{\"tables\":[]}" "acl.state" "DROP TYPE IF EXISTS pg_temp.absent")
#guard !(projected "{\"tables\":[]}" "function_signature" "CREATE VIEW v AS SELECT app.f()")

end SQLean.Tests.TargetAnalysis
