import SQLean.AdvancedParser
import SQLean.SuppliedCompositeCasts
import SQLean.SuppliedCursorCall
import SQLean.SuppliedExplain

namespace SQLean.Tests.SuppliedExplain
open Advanced

private def tables := r#"[{"name":"items","columns":[{"name":"x","type":"int"},{"name":"y","type":"bigint"}]}]"#
private def basic := "{\"tables\":" ++ tables ++ "}"
private def registry := r#","routineRegistry":{"searchPath":["public"],"definitions":[]}"#
private def closed := "{\"tables\":" ++ tables ++ registry ++ "}"
private def cursors (phase : String) :=
  "{\"tables\":" ++ tables ++ registry ++ ",\"cursorState\":{\"transaction\":\"" ++ phase ++
    "\",\"readOnly\":false,\"cursors\":[]}}"

private def issue (input sql : String) : Option String := do
  let .explain opts q ← (Advanced.parse sql).toOption | none
  let c ← SQLean.SuppliedExplain.check? input opts q
  return (← c.result.issue).code

private def plan (input sql : String) : Option String := do
  let .explain opts q ← (Advanced.parse sql).toOption | none
  let c ← SQLean.SuppliedExplain.check? input opts q
  let [col] ← c.output | none
  return col.type.name

#guard plan basic "EXPLAIN (COSTS OFF) SELECT * FROM items i, LATERAL (VALUES(i.*::items)) s" == some "text"
#guard plan closed "EXPLAIN (FORMAT JSON) SELECT * FROM items i, LATERAL (VALUES(i.*::items)) s" == some "json"
#guard plan basic "EXPLAIN ANALYZE SELECT * FROM items i, LATERAL (VALUES(i.*::items)) s" == none
#guard issue closed "EXPLAIN SELECT missing(x) FROM items" == some "postgresql.42883"
#guard issue basic "EXPLAIN SELECT missing(x) FROM items" == none
#guard issue closed "EXPLAIN SELECT * FROM items i LEFT JOIN missing(1) f ON true" == some "postgresql.42883"
#guard issue closed "EXPLAIN SELECT * FROM items i FULL JOIN missing(i.x) f ON true" == some "postgresql.42P10"

private def mixed (sql : String) : Option (List Name) := do
  let q ← (parseQuery sql).toOption
  let c ← SuppliedInformation.check? basic q
  return c.fields.map (·.name)

#guard mixed "SELECT table_catalog, table_name FROM items i LEFT JOIN information_schema.column_udt_usage ON NULL" ==
  some ["table_catalog","table_name"]
#guard mixed "SELECT v.table_name FROM items i CROSS JOIN information_schema.column_udt_usage v" == some ["table_name"]
#guard mixed "SELECT table_name FROM items i(table_name) LEFT JOIN information_schema.column_udt_usage ON NULL" == none
#guard mixed "SELECT v.table_name FROM items v CROSS JOIN information_schema.column_udt_usage v" == none

private def cursor (input sql : String) : Option String := do
  let .cursor (.declare decl) ← (Advanced.parse sql).toOption | none
  let cert ← SuppliedCursorCall.check? input decl
  return cert.missing.input.site.name

private def limited := "DECLARE c CURSOR FOR SELECT * FROM items LIMIT my_limit(2)"
#guard cursor (cursors "active") limited == some "my_limit"
#guard cursor (cursors "idle") limited == some "my_limit"
#guard cursor (cursors "failed") limited == none
#guard cursor closed limited == none
#guard cursor (cursors "active") "DECLARE c CURSOR FOR SELECT * FROM items LIMIT abs(2)" == none
#guard cursor (cursors "active") "DECLARE c CURSOR FOR SELECT * FROM items LIMIT my_limit(x)" == none

end SQLean.Tests.SuppliedExplain
