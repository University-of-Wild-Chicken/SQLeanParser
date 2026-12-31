import SQLean.AdvancedParser
import SQLean.SuppliedJoinScopes
import SQLean.SuppliedRelationInputs
import SQLean.SuppliedGroupedInto
import SQLean.SuppliedCompositeScopes
import SQLean.SuppliedNestedScopes
import SQLean.SuppliedRowAggregates

namespace SQLean.Tests.SuppliedJoinScopes
open Advanced

private def tables := r#"[{"name":"items","columns":[{"name":"x","type":"int"},{"name":"y","type":"bigint"}]}]"#
private def schema := "{\"tables\":" ++ tables ++ "}"
private def closed := "{\"tables\":" ++ tables ++
  r#","routineRegistry":{"searchPath":["public"],"definitions":[]}}"#

private def issue (sql : String) : Option String := do
  let q ← (parseQuery sql).toOption
  let cert ← SQLean.SuppliedJoinScopes.check? schema q
  return (← cert.issue).code

#guard issue "SELECT * FROM items a CROSS JOIN (items a CROSS JOIN LATERAL (SELECT a.x) s)" ==
  some "postgresql.42P09"
#guard issue "SELECT * FROM items a CROSS JOIN (items b CROSS JOIN LATERAL (SELECT a.x) s)" == none
#guard issue "SELECT 1 FROM items a, LATERAL (SELECT max(a.x) FROM items b) s" == some "postgresql.42803"
#guard issue "SELECT 1 FROM items a, LATERAL (SELECT max(a.x) FROM items a) s" == none
#guard issue "SELECT 1 FROM items a, LATERAL (SELECT min(a.z) FROM items b) s" == none

private def missing (input sql : String) : Option String := do
  let q ← (parseQuery sql).toOption
  let cert ← SuppliedRelationInputs.check? input q
  return cert.miss.need.relation

#guard missing closed "SELECT x, nextval('stock_ids') FROM items" == some "stock_ids"
#guard missing closed "SELECT x FROM items WHERE x < 2+currval('public.ids')" == some "ids"
#guard missing schema "SELECT x, nextval('stock_ids') FROM items" == none
#guard missing closed "SELECT x, nextval('items') FROM items" == none
#guard missing closed "SELECT x, nextval('pg_class') FROM items" == none
#guard missing closed "SELECT x, nextval('42') FROM items" == none
#guard missing closed "SELECT x, nextval('Missing') FROM items" == none

private def lateral (sql : String) : Option (List String) := do
  let ts ← (decodeCatalogJson schema).toOption
  let q ← (parseQuery sql).toOption
  let c ← LateralContract.checkIn ts q
  return c.val.map (·.name)

#guard lateral "SELECT * FROM items a, LATERAL (SELECT least(a.x, a.y) AS m) s" ==
  some ["x","y","m"]
#guard lateral "SELECT * FROM items a, LATERAL (SELECT greatest(a.x,b.y) AS m) s" == none

private def groupedInto (sql : String) : Option String := do
  let words := r#"{"tables":[{"name":"items","columns":[{"name":"x","type":"int"},{"name":"y","type":"text"}]}]}"#
  let ts ← (decodeCatalogJson words).toOption
  let .selectInto t q ← (Advanced.parse sql).toOption | none
  let ns := ViewDefinitionContract.defaultNamespace ts [] "pg_temp"
  let c ← SuppliedGroupedInto.check? ts ns {} t q
  let [col] := c.fields | none
  return col.name

#guard groupedInto "SELECT length(y) AS w INTO widths FROM items GROUP BY length(y)" == some "w"
#guard groupedInto "SELECT length(y) AS w INTO items FROM items GROUP BY length(y)" == none
#guard groupedInto "SELECT length(y) AS w INTO widths FROM items GROUP BY x" == none

private def checked (sql : String) (check : Advanced.Query → Bool) : Bool :=
  (parseQuery sql).toOption.any check

#guard checked "SELECT * FROM (items a JOIN items b ON a.x=b.x) j(p,q,r,s), LATERAL (SELECT j.p) t" fun q =>
  (SuppliedCompositeScopes.check? schema q).isSome
#guard checked "SELECT * FROM (items a JOIN items b ON a.x=b.x) j, LATERAL (SELECT a.x) t" fun q =>
  (SuppliedCompositeScopes.check? schema q).isNone
#guard checked "SELECT * FROM items i, LATERAL (VALUES (i.*::items)) a" fun q =>
  (SuppliedCompositeScopes.check? schema q).isSome
#guard checked "SELECT a.x FROM items a WHERE a.x = ANY (SELECT b.x FROM items b WHERE b.y>a.y)" fun q =>
  (SuppliedNestedScopes.check? schema q).isSome
#guard checked "SELECT p.x, count(q.*) AS n FROM items p LEFT JOIN items q ON p.x=q.x GROUP BY p.x ORDER BY 1" fun q =>
  (SuppliedRowAggregates.check? schema q).isSome

end SQLean.Tests.SuppliedJoinScopes
