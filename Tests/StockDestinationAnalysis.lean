import SQLean.InitialCatalog.StockDestinationAnalysis
import SQLean.AdvancedParser

namespace SQLean.Tests.StockDestinationAnalysis
open InitialCatalog.StockDestinationAnalysis

private def inspect (sql : String) (reason := "materialization.catalog") : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  let some r := check? reason stmt | return "outside"
  if let some d := r.issue then return d.code
  let .ok t := r.json.getObjVal? "destination" | return "no descriptor"
  let .ok attrs := t.getObjVal? "fields" >>= Lean.Json.getArr? | return "no fields"
  let names := attrs.toList.map fun a => (a.getObjValAs? String "name").toOption.getD "?"
  let rule := (r.json.getObjValAs? String "rule").toOption.getD "?"
  let rows := (r.json.getObjValAs? Nat "sourceRows").toOption.map toString |>.getD "*"
  return s!"{rule} {rows} {names} {r.columns.length} {r.unchanged}"

#guard inspect "CREATE TABLE d AS WITH tmp AS (SELECT 1 AS i) SELECT * FROM tmp" ==
  "cte 1 [i] 0 false"
#guard inspect "CREATE TABLE public.r AS WITH u AS (SELECT 3 AS v WHERE false) SELECT * FROM u" ==
  "cte 0 [v] 0 false"
#guard inspect "CREATE TABLE q AS SELECT 7 AS x WHERE false" == "literal 0 [x] 0 false"
#guard inspect "CREATE TABLE d AS SELECT * FROM pg_temp.src" == "postgresql.42P01"
#guard inspect "CREATE TABLE d AS SELECT * FROM pg_description" ==
  "catalog * [objoid, classoid, objsubid, description] 0 false"
#guard inspect "EXPLAIN CREATE TABLE public.d AS SELECT oid FROM pg_catalog.pg_class"
  "explain.creation_namespace" == "catalog * [oid] 1 true"
#guard inspect "EXPLAIN ANALYZE CREATE TABLE public.d AS SELECT FROM pg_catalog.pg_class" ==
  "catalog * [] 1 false"
#guard inspect "CREATE TABLE r AS SELECT oid AS i, typrelid FROM pg_type" ==
  "catalog * [i, typrelid] 0 false"

#guard inspect "CREATE TABLE r AS SELECT oid, oid FROM pg_class" == "outside"
#guard inspect "CREATE TABLE r AS SELECT oid AS ctid FROM pg_class" == "outside"
#guard inspect "CREATE TABLE r AS SELECT oid FROM public.pg_class" == "outside"
#guard inspect "CREATE TABLE r AS SELECT oid FROM pg_class LIMIT 1" == "outside"
#guard inspect "CREATE TABLE r AS SELECT * FROM pg_roles" == "outside"
#guard inspect "CREATE TABLE r AS SELECT 2147483648 AS i WHERE false" == "outside"
#guard inspect "CREATE TABLE r AS WITH u AS (SELECT 1 AS i) SELECT * FROM v" == "outside"
#guard inspect "CREATE TABLE r AS WITH u(v) AS (SELECT 1 AS i) SELECT * FROM u" == "outside"
#guard inspect "CREATE TABLE other.r AS SELECT 1 AS i WHERE true" == "outside"
#guard inspect "CREATE TABLE r AS SELECT 1 AS i WHERE true" "explain.creation_namespace" == "outside"
#guard inspect "EXPLAIN (ANALYZE, FORMAT JSON) CREATE TABLE public.r AS SELECT FROM pg_class" == "outside"

end SQLean.Tests.StockDestinationAnalysis
