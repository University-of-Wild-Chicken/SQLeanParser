import SQLean.AdvancedParser
import SQLean.SetReturningContract.Checker
import SQLean.SuppliedAbsentCall
import SQLean.SuppliedDefinitionCalls
import SQLean.SuppliedAggregateView
import SQLean.SuppliedAggregateLevels
import SQLean.SuppliedGroupExpressions
import SQLean.SuppliedWindowExpressions

namespace SQLean.Tests.SuppliedRelation
open Advanced

private def tables := r#"[{"name":"src","columns":[{"name":"x","type":"int"},{"name":"y","type":"bigint"}]}]"#
private def schema := "{\"tables\":" ++ tables ++ "}"
private def emptyPath := "{\"tables\":" ++ tables ++
  r#","routineRegistry":{"searchPath":["public"],"definitions":[]}}"#

private def query (sql : String) := (parseQuery sql).toOption

private def relation (sql : String) : Option (List Name × Option String) := do
  let c ← SQLean.SuppliedRelation.check? schema (← query sql)
  return (c.columns.map (·.name), c.issue.map (·.code))

private def missing (input sql : String) :=
  (query sql).any fun q => (SuppliedAbsentCall.check? input q).isSome

#guard relation "SELECT row_to_json(j) FROM src j(a,b)" == some (["row_to_json"],none)
#guard relation "SELECT row_to_json(j) FROM src j(j,b)" == none
#guard relation "SELECT * FROM src j WHERE j IN (ROW(1,2))" == some (["x","y"],none)
#guard relation "SELECT * FROM src j WHERE j IN (ROW(1,2)::src,'(3,4)')" == some (["x","y"],none)
#guard relation "SELECT * FROM src j WHERE j IN ('(3,4)')" == none
#guard relation "SELECT * FROM src j WHERE j IN (ROW(1,2),'(3,4)')" == none
#guard relation "SELECT * FROM src j WHERE j IN (ROW(1,2)::src,'(3,bad)')" == none
#guard relation "SELECT * FROM src a RIGHT JOIN LATERAL generate_series(0,a.x) g ON true" ==
  some ([], some "postgresql.42P10")

#guard missing emptyPath "SELECT absent_fn(x) FROM src"
#guard !missing schema "SELECT absent_fn(x) FROM src"
#guard !missing emptyPath "SELECT absent_fn(bad) FROM src"
#guard !missing emptyPath "SELECT sqrt(x) FROM src"
#guard !missing emptyPath "SELECT x(t) FROM src t"
#guard !missing emptyPath "SELECT xmin(t) FROM src t"
#guard !missing emptyPath "SELECT _src('{}')"
#guard !missing emptyPath "SELECT absent_fn(x => 1, x => 2)"
#guard (SuppliedAbsentCall.tablesOnly? emptyPath).isSome
#guard (SuppliedAbsentCall.tablesOnly? schema).isNone

private def names (sql : String) (series := false) : Option (List Name) := do
  let ts ← (decodeCatalogJson schema).toOption
  let q ← query sql
  if series then
    let c ← (SetReturningContract.check 1024 .basicV37 ts [] q).toOption
    return c.output.map (·.name)
  let c ← (SelectContract.checkQuery .basicV37 ts [] q).toOption
  return c.output.map (·.name)

#guard names "SELECT * FROM (src a JOIN src b USING(x)) j(key,u)" == some ["key","u","y"]
#guard names "SELECT a.x FROM (src a JOIN src b USING(x)) j" == none
#guard names "SELECT * FROM (src a JOIN src b USING(x)) j(key,u,v,w)" == none
#guard names "SELECT y, generate_series(1,3) g FROM src ORDER BY x LIMIT 4" true == some ["y","g"]
#guard names "SELECT generate_series(1,3) FROM src ORDER BY z" true == none

#guard (query "SELECT max(min(x)) FROM src").any fun q =>
  (SuppliedAggregateLevels.check? schema q).any fun c => c.issue.map (·.code) == some "postgresql.42803"
#guard (query "SELECT x, grouping(x) FROM src GROUP BY CUBE(x)").any fun q =>
  (SuppliedGroupExpressions.check? schema q).any fun c => c.columns.map (·.name) == ["x","grouping"]
#guard (query "SELECT x, sum(sum(y)) OVER w FROM src GROUP BY x WINDOW w AS (ORDER BY x)").any fun q =>
  (SuppliedWindowExpressions.check? schema q).any fun c => c.columns.map (·.name) == ["x","sum"]

private def refusal (input sql : String) : Option (String × Name) := do
  let r ← SuppliedDefinitionCalls.parsePostgreSQL? input sql
  return (r.failure.stage,r.failure.name)

private def wrapper (expr : String) :=
  "CREATE FUNCTION project_row(t src) RETURNS TABLE(v int8) AS $$SELECT " ++ expr ++ "$$ LANGUAGE sql IMMUTABLE"

#guard refusal emptyPath (wrapper "absent_fn(t)") == some ("sql-body","absent_fn")
#guard refusal emptyPath (wrapper "absent_fn(t) OFFSET 0") == some ("sql-body","absent_fn")
#guard refusal emptyPath (wrapper "absent_fn($1)") == some ("sql-body","absent_fn")
#guard (refusal schema (wrapper "absent_fn(t)")).isNone
#guard (refusal emptyPath (wrapper "project_row(t)")).isNone
#guard (refusal emptyPath (wrapper "x(t)")).isNone
#guard (refusal emptyPath (wrapper "ctid(t)")).isNone
#guard (refusal emptyPath (wrapper "pg_column_size(t)")).isNone
#guard (refusal emptyPath (wrapper "absent_fn(z)")).isNone
#guard (refusal emptyPath (wrapper "absent_fn(t) FROM src")).isNone
#guard (refusal emptyPath (wrapper "absent_fn($2)")).isNone

private def namedView (targets : String) := "CREATE VIEW shown AS SELECT " ++ targets ++ " FROM src"
#guard refusal emptyPath (namedView "x, absent_fn(y, flag := x>y)") == some ("view-definition","absent_fn")
#guard refusal emptyPath (namedView "absent_fn(x), z") == some ("view-definition","absent_fn")
#guard (refusal emptyPath (namedView "z, absent_fn(x)")).isNone
#guard (refusal emptyPath (namedView "absent_fn(y, flag := x>z)")).isNone
#guard (refusal schema (namedView "absent_fn(x)")).isNone
#guard (refusal emptyPath "CREATE VIEW src AS SELECT absent_fn(x) FROM src").isNone

private def shadow := emptyPath.replace "src" "pg_class_oid_index"

#guard (SuppliedDefinitionCalls.parsePostgreSQL? shadow
  "CREATE VIEW shown AS SELECT absent_fn(x) FROM pg_class_oid_index").any fun c =>
    c.failure.isIndex && c.failure.name == "pg_class_oid_index"
#guard (refusal shadow "CREATE VIEW shown AS SELECT absent_fn(x) FROM public.pg_class_oid_index").isNone
#guard (refusal (emptyPath.replace "src" "pg_class")
  "CREATE VIEW shown AS SELECT absent_fn(x) FROM pg_class").isNone
#guard (refusal (emptyPath.replace r#""columns""# r#""kind":"index","columns""#)
  (wrapper "absent_fn(t)")).isNone
#guard (refusal (emptyPath.replace r#""definitions""# r#""extra":true,"definitions""#)
  (namedView "absent_fn(x)")).isNone

private def aggregateView (input sql : String) : Option (List (Name × Bool)) := do
  let c ← SuppliedAggregateView.parsePostgreSQL? input sql
  return c.proof.columns.map fun o => (o.name,o.type.nullable)

#guard aggregateView schema "CREATE VIEW totals(k,n) AS SELECT x, count(y) FROM src GROUP BY x" ==
  some [("k",true),("n",true)]
#guard aggregateView emptyPath "CREATE VIEW totals AS SELECT x, count(*) AS n FROM src GROUP BY x" ==
  some [("x",true),("n",true)]
#guard (aggregateView schema "CREATE VIEW src AS SELECT count(*) FROM src").isNone
#guard (aggregateView schema "CREATE VIEW counts(a,a) AS SELECT x, count(*) FROM src GROUP BY x").isNone
#guard (aggregateView schema "CREATE VIEW counts AS SELECT y, count(*) FROM src GROUP BY x").isNone

end SQLean.Tests.SuppliedRelation
