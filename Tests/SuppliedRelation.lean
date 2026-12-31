import SQLean.AdvancedParser
import SQLean.SetReturningContract.Checker
import SQLean.SuppliedAbsentCall
import SQLean.SuppliedDefinitionCalls
import SQLean.SuppliedAggregateView
import SQLean.SuppliedCompositeView
import SQLean.SuppliedTableAs
import SQLean.SuppliedParallelWorkers
import SQLean.SuppliedUtilityFunction
import SQLean.SuppliedProcedureRow
import SQLean.SuppliedInlinePopulation
import SQLean.SuppliedTempAggregateView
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

private def lateral := " AS SELECT * FROM src r, LATERAL (VALUES (r)) v"
private def member := " AS SELECT * FROM src r WHERE r IN (VALUES (r))"

#guard (SuppliedCompositeView.parsePostgreSQL? schema ("CREATE VIEW rows_v(a,b,whole)" ++ lateral)).any fun c =>
  (c.proof.output[2]? matches some (.composite "public" "src" "column1" false)) &&
  (c.proof.columns[2]? matches some (.composite "public" "src" "whole" true))
#guard (SuppliedCompositeView.parsePostgreSQL? emptyPath ("CREATE VIEW rows_v" ++ member)).any fun c =>
  c.proof.issue.isNone && c.proof.columns.length == 2 && c.proof.after == [⟨"public","rows_v"⟩]
#guard (SuppliedCompositeView.parsePostgreSQL? schema
  "CREATE VIEW rows_v AS SELECT * FROM src r, LATERAL (VALUES(r.*)) v").any fun c =>
  c.proof.columns.length == 4 && (c.proof.columns[3]? matches some (.regular ⟨"column2",_,_⟩))
#guard (SuppliedCompositeView.parsePostgreSQL? schema
  "CREATE VIEW rows_v AS SELECT * FROM src x, LATERAL (VALUES(x)) v").any fun c =>
  c.proof.columns[2]? matches some (.regular ⟨"column1",⟨.int32,true⟩,_⟩)
#guard (SuppliedCompositeView.parsePostgreSQL? schema ("CREATE VIEW rows_v(a,b,a)" ++ lateral)).any fun c =>
  c.proof.after.isEmpty && c.proof.columns.isEmpty && c.proof.issue.any (·.code == "postgresql.42701")
#guard (SuppliedCompositeView.parsePostgreSQL? schema ("CREATE VIEW rows_v(a,b,c)" ++ member)).any fun c =>
  c.proof.after.isEmpty && c.proof.issue.any (·.code == "postgresql.42601")
#guard (SuppliedCompositeView.parsePostgreSQL? schema ("CREATE VIEW src" ++ lateral)).isNone
#guard (SuppliedCompositeView.parsePostgreSQL? schema
  "CREATE VIEW rows_v AS SELECT * FROM src r WHERE r IN (VALUES (r.x))").isNone
#guard (SuppliedCompositeView.parsePostgreSQL? schema
  "CREATE VIEW rows_v AS SELECT * FROM src r, (VALUES (r)) v").isNone
#guard (SuppliedCompositeView.parsePostgreSQL? (schema.replace "src" "pg_class")
  ("CREATE VIEW rows_v" ++ lateral.replace "src" "pg_class")).isNone

private def temporary := "CREATE OR REPLACE TEMP VIEW v AS SELECT 2+2+4+(SELECT max(x) FROM src) AS f1"
private def priorView := "{\"tables\":" ++ tables ++
  r#","viewDefinitions":{"temporarySchema":"pg_temp_4","canCreateTemporary":true,"views":[{"schema":"pg_temp_4","name":"v","owned":true,"columns":[{"name":"f1","type":"integer","collation":null}]}]}}"#

#guard (SuppliedTempAggregateView.parsePostgreSQL? schema temporary).any fun c =>
  !c.proof.replaced && c.proof.columns == [⟨"f1",⟨.int32,true⟩,none⟩]
#guard (SuppliedTempAggregateView.parsePostgreSQL? priorView temporary).any fun c =>
  c.proof.replaced && c.proof.id == ("pg_temp_4","v")
#guard (SuppliedTempAggregateView.parsePostgreSQL? (priorView.replace "integer" "bigint") temporary).isNone
#guard (SuppliedTempAggregateView.parsePostgreSQL? (priorView.replace "true" "false") temporary).isNone
#guard (SuppliedTempAggregateView.parsePostgreSQL? schema (temporary.replace "max(x)" "max(z)")).isNone

private def tableAs (input sql : String) : Option SuppliedTableAs.Result := do
  return (← SuppliedTableAs.parsePostgreSQL? input sql).proof.result

private def createdAs (input sql : String) : Option (Option Name × List (Name × String × Bool)) := do
  let .created _ t ← tableAs input sql | none
  return (t.schema,t.columns.map fun c => (c.name,c.type.toSql,c.nullable == some true))

private def copyRows := "CREATE TEMP TABLE r AS SELECT * FROM src ORDER BY 2 LIMIT 2"
private def tempSchema := "{\"tables\":" ++ tables ++
  r#","viewDefinitions":{"temporarySchema":"pg_temp_5","canCreateTemporary":true,"views":[]}}"#

#guard createdAs schema copyRows == some (some "pg_temp",[("x","INTEGER",true),("y","BIGINT",true)])
#guard createdAs tempSchema copyRows == some (some "pg_temp_5",[("x","INTEGER",true),("y","BIGINT",true)])
#guard tableAs (tempSchema.replace "true" "false") copyRows matches some (.rejected "42501")
#guard createdAs emptyPath "CREATE TABLE public.t(a) AS SELECT * FROM src WITH NO DATA" ==
  some (some "public",[("a","INTEGER",true),("y","BIGINT",true)])
#guard createdAs schema "CREATE TABLE p AS SELECT point(t.x,t.y) AS pos FROM public.src t" ==
  some (some "public",[("pos","\"pg_catalog\".\"point\"",true)])
#guard createdAs schema "CREATE TABLE p AS SELECT pg_catalog.point(x,x) FROM src" ==
  some (some "public",[("point","\"pg_catalog\".\"point\"",true)])
#guard (tableAs (schema.replace "bigint" "text") "CREATE TABLE p AS SELECT point(x,y) FROM src").isNone
#guard createdAs schema "CREATE MATERIALIZED VIEW v AS SELECT count(*) AS n FROM src" ==
  some (some "public",[("n","BIGINT",true)])
#guard tableAs emptyPath "CREATE TABLE src AS SELECT x FROM src" matches some (.rejected "42P07")
#guard tableAs schema "CREATE TABLE t(a,a) AS SELECT * FROM src" matches some (.rejected "42701")
#guard tableAs schema "CREATE TEMP TABLE t(a,b,c) AS SELECT * FROM src" matches some (.rejected "42601")
#guard (tableAs schema "CREATE TABLE src AS SELECT absent FROM src").isNone
#guard (tableAs schema "CREATE TABLE t AS SELECT * FROM missing").isNone
#guard (tableAs schema "CREATE TABLE IF NOT EXISTS src AS SELECT * FROM src").isNone
#guard (tableAs schema "CREATE TEMP TABLE t USING heap AS SELECT * FROM src").isNone
#guard (tableAs schema "CREATE TABLE _src AS SELECT * FROM src").isNone
#guard (tableAs (schema.replace "src" "pg_class") "CREATE TABLE t AS SELECT * FROM pg_class").isNone
#guard (tableAs (emptyPath.replace "public" "elsewhere") copyRows).isNone
#guard (tableAs (schema.replace "{\"tables\"" "{\"other\":true,\"tables\"") copyRows).isNone

private def procedureRow (input sql : String) : Option (Name × Name ×
    Option (Nat × RoutineContract.SQLRowConstructor.Problem)) := do
  let c := (← SuppliedProcedureRow.parsePostgreSQL? input sql).proof
  return (c.argument,c.body.row.identity.name,c.body.issue)

private def rowProcedure := "CREATE PROCEDURE sample(INOUT comp src) LANGUAGE SQL AS $$SELECT ROW(1,2)$$;"
#guard procedureRow schema rowProcedure == some ("comp","src",none)
#guard procedureRow emptyPath (rowProcedure.replace "1,2" "1") == some ("comp","src",some (2,.tooFew))
#guard procedureRow schema (rowProcedure.replace "1,2" "true,2") == some ("comp","src",some (1,.field))
#guard (procedureRow schema (rowProcedure.replace "INOUT" "OUT")).isNone
#guard (procedureRow schema (rowProcedure.replace "src" "other")).isNone

private def utilityFunction (input sql : String) : Option (Option String × Option String) := do
  let c := (← SuppliedUtilityFunction.parsePostgreSQL? input sql).proof
  if let some issue := c.issue then return (some issue.code,none)
  match c.body.tableAs.result with
  | .created .. => return (none,none)
  | .rejected code => return (none,some code)

private def copyFunction := "CREATE FUNCTION make_copy() RETURNS void AS " ++
  "$$CREATE TABLE dst AS SELECT * FROM src;$$ LANGUAGE SQL;"
#guard utilityFunction schema copyFunction == some (none,none)
#guard utilityFunction emptyPath (copyFunction.replace "dst" "src") == some (none,some "42P07")
#guard utilityFunction schema (copyFunction.replace "dst" "dst(x,x)") == some (none,some "42701")
#guard utilityFunction schema (copyFunction.replace "void" "integer") == some (some "postgresql.42P13",none)
#guard (utilityFunction schema (copyFunction.replace "void" "SETOF integer")).isNone
#guard (utilityFunction schema (copyFunction.replace "LANGUAGE SQL" "LANGUAGE SQL STABLE")).isNone
#guard (utilityFunction schema (copyFunction.replace "FROM src" "FROM missing")).isNone

private def population (input sql : String) : Option (Nat × Option String × Option (List Name)) := do
  let c := (← SuppliedInlinePopulation.parsePostgreSQL? input sql).proof
  return (c.result.completed,c.issue.map (·.code),c.tables?.map fun ts => ts.map (·.name))

private def chainedPopulation := "DO $$BEGIN EXECUTE 'EXPLAIN ANALYZE SELECT * INTO TABLE a FROM src'; " ++
  "EXECUTE 'EXPLAIN ANALYZE CREATE TABLE b AS SELECT * FROM a WITH NO DATA'; END$$"

#guard population schema chainedPopulation == some (2,none,some ["src","a","b"])
#guard population emptyPath (chainedPopulation.replace "TABLE b" "TABLE a") ==
  some (1,some "postgresql.42P07",none)
#guard population schema (chainedPopulation.replace "FROM a" "FROM missing") ==
  some (1,some "postgresql.42P01",none)
#guard (population tempSchema chainedPopulation).isNone
#guard (population schema (chainedPopulation.replace "ANALYZE " "")).isNone
#guard (population schema (chainedPopulation.replace "FROM src" "FROM pg_class")).isNone

private def workers (input sql : String) : Option (Name × Option String × Option String) := do
  let c := (← SuppliedParallelWorkers.parsePostgreSQL? input sql).proof
  return (c.request.name,c.request.value,c.issue.map (·.code))

private def workerOption := "ALTER TABLE src SET (parallel_workers=4)"
#guard workers schema workerOption == some ("src",some "4",none)
#guard workers emptyPath "ALTER TABLE public.src RESET (parallel_workers)" == some ("src",none,none)
#guard workers schema (workerOption.replace "=4" "=0") == some ("src",some "0",none)
#guard workers schema (workerOption.replace "=4" "=1024") == some ("src",some "1024",none)
#guard workers schema (workerOption.replace "=4" "=1025") == some ("src",some "1025",some "postgresql.22023")
#guard (workers schema (workerOption.replace "src" "missing")).isNone
#guard (workers schema (workerOption.replace "src" "custom.src")).isNone
#guard (workers schema (workerOption.replace "parallel_workers=4" "fillfactor=90")).isNone
#guard (workers schema (workerOption.replace "=4" "=4,fillfactor=90")).isNone
#guard (workers tempSchema workerOption).isNone
#guard (workers (emptyPath.replace "public" "custom") workerOption).isNone

end SQLean.Tests.SuppliedRelation
