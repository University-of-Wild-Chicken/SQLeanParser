import SQLean.AdvancedParser
import SQLean.SetReturningContract.Checker
import SQLean.SuppliedAbsentCall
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

end SQLean.Tests.SuppliedRelation
