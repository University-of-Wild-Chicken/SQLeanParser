import SQLean.AdvancedParser
import SQLean.SuppliedAnalysis

namespace SQLean.Tests.SuppliedAnalysis
open Advanced SQLean.SuppliedAnalysis

private def columns (schema sql : String) : Option (List (Name × SelectContract.ScalarType × Bool)) := do
  let q ← (parseQuery sql).toOption
  let c ← check? schema (.query q)
  let .projected cols := c.result | none
  return cols.map fun col => (col.name,col.type.base,col.type.nullable)

private def issue (schema sql : String) : Option String := do
  let q ← (parseQuery sql).toOption
  let c ← check? schema (.query q)
  let .rejected state _ := c.result | none
  return state

private def binds (schema sql : String) : Bool :=
  (parseQuery sql).toOption.any fun q => (check? schema (.query q)).isSome

private def descriptor (ty : String) :=
  "{\"tables\":[{\"name\":\"src\",\"columns\":[{\"name\":\"x\",\"type\":\"" ++ ty ++
    "\"},{\"name\":\"y\",\"type\":\"int\"}]}]}"

private def arraySum := "SELECT ARRAY(SELECT SUM(x) FROM src) FROM (VALUES(1)) z(a)"
private def mask := "SELECT (SELECT GROUPING(x)) FROM src GROUP BY CUBE(x)"
private def empty := "{\"tables\":[]}"

#guard !binds empty arraySum && !binds empty mask
#guard columns (descriptor "int") arraySum == some [("array",.array .int64,false)]
#guard columns (descriptor "bigint") arraySum == some [("array",.array (.numeric []),false)]
#guard columns (descriptor "int") mask == some [("grouping",.int32,true)]
#guard columns (descriptor "int") "SELECT x, GROUPING(x) FROM src GROUP BY ROLLUP(x)" ==
  some [("x",.int32,true),("grouping",.int32,false)]
#guard issue (descriptor "int") "SELECT (SELECT GROUPING(y)) FROM src GROUP BY x" == some "42803"
#guard issue (descriptor "int") "SELECT percentile_cont(0.5,x) FROM src" == some "42809"
#guard !binds (descriptor "int") "SELECT GROUPING(missing) FROM src GROUP BY x"
#guard issue (descriptor "int") "SELECT (SELECT GROUPING(x) FROM (VALUES (1)) v(x)) FROM src GROUP BY x" ==
  some "42803"
#guard !binds (descriptor "int")
  "SELECT (SELECT GROUPING(src.x) FROM (VALUES (1)) src(z)) FROM src GROUP BY src.x"
#guard !binds (descriptor "int") "SELECT GROUPING(x) FROM src s JOIN src z ON true GROUP BY s.x"
#guard !binds (descriptor "int") "SELECT x AS ctid, GROUPING(x) FROM src GROUP BY ROLLUP(ctid)"
#guard !binds (descriptor "int") "SELECT x AS grouping, GROUPING(x) FROM src GROUP BY grouping"
#guard !binds (descriptor "int")
  "SELECT (SELECT GROUPING(ctid) FROM src) FROM (VALUES(1)) t(ctid) GROUP BY ctid"
#guard columns (descriptor "int") "SELECT x AS k, GROUPING(x) FROM src GROUP BY ROLLUP(k)" ==
  some [("k",.int32,true),("grouping",.int32,false)]
#guard binds empty "SELECT pg_current_wal_lsn()"
#guard !binds empty "SELECT pg_current_wal_lsn(42)"
#guard !binds empty "SELECT private.pg_current_wal_lsn()"
#guard !binds "{\"tables\":[],\"routineRegistry\":{}}" "SELECT pg_current_wal_lsn()"

end SQLean.Tests.SuppliedAnalysis
