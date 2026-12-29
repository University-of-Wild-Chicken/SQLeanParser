import SQLean.DestinationLookup

namespace SQLean.Tests.DestinationLookup
open SQLean DestinationLookup
open Lean (Json toJson)

private def sample (exists_ canCreate : Bool) : String :=
  let names : TableNamespace.State :=
    ⟨"public",["pg_catalog","public"],["pg_catalog","public"],
     if canCreate then ["public"] else [], if exists_ then [("public","t")] else [],if exists_ then [("public","t")] else []⟩
  (Json.mkObj [("tables",.arr #[]),("tableNamespace",toJson names)]).compress

private def lookup (sql : String) (hit : Bool := true) (canCreate : Bool := false) : Option Verdict := do
  let stmt ← (Advanced.parse sql).toOption
  return (← inspect? (sample hit canCreate) stmt).verdict

#guard lookup "CREATE TABLE t AS EXECUTE absent" == some .collision
#guard lookup "CREATE TEMP TABLE t AS EXECUTE absent" == none
#guard lookup "CREATE TABLE t AS EXECUTE absent" false == none
#guard lookup "CREATE TABLE IF NOT EXISTS t AS EXECUTE absent" == some .skip
#guard lookup "CREATE TABLE IF NOT EXISTS t (x) AS SELECT" == some .skip
#guard lookup "CREATE MATERIALIZED VIEW t AS SELECT" == some .collision
#guard lookup "CREATE TABLE other.t AS SELECT" == none
#guard lookup "CREATE TABLE IF NOT EXISTS t AS SELECT missing_column" == some .columnMissing
#guard lookup "CREATE TABLE IF NOT EXISTS t AS SELECT 1 FROM unknown_table" == some .sourceMissing
#guard lookup "CREATE TABLE IF NOT EXISTS t AS SELECT x FROM t" == none
#guard lookup "CREATE TABLE IF NOT EXISTS t AS SELECT 1 FROM remote.unknown_table" == none
#guard lookup "CREATE TABLE t (x) AS SELECT" false == some .aliasCount
#guard lookup "CREATE TABLE t ON COMMIT DROP AS SELECT" false == some .permanentCommit
#guard lookup "CREATE TABLE t USING missing AS SELECT" false == some .noCreate
#guard lookup "CREATE TABLE t USING missing AS SELECT" false true == none
#guard lookup "CREATE UNLOGGED TABLE t AS SELECT 1" false == some .noCreate
#guard lookup "CREATE TABLE t AS SELECT" false true == none
#guard lookup "EXPLAIN CREATE TABLE t AS SELECT" false == some .planned
#guard lookup "EXPLAIN ANALYZE CREATE TABLE t AS SELECT" false == some .noCreate
#guard lookup "EXPLAIN CREATE TABLE t AS SELECT" == some .collision
#guard lookup "REFRESH MATERIALIZED VIEW t" false == some .absentRelation
#guard lookup "REFRESH MATERIALIZED VIEW t" == none

example (a : Lookup s key g i) (b : Lookup s key g j) : i = j := a.unique b

end SQLean.Tests.DestinationLookup
