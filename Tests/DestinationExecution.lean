import SQLean.DestinationExecution

namespace SQLean.Tests.DestinationExecution
open SQLean DestinationExecution
open Lean (Json toJson)

private def answer (sql : String) (hit : Bool := false) : Option String := do
  let names : TableNamespace.State :=
    ⟨"public",["pg_catalog","public"],["pg_catalog","public"],["public"],
     if hit then [("public","t")] else [],[]⟩
  let registry := Json.mkObj [("statements",.arr #[])]
  let text := (Json.mkObj [("tables",.arr #[]),("tableNamespace",toJson names),
    ("preparedState",registry)]).compress
  let stmt ← (Advanced.parse sql).toOption
  return (← check? text stmt (fun _ => .null)).answer.label

#guard answer "CREATE TABLE t AS EXECUTE missing" == some "missing-prepared"
#guard answer "CREATE TABLE t (x) AS EXECUTE missing(1/0)" == some "missing-prepared"
#guard answer "CREATE TABLE t AS EXECUTE missing" true == some "duplicate-target"
#guard answer "CREATE TABLE IF NOT EXISTS t AS EXECUTE missing" true == some "if-not-exists"
#guard answer "EXPLAIN CREATE TABLE t AS EXECUTE absent" == some "missing-prepared"
#guard answer "CREATE TABLE other.t AS EXECUTE absent" == none
#guard answer "CREATE TEMP TABLE t AS EXECUTE absent" == none
#guard answer "CREATE TABLE t USING unknown AS SELECT 1" == none
#guard answer "REFRESH MATERIALIZED VIEW t" == some "missing-relation"
#guard answer "REFRESH MATERIALIZED VIEW t" true == some "no-relation-type"

open SelectContract

#guard LiteralInput.booleanValue "of" == some false
#guard LiteralInput.booleanValue " o " == none
#guard LiteralInput.booleanValue "ye" == some true
#guard (LiteralInput.integerValue "-0x_8000" 16).toOption == some (-32768)
#guard (LiteralInput.integerValue "+0b_11_01" 32).toOption == some 13
#guard (LiteralInput.integerValue "0x8000" 16).toOption == none

#guard LiteralInput.booleanValue "\x0byes\x0c" == some true
#guard (LiteralInput.integerValue "\x0c-2147483648\x0b" 32).toOption == some (-2147483648)
#guard (LiteralInput.integerValue "2147483649x" 32 matches .error "22P02")
#guard (LiteralInput.integerValue "2147483649" 32 matches .error "22003")
#guard (LiteralInput.integerValue "9999999999x" 32 matches .error "22003")

example (bad : Obstruction reg c code) (vacant : MaterializationContract.occupied s addr = false) :
    ¬ Nonempty (PreparedMaterialization.Valid p s x reg c addr explained run after placement) :=
  bad.excludes vacant

end SQLean.Tests.DestinationExecution
