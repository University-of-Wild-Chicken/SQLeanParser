import SQLean.StatementContract
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced PreparedMaterialization

private def evalInteger (op : BinOp) (a b : Int) (ty : TypeName) : Option Int × Option String :=
  let num := fun n : Int => if n < 0 then Advanced.Expr.unary .neg (.literal (.int n.natAbs))
    else Advanced.Expr.literal (.int n.natAbs)
  match inputValue (.binary op (num a) (num b)) ⟨ty,[]⟩ with
  | .ok (.literal (.int k)) => (some k,none)
  | .ok (.unary .neg (.literal (.int k))) => (some (-Int.ofNat k),none)
  | .error (.sql code) => (none,some code)
  | _ => (none,none)

example : evalInteger .mul 256 128 .smallInt = (none,some "22003") := by decide
example : evalInteger .mul 256 128 .int = (some 32768,none) := by decide
example : evalInteger .add 2147483647 1 .bigInt = (none,some "22003") := by decide
example : evalInteger .sub 2147483648 1 .int = (some 2147483647,none) := by decide
example : evalInteger .add 9223372036854775807 1 .bigInt = (none,some "22003") := by decide
example : evalInteger .div (-7) 3 .int = (some (-2),none) := by decide
example : evalInteger .mod (-7) 3 .int = (some (-1),none) := by decide
example : evalInteger .mod (-2147483648) (-1) .int = (some 0,none) := by decide
example : evalInteger .div (-2147483648) (-1) .int = (none,some "22003") := by decide
example : evalInteger .div 1 0 .int = (none,some "22012") := by decide

private def store : MaterializationContract.State where
  actor := "owner"
  superuser := true
  ownedRoles := ["owner"]
  schemas := ["app","pg_temp_3"]
  usableSchemas := ["app","pg_temp_3"]
  createSchemas := ["app","pg_temp_3"]
  creationSchema := some "app"
  searchPath := ["app"]
  closedNames := ["dst","taken"]
  otherRelations := [⟨"app","taken"⟩]
  types := []
  stores := []

private def site : Site where
  database := "db"
  otherPrepared := []
  temporarySchema := some "pg_temp_3"
  temporaryPrivilege := true
  databaseSpace := 1663
  permanentSpace := 1663
  temporarySpace := 1663
  tablespaces := [⟨"pg_default",1663,true⟩]
  accessMethods := [("heap",true)]
  defaultMethod := "heap"

def preparedMaterializationTests : IO Nat := do
  for s in ["CREATE TABLE IF NOT EXISTS app.t(a) AS EXECUTE p(2)",
      "CREATE LOCAL TEMPORARY TABLE t USING heap ON COMMIT DROP AS EXECUTE p(3) WITH NO DATA",
      "CREATE UNLOGGED TABLE t TABLESPACE disk AS EXECUTE p",
      "EXPLAIN (ANALYZE, COSTS OFF) CREATE TABLE t AS EXECUTE p(3)"] do
    let parsed ← expectOk s (Advanced.parse s)
    let back ← expectOk s (Advanced.parse (Advanced.renderPostgres parsed))
    SQLean.Tests.assert (back == parsed) s
    expectError "SQLite prepared CREATE AS" (Advanced.parseSQLite s)
  let .prepared (.prepare defn) ← expectOk "PREPARE" (Advanced.parse "PREPARE p(int) AS SELECT $1 AS v")
    | throw (IO.userError "expected prepared query")
  let profile := SelectContract.Profile.basicV37
  let typed ← expectOk "saved descriptor" ((PreparedContract.checkDefinition profile [] defn 128).mapError reprStr)
  let reg : PreparedContract.Registry := [⟨defn,typed.val⟩]
  let ctx : StatementContract.Context := {profile,prepared := reg,materializationState := some store,executeIntoSite := some site}
  let .executeInto cmd ← expectOk "CTAS" (Advanced.parse "CREATE TEMP TABLE dst(v) AS EXECUTE p(-3)")
    | throw (IO.userError "expected prepared CTAS")
  let cert ← expectOk "public execution" ((StatementContract.check ctx (.executeInto cmd)).mapError reprStr)
  SQLean.Tests.assert (cert.physical.any (·.persistence == "t") &&
    (cert.after.bind (·.stores.getLast?)).any (fun r => r.rows == [[some "-3"]])) "temporary placement and bound value"
  let plan ← expectOk "plan" ((ExplainContract.checkCommand ctx.explainInputs [] (.executeInto cmd) 128).mapError reprStr)
  SQLean.Tests.assert (plan.after.isNone && plan.placement?.isNone) "plan created a relation"
  let .executeInto skipped ← expectOk "guarded" (Advanced.parse "CREATE TABLE IF NOT EXISTS taken AS EXECUTE missing")
    | throw (IO.userError "expected guarded creation")
  let skipped ← expectOk "skip before prepared lookup" ((PreparedMaterialization.check profile store site [] skipped true).mapError reprStr)
  SQLean.Tests.assert (skipped.after == some store && skipped.physical.isNone) "guarded table state"
  return 14

end SQLean.Tests
