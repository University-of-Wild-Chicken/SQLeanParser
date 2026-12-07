import SQLean.PostgresGrammar.TypedModes.Report
import Tests.Support

namespace SQLean.Tests
open PostgresGrammar TypedModes Advanced

def postgresTypedModeTests : IO Nat := do
  let fixed : Variable := {name := ["fixed"], type := ⟨.int,[]⟩, writable := false}
  let arr : Variable := {name := ["blk","arr"], type := ⟨.array .int,[]⟩}
  let idx : Variable := {name := ["i"], type := ⟨.int,[]⟩}
  let ctx : TypedModes.Context := {catalog := some [], variables := some [fixed,arr,idx]}
  let sql := "blk.arr[i] := 5"
  let parsed ← expectOk sql ((TypedModes.parse .plpgsqlAssign2 sql).mapError reprStr)
  have _source : parsed.grammar.render = sql := parsed.grammar.render_exact
  have _projection := parsed.projected
  let certificate ← expectOk sql ((check SelectContract.Profile.basicV37 ctx 1024 parsed.value).mapError reprStr)
  match certificate.value with
  | .assignment _ .int32 => pure ()
  | other => throw (IO.userError s!"wrong subscripted PL assignment type {reprStr other}")
  let forbidden ← expectOk "immutable target" ((TypedModes.parse .plpgsqlAssign1 "fixed := 1").mapError reprStr)
  let some proof := constantRefutation? SelectContract.Profile.basicV37 ctx forbidden.value
    | throw (IO.userError "constant target lacks a refutation")
  have _excluded := proof.down
  let q ← expectOk "specialized PL SELECT" ((TypedModes.parse .plpgsqlExpr "DISTINCT ON (1) FOR READ ONLY").mapError reprStr)
  match q.value with
  | .expression {body := .select s, ..} =>
    SQLean.Tests.assert (s.items.isEmpty && s.distinctOn == [.literal (.int 1)]) "empty DISTINCT ON target list"
  | _ => throw (IO.userError "expected a PL SELECT fragment")
  let (json,code) := TypedModes.report .plpgsqlExpr "1 BETWEEN SYMMETRIC 2 AND 0"
  let tag ← expectOk "structured query JSON" (do
    let n ← json.getObjVal? "node"
    let ast ← n.getObjVal? "ast"
    (ast.getObjVal? "constructor").bind Lean.Json.getStr?)
  SQLean.Tests.assert (code == 0 && tag == "Query") "structured expression AST missing"
  for (source,code) in [("UNIQUE (SELECT 1)","0A000"),("FLOAT(0)","22023")] do
    let mode := if code == "22023" then RawParseMode.typeName else .plpgsqlExpr
    match TypedModes.parse mode source with
    | .error (.action actual) => SQLean.Tests.assert (actual == code) source
    | _ => throw (IO.userError s!"{source} lacks its native raw-action failure")
  return 6

end SQLean.Tests
