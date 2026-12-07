import SQLean.SchemaContract.Checker
import SQLean.SchemaElementContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced SchemaContract

private def schemaCtx : SchemaContract.Context :=
  ⟨["app", "login", "owner", "join", "CURRENT_USER"], "login", "app", true, ["login", "owner", "join", "CURRENT_USER"],
    [⟨"taken", "login"⟩]⟩

private def schemaCmd (sql : String) : IO CreateSchema := do
  let .createSchema cmd ← expectOk sql (Advanced.parse sql) | throw (IO.userError "not a CREATE SCHEMA")
  return cmd

def createSchemaTests : IO Nat := do
  let examples : List (String × Name × Name) := [
    ("cReAtE /* ignored */ sChEmA myapp", "myapp", "app"),
    ("CREATE SCHEMA IF NOT EXISTS s AUTHORIZATION owner", "s", "owner"),
    ("CREATE SCHEMA AUTHORIZATION CURRENT_ROLE", "app", "app"),
    ("CREATE SCHEMA IF NOT EXISTS AUTHORIZATION CURRENT_USER", "app", "app"),
    ("CREATE SCHEMA AUTHORIZATION SESSION_USER", "login", "login"),
    ("CREATE SCHEMA AUTHORIZATION \"CURRENT_USER\"", "CURRENT_USER", "CURRENT_USER"),
    ("CREATE SCHEMA mixed AUTHORIZATION JOIN", "mixed", "join"),
    ("CREATE SCHEMA U&\"Test!00e9\" UESCAPE '!'", "Testé", "app"),
    ("CREATE SCHEMA \"PG_case\"", "PG_case", "app")]
  for (sql, name, owner) in examples do
    let cmd ← schemaCmd sql
    let cert ← expectOk sql ((SchemaContract.check (some schemaCtx) cmd).mapError reprStr)
    SQLean.Tests.assert (cert.created && cert.after == ⟨name, owner⟩ :: schemaCtx.namespaces) sql
    let parsed ← schemaCmd (Advanced.renderPostgres (.createSchema cmd))
    SQLean.Tests.assert (parsed == cmd) sql
    expectError "SQLite CREATE SCHEMA" (Advanced.parseSQLite sql)
  let skip ← schemaCmd "CREATE SCHEMA IF NOT EXISTS taken AUTHORIZATION owner"
  let skipped ← expectOk "conditional" ((SchemaContract.check (some schemaCtx) skip).mapError reprStr)
  SQLean.Tests.assert (!skipped.created && skipped.after == schemaCtx.namespaces) "skip preserves prior owner"
  for (sql, code) in [
      ("CREATE SCHEMA taken", "schema.duplicate"),
      ("CREATE SCHEMA AUTHORIZATION missing", "schema.role"),
      ("CREATE SCHEMA AUTHORIZATION public", "schema.authorization"),
      ("CREATE SCHEMA AUTHORIZATION \"public\"", "schema.authorization"),
      ("CREATE SCHEMA pg_example", "schema.reserved")] do
    let cmd ← schemaCmd sql
    let .error (.invalid d) := SchemaContract.check (some schemaCtx) cmd | throw (IO.userError sql)
    SQLean.Tests.assert (d.code == code) sql
  for (ctx, code) in [
      ({schemaCtx with databaseCreate := false}, "schema.database_create"),
      ({schemaCtx with settableRoles := []}, "schema.set_role")] do
    let .error (.invalid d) := SchemaContract.check (some ctx) skip | throw (IO.userError code)
    SQLean.Tests.assert (d.code == code) "authorization precedes skip"
  expectError "missing environment" (SchemaContract.check none skip)
  expectError "undeclared session role" (SchemaContract.check (some {schemaCtx with sessionUser := "missing"}) skip)
  for sql in ["CREATE SCHEMA", "CREATE SCHEMA s AUTHORIZATION",
      "CREATE SCHEMA AUTHORIZATION \"none\""] do
    expectError sql (Advanced.parse sql)
  let text := "CREATE SCHEMA s CREATE VIEW v AS SELECT 'GRANT' AS n CREATE TABLE t(x int)"
  let .schemaElements h es ← expectOk text (Advanced.parse text) | throw (IO.userError "missing schema children")
  SQLean.Tests.assert ((es.map SchemaElementContract.rank) == [2,1]) "children preserve source order"
  SQLean.Tests.assert (((SchemaElementContract.scheduled es).map SchemaElementContract.rank) == [1,2]) "table precedes view"
  SQLean.Tests.assert ((← expectOk text (Advanced.parse (renderPostgres (.schemaElements h es)))) == .schemaElements h es)
    "rendered schema retains both child trees"
  let conditional := "CREATE SCHEMA IF NOT EXISTS s CREATE VIEW v AS SELECT 1"
  let .schemaElements hdr children ← expectOk conditional (Advanced.parse conditional) | throw (IO.userError conditional)
  let .error (.invalid result) := SchemaElementContract.check SelectContract.Profile.basicV37 none none hdr children 64
    | throw (IO.userError "expected the PostgreSQL grammar action error")
  SQLean.Tests.assert (result.code == "postgresql.0A000") "conditional embedded declaration"
  return examples.length + 17

end SQLean.Tests
