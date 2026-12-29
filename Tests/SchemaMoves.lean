import SQLean.SchemaMoveContract.PrerequisiteJson
import SQLean.StatementContract
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced SchemaMoveContract

example (r : Prerequisites.Report source cmd) (cert : Certificate state cmd) :
    Destination cert.before cmd cert.destination := (r.required cert).2.1
example (cert : Certificate state cmd) : cmd.destination ≠ "pg_temp" :=
  (destination_required cert).1

private def row (cat : String) (id : Nat) (name : Name) (schema : Option Name) : ObjectOwnerContract.Object where
  catalog := cat
  oid := id
  schema := schema
  name := name
  owner := "owner"
  kind := ""
  args := []
  method := none
  acl := none
  arrayOid := none
  implicitArray := false
  relationRow := false
  wrapper := none
  superPublication := false
  passwordRequired := true

private def state : State where
  catalog := {
    inventory := {
      owners := {
        database := "db", actor := "owner", sessionUser := "owner"
        roles := [⟨"owner",false,true,true,false,["dst"],[]⟩]
        searchPath := ["app"], usableSchemas := ["app","dst"]
        objects := [row "pg_namespace" 16385 "app" none, row "pg_namespace" 16386 "dst" none,
                    row "pg_ts_dict" 16387 "simple_dict" "app"] }
      relations := [], members := [], signatures := [] }
    closedNames := [("pg_namespace","dst"),("pg_namespace","app"),("pg_ts_dict","simple_dict")]
    casts := [], transforms := [], descriptions := [], membership := [], loCompatPrivileges := false }
  locations := [⟨⟨"pg_ts_dict",16387,0⟩,16385⟩]
  dependencies := [⟨⟨"pg_ts_dict",16387,0⟩,16385⟩]
  extensions := []
  defaultConversions := []
  accessMethods := []

example (c : Certificate snapshot cmd) : c.after = relocate c.before c.destination c.moved := c.transition

def schemaMoveTests : IO Nat := do
  for sql in ["ALTER TYPE app.point SET SCHEMA moved", "ALTER DOMAIN app.positive SET SCHEMA moved",
      "ALTER TEXT SEARCH PARSER app.words SET SCHEMA moved", "ALTER STATISTICS app.s SET SCHEMA moved",
      "ALTER OPERATOR app.## (NONE, integer) SET SCHEMA moved",
      "ALTER OPERATOR FAMILY app.hashes USING hash SET SCHEMA moved",
      "ALTER EXTENSION fuzzystrmatch SET SCHEMA moved"] do
    let parsed ← expectOk sql (Advanced.parse sql)
    let again ← expectOk sql (Advanced.parse (Advanced.renderPostgres parsed))
    SQLean.Tests.assert (parsed == again) sql
    expectError "SQLite schema relocation" (Advanced.parseSQLite sql)
  let .schemaMove cmd ← expectOk "dictionary schema" (Advanced.parse "ALTER TEXT SEARCH DICTIONARY simple_dict SET SCHEMA dst")
    | throw (IO.userError "expected schema relocation")
  let c ← expectOk "catalog move" ((SchemaMoveContract.check state cmd).mapError reprStr)
  let target : Location := ⟨⟨"pg_ts_dict",16387,0⟩,16386⟩
  SQLean.Tests.assert (c.after.locations == [target] && c.after.dependencies == [target]) "namespace row and edge"
  let _ ← expectOk "public validity" ((StatementContract.check {schemaMoves := some state} (.schemaMove cmd)).mapError reprStr)
  expectError "unsupplied namespace metadata" (SchemaMoveContract.check none cmd)
  return 17

end SQLean.Tests
