import SQLean.DatabaseContract.PrerequisiteJson
import SQLean.DatabaseContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced RoleContract DatabaseContract

example (r : DatabaseContract.Prerequisites.Report source raw)
    (cert : DatabaseContract.Certificate schema roles raw site) :
    DatabaseContract.Prerequisites.Required cert.before cert.actor cert.settings cert.inventory site r.cmd cert.output :=
  r.required cert

example (r : DatabaseContract.Prerequisites.Report source raw)
    (bad : r.result = some issue) (cert : DatabaseContract.Certificate schema roles raw site) : False :=
  r.excludes bad cert

example : DatabaseContract.Prerequisites.defect ⟨"d",.rename "d"⟩ = some .sameName := by decide
example : DatabaseContract.Prerequisites.defect ⟨"d",.move "pg_global"⟩ = some .globalDestination := by decide
example : DatabaseContract.Prerequisites.defect ⟨"d",.drop true true⟩ = none := by decide
example : DatabaseContract.Prerequisites.defect ⟨"d",.owner .currentRole⟩ = none := by decide

private def layout : DatabaseLayout := ⟨"UTF8","pg_default","c","C","C",none,none,none,none⟩

example {before actor cfg db e} (bound : DatabaseContract.lookup db "sample" = some e)
    (same : RoleContract.targetName before (.named "root") = some e.owner) :
    DatabaseContract.Transition before actor cfg db ⟨"sample",.owner (.named "root")⟩ before :=
  .ownerNoop bound same

def databaseContractTests : IO Nat := do
  let schema : SchemaContract.Context := ⟨["root"],"root","root",true,["root"],[]⟩
  let dbs := ["postgres","template1"]
  let rows := dbs.map (fun n => DatabaseEntry.mk n "root" (n == "template1") true (-1) true layout true true true)
  let cfg : Settings := {databases := dbs, rows := [], databaseInfo := some ⟨"postgres",rows⟩}
  let mut roles : RoleContract.Catalog := {bootstrap := "root",entries := [{name := "root", flags := [.superuser], admin := true, dropClear := false, passwordFree := true}],settings := some cfg}
  for src in ["CREATE DATABASE sample CONNECTION LIMIT 3", "ALTER DATABASE sample SET enable_seqscan TO 'YeS'",
      "ALTER DATABASE sample RENAME TO moved", "ALTER DATABASE moved ALLOW_CONNECTIONS FALSE",
      "DROP DATABASE moved WITH (FORCE)", "DROP DATABASE IF EXISTS absent"] do
    let .databaseDDL cmd ← expectOk src (Advanced.parse src) | throw (IO.userError "missing database DDL")
    let rendered ← expectOk src (Advanced.parse (Advanced.renderPostgres (.databaseDDL cmd)))
    SQLean.Tests.assert (rendered == .databaseDDL cmd) src
    let c ← expectOk src ((DatabaseContract.check (some schema) (some roles) cmd).mapError reprStr)
    roles := c.output.roles
    if src.contains "RENAME" then
      SQLean.Tests.assert (roles.settings.map (·.config none (some "moved")) == some [("enable_seqscan","YeS")]) src
  SQLean.Tests.assert (roles.settings == some cfg) "database sequence did not restore the catalog"
  for (sql,code) in [
      ("ALTER DATABASE missing OWNER TO other_role","42704"),
      ("ALTER DATABASE missing OWNER TO CURRENT_ROLE","3D000"),
      ("ALTER DATABASE missing CONNECTION LIMIT '5'","42601"),
      ("CREATE DATABASE d CONNECTION LIMIT 1.25","42601"),
      ("ALTER DATABASE missing CONNECTION LIMIT -2147483648","42601"),
      ("ALTER DATABASE missing CONNECTION LIMIT -2","22023"),
      ("ALTER DATABASE missing CONNECTION LIMIT -2 CONNECTION LIMIT 1","42601"),
      ("ALTER DATABASE missing ALLOW_CONNECTIONS 2","42601"),
      ("CREATE DATABASE d IS_TEMPLATE '0'","42601"),
      ("ALTER DATABASE missing TABLESPACE DEFAULT","42601")] do
    let .databaseDDL cmd ← expectOk sql (Advanced.parse sql) | throw (IO.userError sql)
    match DatabaseContract.check (some schema) (some roles) cmd with
    | .error (.invalid d) => SQLean.Tests.assert (d.code == "postgresql." ++ code) sql
    | _ => throw (IO.userError s!"wrong database error for {sql}")
  let create := "CREATE DATABASE x ALLOW_CONNECTIONS 0 IS_TEMPLATE 1"
  let .databaseDDL cmd ← expectOk create (Advanced.parse create) | throw (IO.userError create)
  let result ← expectOk create ((DatabaseContract.check (some schema) (some roles) cmd).mapError reprStr)
  let some inventory := result.output.roles.settings.bind (·.databaseInfo) | throw (IO.userError "inventory")
  SQLean.Tests.assert (inventory.entries.any fun e => e.name == "x" && e.isTemplate && !e.allowConnections)
    "numeric option conversion"
  let move := "ALTER DATABASE x TABLESPACE 1.25"
  let .databaseDDL cmd ← expectOk move (Advanced.parse move) | throw (IO.userError move)
  let site : DatabaseContract.MoveSite := ⟨"x","1.25",false,false,false⟩
  match DatabaseContract.check (some schema) (some result.output.roles) cmd 1024 (some site) with
  | .error (.invalid d) => SQLean.Tests.assert (d.code == "postgresql.42704") move
  | _ => throw (IO.userError "missing numeric tablespace")
  match DatabaseContract.check (some schema) (some result.output.roles) cmd with
  | .error (.unsupported d) => SQLean.Tests.assert (d.code == "database.move_site") move
  | _ => throw (IO.userError "numeric tablespace without a destination observation")
  return 19

end SQLean.Tests
