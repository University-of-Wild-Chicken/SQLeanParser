import SQLean.DatabaseContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced RoleContract DatabaseContract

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
  return 6

end SQLean.Tests
