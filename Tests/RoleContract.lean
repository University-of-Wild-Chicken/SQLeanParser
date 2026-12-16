import SQLean.RoleContract.Checker
import SQLean.InitialCatalog.Roles
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced RoleContract

example : initialFlags .user = [.inheritRole,.login] := rfl
example : initialFlags .group = [.inheritRole] := rfl

example {before out : RoleContract.State} {actor : RoleContract.Entry} {name : Name}
    (legacy : tracksRoleAttributes before = false)
    (step : Transition before actor ⟨.user,.create name []⟩ out) :
    out = created before (createdEntry .user name []) := by cases step <;> simp_all

example {before : RoleContract.State} {actor : RoleContract.Entry} {name : Name}
    (authority : (actor.flags.contains .superuser || actor.flags.contains .createrole) = true)
    (absent : name ∉ before.schema.roles) (ok : SchemaContract.ordinaryRole name = true) :
    Transition before actor ⟨.group,.drop name true⟩ before := .missing authority absent ok

def roleContractTests : IO Nat := do
  let mut schema : SchemaContract.Context := ⟨["root"],"root","root",true,["root"],[]⟩
  let mut catalog : RoleContract.Catalog := {bootstrap := "root", entries := [{name := "root", flags := [.superuser], admin := true, dropClear := false, passwordFree := true}]}
  for source in ["CREATE USER worker WITH NOINHERIT", "ALTER USER worker NOLOGIN",
      "ALTER GROUP worker RENAME TO agent", "DROP ROLE agent", "DROP USER IF EXISTS absent"] do
    let .roleDDL cmd ← expectOk source (Advanced.parse source) | throw (IO.userError "expected typed role")
    let rendered ← expectOk source (Advanced.parse (Advanced.renderPostgres (.roleDDL cmd)))
    SQLean.Tests.assert (rendered == .roleDDL cmd) source
    let cert ← expectOk source ((RoleContract.check (some schema) (some catalog) cmd).mapError reprStr)
    schema := cert.output.schema
    catalog := cert.output.roles
    if source.startsWith "CREATE" then
      SQLean.Tests.assert ((catalog.entries.find? (·.name == "worker")).map (·.flags) == some [.login]) source
  SQLean.Tests.assert (schema.roles == ["root"] && catalog.entries.length == 1) "role successors"
  let names := ["root","pg_database_owner","team","reader"]
  schema := ⟨names,"root","root",true,names,[]⟩
  let graph : MembershipGraph := ⟨[],["team","reader"],"root",["root"],false⟩
  catalog := {bootstrap := "root", memberships := some graph, entries := [
    {name := "root", flags := [.superuser], admin := true, dropClear := false, passwordFree := true},{name := "team", flags := [], admin := true, dropClear := true, passwordFree := true},{name := "reader", flags := [], admin := true, dropClear := true, passwordFree := true}]}
  for (source, edges) in [
      ("GRANT team TO reader WITH ADMIN OPTION", [RoleContract.Membership.mk "team" "reader" "root" true false true]),
      ("REVOKE SET OPTION FOR team FROM reader", [RoleContract.Membership.mk "team" "reader" "root" true false false]),
      ("REVOKE team FROM reader", [])] do
    let .roleDDL cmd ← expectOk source (Advanced.parse source) | throw (IO.userError "expected typed membership")
    let rendered ← expectOk source (Advanced.parse (Advanced.renderPostgres (.roleDDL cmd)))
    SQLean.Tests.assert (rendered == .roleDDL cmd) source
    let cert ← expectOk source ((RoleContract.check (some schema) (some catalog) cmd).mapError reprStr)
    schema := cert.output.schema
    catalog := cert.output.roles
    SQLean.Tests.assert (catalog.memberships.map (·.edges) == some edges) source
  catalog := {catalog with settings := some {databases := ["db"], rows := [], current := some {}}}
  for (source,wanted) in [
      ("ALTER USER reader SET enable_seqscan TO 'YeS'", [("enable_seqscan","YeS")]),
      ("ALTER ROLE reader SET enable_hashjoin FROM CURRENT", [("enable_seqscan","YeS"),("enable_hashjoin","on")]),
      ("ALTER ROLE reader RESET enable_seqscan", [("enable_hashjoin","on")]),
      ("ALTER ROLE reader RESET ALL", [])] do
    let .roleDDL cmd ← expectOk source (Advanced.parse source) | throw (IO.userError "expected persistent setting")
    let rendered ← expectOk source (Advanced.parse (Advanced.renderPostgres (.roleDDL cmd)))
    SQLean.Tests.assert (rendered == .roleDDL cmd) source
    let cert ← expectOk source ((RoleContract.check (some schema) (some catalog) cmd).mapError reprStr)
    catalog := cert.output.roles
    SQLean.Tests.assert (catalog.settings.map (·.config (some "reader") none) == some wanted) source
  let custom : CustomParameter := ⟨"demo.value",false,false,none⟩
  let inputs : Settings := {databases := ["db"], rows := [], customParameters := some [custom]}
  catalog := {catalog with settings := some inputs}
  for (source,values,current) in [
      ("ALTER ROLE reader SET demo.value = 'yes'", [("demo.value","yes")], some ""),
      ("ALTER ROLE reader SET demo.value FROM CURRENT", [("demo.value","")], some ""),
      ("ALTER ROLE reader RESET demo.value", [], some ""),
      ("ALTER ROLE reader SET NAMES", [], some "")] do
    let .roleDDL cmd ← expectOk source (Advanced.parse source) | throw (IO.userError "expected persistent parameter")
    let c ← expectOk source ((RoleContract.check (some schema) (some catalog) cmd).mapError reprStr)
    catalog := c.output.roles
    let some settings := catalog.settings | throw (IO.userError "parameter settings disappeared")
    SQLean.Tests.assert (settings.config (some "reader") none == values &&
      ((settings.customParameters.getD []).head?.bind (·.current)) == current) source
    expectError source (Advanced.parseSQLite source)
  let fresh := InitialCatalog.roleState
  SQLean.Tests.assert (fresh.wellFormed && fresh.roles.entries.length == 15) "initdb role inventory"
  for source in ["CREATE ROLE reader IN ROLE pg_monitor", "DROP ROLE IF EXISTS reader"] do
    let .roleDDL cmd ← expectOk source (Advanced.parse source) | throw (IO.userError source)
    let c ← expectOk source ((RoleContract.check (some fresh.schema) (some fresh.roles) cmd).mapError reprStr)
    SQLean.Tests.assert (InitialCatalog.useRoleCatalog cmd &&
      (if source.startsWith "CREATE" then c.output.roles.memberships.any (fun g =>
         g.edges.any fun e => e.member == "reader" && e.role == "pg_monitor" && e.grantor == "sqlean_test")
       else c.output == fresh)) source
  for (source,code) in [
      ("CREATE ROLE reader IN ROLE pg_database_owner", "XX000"),
      ("ALTER ROLE PUBLIC NOLOGIN", "42704"),
      ("ALTER ROLE unknown_role IN DATABASE absentdb SET enable_seqscan TO on", "42704"),
      ("ALTER ROLE CURRENT_USER IN DATABASE absentdb SET enable_seqscan TO on", "3D000"),
      ("ALTER ROLE pg_unregistered NOLOGIN", "42939")] do
    let .roleDDL cmd ← expectOk source (Advanced.parse source) | throw (IO.userError source)
    let .error (.invalid d) := RoleContract.check (some fresh.schema) (some fresh.roles) cmd
      | throw (IO.userError source)
    SQLean.Tests.assert (d.code == "postgresql." ++ code) source
  return 23

end SQLean.Tests
