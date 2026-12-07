import SQLean.TablespaceContract.Checker
import SQLean.TablespaceParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced TablespaceContract

example (c : Certificate schema roles inventory cmd) :
    Transition c.before c.ctx c.actor cmd c.after := c.step

example : substitute [⟨some "owner","owner",false⟩,⟨some "new","owner",true⟩,
    ⟨none,"owner",false⟩] "owner" "new" = [⟨some "new","new",true⟩,⟨none,"new",false⟩] := by decide

def tablespaceTests : IO Nat := do
  let names := ["root","reader","pg_database_owner"]
  let schema : SchemaContract.Context := ⟨names,"root","root",true,names,[]⟩
  let graph : RoleContract.MembershipGraph := ⟨[],["reader"],"root",["root"],false⟩
  let mut roles : RoleContract.Catalog := {bootstrap := "root", entries := [{name := "root", flags := [.superuser], admin := true, dropClear := false, passwordFree := true},
    {name := "reader", flags := [], admin := true, dropClear := true, passwordFree := true}], memberships := some graph}
  let initial : TablespaceContract.State := ⟨[],["/srv/data"],1000,["reader"]⟩
  let mut state := initial
  for (sql,ownerBlocksDrop) in [
      ("CREATE TABLESPACE t OWNER reader LOCATION '/srv/data' WITH (seq_page_cost = 1.5)",true),
      ("ALTER TABLESPACE t SET (effective_io_concurrency = 1000)",true),
      ("ALTER TABLESPACE t RESET (seq_page_cost)",true),
      ("ALTER TABLESPACE t RENAME TO renamed",true),
      ("DROP TABLESPACE renamed",false),
      ("DROP TABLESPACE IF EXISTS renamed",false)] do
    let cmd ← expectOk sql (TablespaceParser.parse sql)
    let again ← expectOk sql (TablespaceParser.parse (renderPostgres (.tablespaceDDL cmd)))
    SQLean.Tests.assert (cmd == again) sql
    let c ← expectOk sql ((check (some schema) (some roles) (some state) cmd).mapError reprStr)
    roles := (updatedRoles c.after c.ctx cmd).roles
    state := c.after
    SQLean.Tests.assert (roles.memberships.any (fun g => g.objectClear.contains "reader" != ownerBlocksDrop)) sql
  SQLean.Tests.assert (state == initial) "tablespace DROP followed by guarded no-op"
  return 6

end SQLean.Tests
