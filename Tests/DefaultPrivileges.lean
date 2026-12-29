import SQLean.DefaultPrivilegeContract.CreationChecker
import SQLean.DefaultPrivilegeParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced DefaultPrivilegeContract

example (c : Certificate schema roles registry seqs cmd) :
    Valid c.session c.actor c.before cmd c.after := c.step

example : baseline ⟨"owner",some "app",.types⟩ = [] := rfl

example : let globalAcl : Template := ⟨⟨"owner",none,.sequences⟩,[⟨some "reader","usage",false⟩]⟩
          let schemaAcl : Template := ⟨⟨"owner",some "app",.sequences⟩,[⟨some "reader","usage",true⟩,⟨none,"select",false⟩]⟩
          sequenceRights ⟨"db",[globalAcl,schemaAcl],[]⟩ "owner" "app" =
            [⟨some "reader","usage",true⟩,⟨none,"select",false⟩] := by decide

def defaultPrivilegeTests : IO Nat := do
  let names := ["root","recipient","pg_database_owner"]
  let schema : SchemaContract.Context := ⟨names,"root","root",true,names,[⟨"app","root"⟩]⟩
  let graph : RoleContract.MembershipGraph := ⟨[],["recipient"],"root",["root"],false⟩
  let mut roles : RoleContract.Catalog := {bootstrap := "root", entries := [{name := "root", flags := [.superuser], admin := true, dropClear := false, passwordFree := true},{name := "recipient", flags := [], admin := true, dropClear := true, passwordFree := true}], memberships := some graph}
  let mut reg : Registry := ⟨"db",[],["recipient"]⟩
  let mut inv : SequenceContract.Inventory := ⟨"root",["fresh"],["app"],["app"],["app"],[],[],none,false,[]⟩
  for (sql,active) in [("ALTER DEFAULT PRIVILEGES IN SCHEMA app GRANT USAGE ON SEQUENCES TO recipient WITH GRANT OPTION",true),
      ("ALTER DEFAULT PRIVILEGES FOR USER root IN SCHEMA app REVOKE GRANT OPTION FOR USAGE ON SEQUENCES FROM recipient",true),
      ("ALTER DEFAULT PRIVILEGES IN SCHEMA app REVOKE USAGE ON SEQUENCES FROM recipient CASCADE",false)] do
    let cmd ← expectOk sql (DefaultPrivilegeParser.parse sql)
    let again ← expectOk sql (DefaultPrivilegeParser.parse (renderPostgres (.defaultPrivileges cmd)))
    SQLean.Tests.assert (cmd == again) sql
    let cert ← expectOk sql ((check (some schema) (some roles) (some reg) (some inv) cmd).mapError reprStr)
    roles := (withRoles cert.session cert.after).roles
    reg := cert.after
    inv := cert.afterSequences.getD inv
    SQLean.Tests.assert ((!inv.defaultAclSchemas.contains "app") == active) sql
    SQLean.Tests.assert (roles.memberships.any (fun g => g.objectClear.contains "recipient" != active)) sql
  SQLean.Tests.assert reg.rows.isEmpty "default ACL row removal"
  return 3
end SQLean.Tests
