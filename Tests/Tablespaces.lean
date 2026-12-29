import SQLean.TablespaceContract.PrerequisiteJson
import SQLean.TablespaceContract.Json
import SQLean.TablespaceContract.Checker
import SQLean.TablespaceParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced TablespaceContract

example (c : Certificate schema roles inventory cmd) :
    Transition c.before c.ctx c.actor cmd c.after := c.step

example (r : Prerequisites.Report source cmd) (cert : Certificate schema roles state cmd) :
    Prerequisites.Required cert.before cert.ctx cert.actor cmd cert.after := r.required cert

example (r : Prerequisites.Report source cmd)
    (bad : r.result = some issue) (cert : Certificate schema roles state cmd) : False :=
  r.excludes bad cert

example : Prerequisites.defect ⟨"s",.rename "s"⟩ = some .sameName := by decide
example {loc : String} (written : loc.isEmpty = false) (relative : loc.startsWith "/" = false) :
    Prerequisites.defect ⟨"s",.create none loc []⟩ = some .relative := by
  simp [Prerequisites.defect,written,relative]
example : Prerequisites.defect ⟨"s",.drop true⟩ = none := by decide
example : Prerequisites.defect ⟨"s",.create none "" []⟩ = none := by decide
example : Prerequisites.defect ⟨"s",.options true [⟨"seq_page_cost",some "1",none⟩]⟩ =
    some .fields := by decide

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
  for (spelling,expected) in [("01750",some true),("01751",some false),("08",some false),
      ("0x3e8",some true),("0X3E9",some false),("-0.5",some true),("-0.75",some false),
      ("1000.5",some true),("1000.75",some false),("1e2",none)] do
    let option : TablespaceOption := {name := "effective_io_concurrency",value := some spelling}
    SQLean.Tests.assert (optionOK 1000 option == expected) spelling
  let json := Lean.toJson initial
  let schemaText := (Lean.Json.mkObj [("tablespaceState",json)]).compress
  let inlineState ← expectOk "inline tablespaces" (decodeInventory schemaText none)
  let separate ← expectOk "separate tablespaces" (decodeInventory "{}" (some json.compress))
  SQLean.Tests.assert (inlineState == some initial && separate == inlineState) "tablespace inventory decoding"
  expectError "two inventories" (decodeInventory schemaText (some json.compress))
  return 18

end SQLean.Tests
