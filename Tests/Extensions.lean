import SQLean.ExtensionContract.PrerequisiteJson
import SQLean.ExtensionContract.Checker
import SQLean.ExtensionParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced ExtensionContract

example (r : Prerequisites.Report source cmd) (cert : Certificate state cmd) :
    Prerequisites.Required state cmd cert.after := r.required cert
example (r : Prerequisites.Report source cmd) (bad : r.failed = true) (cert : Certificate state cmd) :
    False := r.excludes bad cert

example : Prerequisites.conflict ⟨"e",.create false [.cascade,.cascade]⟩ = true := by decide
example : Prerequisites.conflict ⟨"e",.create true [.cascade,.cascade]⟩ = false := by decide
example : Prerequisites.conflict ⟨"e",.update ["1","1"]⟩ = true := by decide

example (c : Checked inventory cmd) : Transition c.before cmd c.evidence.after := c.evidence.step
example : scriptIsEmpty " \r\n\t" = true := by decide
example : scriptIsEmpty "SELECT 1;" = false := by decide

def extensionTests : IO Nat := do
  let v : VersionControl := ⟨"1",none,true,false,false,[],some "sample"⟩
  let p : Package := ⟨"sample",some "2",[v,{v with version := "2"}],
    [⟨none,"1","\n"⟩,⟨some "1","2",""⟩]⟩
  let m : Member := ⟨⟨.pgClass,17000,"t",some "app",some "owner",some "r",[⟨"c",1⟩]⟩,none,[⟨1,["reader=r/owner"]⟩],[]⟩
  let mut s : ExtensionContract.State := ⟨"db","owner",false,false,[],["app"],some "app",["app"],["app"],["sample"],[p],[],["t"],[m]⟩
  for (sql,hasAcl) in [("CREATE EXTENSION sample SCHEMA app VERSION '1'",false),
      ("ALTER EXTENSION sample UPDATE",false),("ALTER EXTENSION sample ADD TABLE app.t",true),
      ("ALTER EXTENSION sample DROP TABLE app.t",false)] do
    let cmd ← expectOk sql (ExtensionParser.parse sql)
    let again ← expectOk sql (ExtensionParser.parse (renderPostgres (.extensionDDL cmd)))
    SQLean.Tests.assert (again == cmd) sql
    let checked ← expectOk sql ((check (some s) cmd).mapError reprStr)
    s := checked.evidence.after
    SQLean.Tests.assert (s.objects.head?.any (fun obj => !obj.initialAcl.isEmpty == hasAcl)) sql
  SQLean.Tests.assert (s.installed.head?.any (fun e => e.version == "2" && e.owner == "owner")) "extension version update"
  return 4
end SQLean.Tests
