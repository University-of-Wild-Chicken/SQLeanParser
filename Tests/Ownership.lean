import SQLean.OwnershipContract.PrerequisiteJson
import SQLean.OwnershipContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced OwnershipContract

example (r : Prerequisites.Report source cmd) (cert : Certificate state cmd) :
    Prerequisites.Required cert.before cmd cert.after := r.required cert

example (c : Certificate state cmd) : Valid c.before cmd c.after := c.valid

private def ownershipFixture : State :=
  ⟨"db","manager","manager",["manager","old","new"],true,["manager"],["manager"],["old","new"],
    [⟨⟨.schema,"app",none⟩,"old",[]⟩, ⟨⟨.table,"other",some "app"⟩,"new",["id"]⟩,
     ⟨⟨.database,"otherdb",none⟩,"old",[]⟩],[]⟩

def ownershipTests : IO Nat := do
  for (sql,success,count) in [("DROP OWNED BY old RESTRICT",false,0),
      ("DROP OWNED BY old CASCADE",true,1),("DROP OWNED BY old, new",true,1),
      ("REASSIGN OWNED BY old TO new",true,3),("DROP OWNED BY SESSION_USER",false,0),
      ("REASSIGN OWNED BY PUBLIC TO new",false,0)] do
    let ast ← expectOk sql (Advanced.parse sql)
    let .ownedCommand c := ast | throw (IO.userError sql)
    SQLean.Tests.assert ((← expectOk sql (Advanced.parse (renderPostgres ast))) == ast) sql
    match check (some ownershipFixture) c 100 with
    | .ok cert =>
      SQLean.Tests.assert (success && cert.after.objects.length == count) sql
      if c.edit matches .reassign _ then
        SQLean.Tests.assert (cert.after.objects.all (·.owner == "new")) sql
      else SQLean.Tests.assert (cert.after.objects.all (fun o => o.id.kind == .database && o.owner == "old")) sql
    | .error _ => SQLean.Tests.assert (!success) sql
  return 6

end SQLean.Tests
