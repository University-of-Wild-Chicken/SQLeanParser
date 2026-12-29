import SQLean.CommentContract.PrerequisiteJson
import SQLean.CommentContract.Checker
import SQLean.CommentParser
import SQLean.AdvancedPretty
import Tests.Support
namespace SQLean.Tests
open Advanced CommentContract

example (cert : Certificate s roles snapshot cmd) : Transition cert.before cert.ctx cert.actor cmd cert.address cert.after :=
  cert.transition

example (r : Prerequisites.Report source cmd) (cert : Certificate schema roles inventory cmd) :
    Prerequisites.Required cert.before cert.ctx cert.actor cmd r.ref cert.address cert.after := r.required cert

example (r : Prerequisites.Report source cmd) (cert : Certificate schema roles inventory cmd)
    (warning : cert.address = none) : cmd.kind = .database ∧ cert.after = cert.before := by
  have h := (r.required cert).2
  rw [warning] at h
  exact ⟨h.1,h.2.2⟩

def commentTests : IO Nat := do
  let schema : SchemaContract.Context := ⟨["r"],"r","r",true,["r"],[⟨"app","r"⟩]⟩
  let roles : RoleContract.Catalog := {bootstrap := "r", entries := [{name := "r", flags := [.superuser], admin := true, dropClear := false, passwordFree := true}], memberships := none}
  let t : Object := ⟨.pgClass,17000,"tbl",some "app",some "r",some "r",[⟨"c",3⟩]⟩
  let mut state : CommentContract.State := ⟨"db","r",["app"],["app"],["tbl","missing"],[t],[]⟩
  for (sql,text) in [("COMMENT ON COLUMN app.tbl.c IS 'a''b'",some "a'b"),("COMMENT ON COLUMN tbl.c IS ''",none)] do
    let cmd ← expectOk sql (CommentParser.parse sql)
    let roundtrip ← expectOk sql (CommentParser.parse (renderPostgres (.commentOn cmd)))
    SQLean.Tests.assert (roundtrip == cmd) sql
    let cert ← expectOk sql ((check (some schema) (some roles) (some state) cmd).mapError reprStr)
    SQLean.Tests.assert (cert.address == some ⟨.pgClass,17000,3⟩) sql
    SQLean.Tests.assert (cert.after.comments.head?.map (·.text) == text) sql
    state := cert.after
  let skipped ← expectOk "missing database" ((check (some schema) (some roles) (some state)
    ⟨.database,["missing"],some "x"⟩).mapError reprStr)
  SQLean.Tests.assert (skipped.address.isNone && skipped.after == state) "missing database warning"
  return 3
end SQLean.Tests
