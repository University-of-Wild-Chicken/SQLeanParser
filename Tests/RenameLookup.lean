import SQLean.RenameContract.Lookup

namespace SQLean.Tests.RenameLookup
open Advanced RenameContract RenameContract.Lookup

private def ns : TableNamespace.State :=
  ⟨"app",["pg_catalog","app","public"],["pg_catalog","app","public"],["app","public"],
    [("app","t"),("public","t"),("public","u")],[]⟩

private def table (n : Name) (schema : Option Name := none) (member : RenameMember := .relation) :
    RenameCommand :=
  .rename (.relation .table true ⟨"t",schema,none,.descendants⟩ member) n

private def decideName (names : TableNamespace.State) (cmd : RenameCommand) : Option Decision := do
  let src := (Lean.Json.mkObj [("tables",.arr #[]),("tableNamespace",Lean.toJson names)]).compress
  return (← inspect? src cmd).decision

#guard decideName ns (table "t") == some .collision
#guard decideName {ns with relations := []} (table "t") == some .skipped
#guard decideName ns (table "u") == none
#guard decideName ns (table "u" (some "public")) == some .collision
#guard decideName ns (table "u" (some "public") (.column "x")) == none
#guard decideName ns (table "x" none (.column "x")) == some .collision
#guard decideName ns (table "x" none (.constraint "x")) == some .collision
#guard decideName ns (table "u" (some "outside")) == none
#guard decideName ns (.rename (.attached .policy true ["missing"] "a") "b") == some .missing
#guard decideName ns (.rename (.attached .trigger false ["app","t"] "a") "b") == none
#guard decideName {ns with searchPath := ["public"]} (table "t") == none
#guard decideName {ns with namespaces := "pg_temp" :: ns.namespaces, searchPath := "pg_temp" :: ns.searchPath} (table "t") == none
#guard decideName ns (.rename (.relation .view true ⟨"t",some "app",some "db",.descendants⟩
  .relation) "t") == none

example (c : Checked src cmd) (same : Matches c.ns s) (h : c.decision = .skipped) :
    Admits s c.request after ↔ after = .unchanged (project s) := c.skipped same h

example (c : Checked src cmd) (same : Matches c.ns s) (h : c.decision = .collision) :
    ¬ ∃ after, Admits s c.request after := c.excludes same (by simp [h])

end SQLean.Tests.RenameLookup
