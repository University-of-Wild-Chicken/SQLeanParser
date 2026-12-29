import SQLean.PLpgSQL.Spec

namespace SQLean.Tests.PLWrittenAssignments
open Advanced PLpgSQL

/-- Failure is independent of cursor, relation and variable lookup. -/
example (bad : writeWidthError tree = true) :
    ¬ ValidProgram profile ctx loops locals (.writeTree tree into next) := by
  intro valid
  cases valid with
  | writeTree projection _ _ _ _ =>
    rw [wrongWidth_no_projection tree bad] at projection
    contradiction

/-- CURRENT OF cannot be erased when checking the written SQL command. -/
example (res : writeProjection? tree = some (cmd, some c))
    (missing : positionedOrigin? ctx c = none) :
    ¬ ValidProgram profile ctx loops locals (.writeTree tree into next) := by
  intro valid
  cases valid with
  | writeTree projection portal _ _ _ =>
    rw [res] at projection
    cases projection
    cases portal with
    | current found _ => rw [missing] at found; contradiction

private def target : MutationRelation := ⟨["t"],.only,none⟩
private def fields : List MutationColumnTarget := [⟨"a",[]⟩,⟨"b",[]⟩]
private def swap : List Advanced.Expr := [.column none "b",.column none "a"]

example : writeProjection? (.update target [.multiple fields (.row swap)] none (some (.currentOf "c")) []) =
    some (.update { table := "t", assignments := [⟨"a",.column none "b"⟩,⟨"b",.column none "a"⟩] }, some "c") := rfl

example : writeWidthError (.update target [.multiple fields (.row [.literal (.int 1)])] none none []) = true := rfl

example : writeProjection? (.update target [.multiple fields (.scalarQuery
    {body := .select {items := [.expression (.literal (.int 1)), .expression (.literal (.bool true))]}})]
    none none []) = some (.update { table := "t", assignments :=
      [⟨"a",.literal (.int 1)⟩,⟨"b",.literal (.bool true)⟩] }, none) := rfl

example : writeProjection? (.update target [.multiple [⟨"a",[]⟩] (.scalarQuery
    {body := .select {items := [.expression (.literal (.int 1))], whereClause := some (.literal (.bool false))}})]
    none none []) = none := rfl

end SQLean.Tests.PLWrittenAssignments
