import SQLean.CursorContract.Spec
import SQLean.SuppliedAbsentCall

/-! PostgreSQL binds a cursor's SELECT before requiring a transaction for a
non-holdable cursor. Failed transactions and existing portals retain their
own checks. Removing the cursor state leaves every routine and table intact. -/
namespace SQLean.SuppliedCursorCall
open Advanced

private def environment (schema : String) : Option String := do
  let obj ← (Lean.Json.parse schema >>= Lean.Json.getObj?).toOption
  guard (obj.size == 3 && obj.contains "tables" && obj.contains "routineRegistry")
  let s ← obj.get? "cursorState"
  let phase ← (s.getObjValAs? String "transaction").toOption
  guard (phase == "active" || phase == "idle")
  let ro ← (s.getObjValAs? Bool "readOnly").toOption
  guard (s == Lean.Json.mkObj [("transaction",Lean.toJson phase),("readOnly",Lean.toJson ro),("cursors",.arr #[])])
  return (Lean.Json.obj (obj.erase "cursorState")).compress

structure Refutation (schema : String) (decl : CursorDeclaration) where
  reduced : String
  phase : environment schema = some reduced
  plain : decl.into = none
  name : CursorContract.nameValid decl.name = true
  options : CursorContract.optionsValid decl = true
  missing : SuppliedAbsentCall.Refutation reduced decl.query

def check? (schema : String) (decl : CursorDeclaration) : Option (Refutation schema decl) := do
  let some ⟨reduced,h⟩ := (environment schema).attach | none
  if ok : decl.into = none ∧ CursorContract.nameValid decl.name = true ∧
      CursorContract.optionsValid decl = true then
    return ⟨reduced,h,ok.1,ok.2.1,ok.2.2,← SuppliedAbsentCall.check? reduced decl.query⟩
  none

end SQLean.SuppliedCursorCall
