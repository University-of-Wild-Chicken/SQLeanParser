import SQLean.InitialCatalog.Objects
import SQLean.InitialCatalog.StandaloneUtility

/-! Standalone COMMENT and DROP in the stock namespace. A missing database
is a warning on COMMENT. The corresponding certificate proves that the
catalog is unchanged. A pinned object's protection is independent of the
IF EXISTS clause. -/
namespace SQLean.InitialCatalog.ObjectVisibility
open Advanced
open Lean (Json toJson)

def conditions := Objects.conditions ++ [
  "Only databases postgres, template0 and template1 and tablespaces pg_default and pg_global exist. The public schema is empty. This backend has no temporary namespace."]

inductive Result (stmt : Advanced.Statement) where
  | blocked (code : String) (why : Objects.evaluate stmt = some (.error code))
  | absent (code detail : String)
      (why : decideStatement stmt = some (.rejected code detail))
  | warning (cmd : CommentOn) (shape : stmt = .commentOn cmd)
      (database : cmd.kind = .database) (skip : Unchanged stmt [] [])

structure Certificate (schema : String) (stmt : Advanced.Statement) where
  empty : StandaloneUtility.accepts schema = true
  result : Result stmt

private def resolve (stmt : Advanced.Statement) : Option (Result stmt) := do
  match stmt with
  | .commentOn cmd => guard (cmd.kind matches .database | .tablespace | .schema | .role)
  | .objectRemoval c => guard (c.targets matches .types .. | .attached .. | .named .statistics _ |
        .relations .table false _)
  | _ => none
  if let some (.reject code proof) := Definitions.decide? (Objects.evaluate stmt) then
    return .blocked code proof
  match ← analyze stmt with
  | .rejected code detail why => return .absent code detail why
  | .unchanged skip =>
    match h : stmt with
    | .commentOn cmd =>
      if db : cmd.kind = .database then return .warning cmd h db skip
      none
    | _ => none

def check? (schema : String) (stmt : Advanced.Statement) : Option (Certificate schema stmt) := do
  if h : StandaloneUtility.accepts schema then return ⟨h,← resolve stmt⟩
  none

def Certificate.issue (c : Certificate schema stmt) : Option String :=
  match c.result with
  | .blocked code _ | .absent code .. => some code
  | .warning .. => none

theorem Certificate.no_write (c : Certificate schema stmt) (ok : c.issue = none) :
    Unchanged stmt [] [] := by
  unfold issue at ok
  cases h : c.result with
  | warning _ _ _ same => exact same
  | blocked _ _ | absent _ _ _ => simp [h] at ok

def Certificate.json (c : Certificate schema stmt) : Json :=
  Json.mkObj [("sqlstate",toJson c.issue),("warning",if c.issue.isNone then "3D000" else Json.null),
    ("changed",toJson false)]

end SQLean.InitialCatalog.ObjectVisibility
