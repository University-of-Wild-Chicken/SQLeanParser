import SQLean.InitialCatalog.StandaloneUtility
import SQLean.InitialCatalog.Transfer
import SQLean.InitialCatalog.Session

/-! A closed SELECT can already fail at analysis even if the outer command
still has an unresolved catalog, transfer or portal obligation. Reuse the
initial analyzer's proof on the whole statement. In particular, an error
in an arbitrary descendant is insufficient to determine the first error. -/
namespace SQLean.InitialCatalog.SourceLookup
open Advanced
open Lean (Json toJson)

private def wrapper : Advanced.Statement → Option String
  | .materialization (.create true ..) => some "materialized-view"
  | .materialization (.create false ..) => some "table"
  | .copyCommand _ => some "copy"
  | .cursor (.declare _) => some "cursor"
  | .view (.create ..) => some "view"
  | .prepared (.prepare _) => some "prepare"
  | .explain .. => some "explain"
  | .withStatement _ => some "with"
  | _ => none

def relevant (stmt : Advanced.Statement) : Bool :=
  (wrapper stmt).isSome

private def pending (reason : String) : Advanced.Statement → Bool
  | .materialization _ => reason == "materialization.catalog"
  | .copyCommand _ => reason == "copy.catalog"
  -- Respect existing portal decisions. For this probe only the presence
  -- of a session answer matters, so no descriptor serialization is needed.
  | .cursor (.declare d) => reason == "cursor_environment" &&
      (Session.check (.cursor (.declare d)) "" (fun _ => .null)).isNone
  | .view _ | .prepared _ | .explain .. | .withStatement _ =>
    reason == "group_by" || reason == "having"
  | _ => false

/-- The COPY grammar has two spellings for the protocol stream. Keep the
direction and the entire query unchanged. Never substitute for files or
programs, whose endpoint checks can fail. -/
private def stream : CopyCommand → CopyCommand
  | ⟨s,false,.stdout,o,p⟩ => ⟨s,false,.stdin,o,p⟩
  | c => c

theorem stream_preserves_endpoint (s : CopyContract.State) (c : CopyCommand) :
    CopyContract.endpoint s (stream c).fromInput (stream c).endpoint =
      CopyContract.endpoint s c.fromInput c.endpoint := by
  rcases c with ⟨subject,input,endpoint,options,predicate⟩
  cases input <;> cases endpoint <;> rfl

private def normalized : Advanced.Statement → Advanced.Statement
  | .copyCommand c => .copyCommand (stream c)
  | stmt => stmt

structure Certificate (schema reason : String) (stmt : Advanced.Statement) where
  compact : StandaloneUtility.accepts schema = true
  prior : pending reason stmt = true
  kind : String
  source : wrapper stmt = some kind
  error : Transfer.UtilityError
  rejection : Transfer.UtilityRejected (normalized stmt) error
  firstCode : error.code = "42601"

def check? (schema reason : String) (stmt : Advanced.Statement) :
    Option (Certificate schema reason stmt) := do
  if compact : StandaloneUtility.accepts schema then
    if prior : pending reason stmt then
      let ⟨kind,h⟩ ← (wrapper stmt).attach
      let ⟨err,bad⟩ ← Transfer.utilityRejection? (normalized stmt)
      if code : err.code = "42601" then
        return ⟨compact,prior,kind,h,err,bad,code⟩
  none

def Certificate.issue (c : Certificate schema reason stmt) : Option String :=
  some c.error.code

def Certificate.unchanged (_ : Certificate schema reason stmt) : Bool := false

def Certificate.conditions (_ : Certificate schema reason stmt) : List String := [
  "PostgreSQL 16.15 with stock privileges and options, an empty public schema on the default path, no temporary objects, prepared commands, portals or supplied parameters.",
  "Query transformation precedes portal opening, data transfer and execution. No concurrent DDL, event triggers or external hooks alter analysis."]

def Certificate.json (c : Certificate schema reason stmt) : Json :=
  Json.mkObj [("kind",toJson c.kind),("stage",toJson "analysis"),
    ("detail",toJson c.error.detail),("sqlstate",toJson c.error.code)]

end SQLean.InitialCatalog.SourceLookup
