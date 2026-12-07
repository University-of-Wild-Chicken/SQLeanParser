import SQLean.RelationSettingsContract.Spec
import SQLean.SelectContract.ExpressionChecker
import Lean.Data.Json
namespace SQLean.RelationSettingsContract
open Advanced SelectContract
open Lean (Json FromJson ToJson fromJson? toJson)
deriving instance FromJson, ToJson for Column
deriving instance FromJson, ToJson for Switch
deriving instance FromJson, ToJson for Index
deriving instance FromJson, ToJson for Relation
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some j := (← (← Json.parse source).getObj?).get? "relationSettings" | return none
  let s ← fromJson? j
  unless toJson (s : State) == j do throw "Unexpected relation settings fields"
  return some s

private def fail : Error → Failure
  | .outside => unsupported "relation_settings.scope" "Additional catalog, rewrite or inheritance rules are required"
  | .kind => invalid "postgresql.42809" "This relation or index kind does not support the action"
  | .privilege => invalid "postgresql.42501" "Insufficient owner or superuser privilege for this action"
  | .missing => invalid "postgresql.42P01" "Relation is missing in the closed namespace"
  | .unknown => invalid "postgresql.42704" "Named trigger or rule is missing"
  | .column => invalid "postgresql.42703" "Unknown column name or position"
  | .feature => invalid "postgresql.0A000" "PostgreSQL disallows this combination"
  | .value => invalid "postgresql.22023" "Invalid column setting"
  | .table => invalid "postgresql.42P16" "Table persistence conflicts with temporary or foreign-key constraints"
  | .prerequisite => invalid "postgresql.55000" "Published relations require permanent storage"

def check (state : Option State) (cmd : AlterRelationSettings) (fuel : Nat) : Except Failure (Certificate state cmd) := do
  if fuel == 0 then throw exhausted
  if invalidOrdinal cmd then throw (fail .value)
  match hs : state with
  | none => throw (unsupported "relation_settings.catalog" "Supply the relation settings, attributes, indexes, triggers and rules")
  | some s =>
    if wf : legal s = true then
      match h : change s cmd with
      | .error err => throw (fail err)
      | .ok next =>
        if ho : legal next = true then return ⟨s,next,hs,wf,h,ho⟩
        else throw (invalid "relation_settings.catalog" "Invalid relation settings successor")
    else throw (invalid "relation_settings.catalog" "Inconsistent relation inventory")
end SQLean.RelationSettingsContract
