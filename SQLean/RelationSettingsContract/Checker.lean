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
deriving instance FromJson, ToJson for SequenceLink
deriving instance FromJson for State

-- A legacy snapshot omits the optional ownership inventory.
instance : ToJson State where
  toJson s := Json.mkObj <|
    [("database",toJson s.database), ("searchPath",toJson s.searchPath),
     ("usableSchemas",toJson s.usableSchemas), ("superuser",toJson s.superuser),
     ("lz4",toJson s.lz4), ("closedNames",toJson s.closedNames), ("relations",toJson s.relations)] ++
    s.sequenceLinks.toList.map fun links => ("sequenceLinks",toJson links)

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
  | .missingIndex => invalid "postgresql.42704" "Replica identity index is absent from the table namespace"
  | .unknown => invalid "postgresql.42704" "Named trigger or rule is missing"
  | .column => invalid "postgresql.42703" "Unknown column name or position"
  | .feature => invalid "postgresql.0A000" "PostgreSQL disallows this combination"
  | .value => invalid "postgresql.22023" "Invalid column setting"
  | .table => invalid "postgresql.42P16" "Table persistence conflicts with temporary or foreign-key constraints"
  | .prerequisite => invalid "postgresql.55000" "Published relations require permanent storage"

/-- A failed evaluation rules out a certificate under this profile.
An uncovered scope remains a coverage obligation for the public checker. -/
inductive Decision (s : State) (cmd : AlterRelationSettings) where
  | accepted (cert : Certificate (some s) cmd)
  | failed (why : Error) (first : change s cmd = .error why)
      (blocked : ¬ Nonempty (Certificate (some s) cmd))
  | inconsistent (after : State) (step : change s cmd = .ok after) (bad : ¬ legal after = true)

def decideSettings (s : State) (cmd : AlterRelationSettings) (wf : legal s = true) : Decision s cmd :=
  match h : change s cmd with
  | .error why => .failed why h (no_certificate_of_failure h)
  | .ok next =>
    if ho : legal next = true then .accepted ⟨s,next,rfl,wf,h,ho⟩
    else .inconsistent next h ho

/-- A successful preparation can still require privilege, lookup, build
and dependency facts. Only the negative branch eliminates certificates. -/
inductive CatalogDecision (cmd : AlterRelationSettings) where
  | blocked (proof : ∀ state, ¬ Nonempty (Certificate state cmd))
  | pending (openCase : impossible cmd = false)

def catalogDecision (cmd : AlterRelationSettings) : CatalogDecision cmd :=
  if h : impossible cmd then
    .blocked (fun state => no_certificate_of_impossible state cmd h)
  else .pending (Bool.eq_false_iff.mpr h)

def catalogConditions := [
  "PostgreSQL 16.15 relation kinds and setting methods with a stable namespace.",
  "An exclusion rules out a successful change without predicting which lookup or privilege check fails first."]

private def action : RelationSetting → String
  | .logged b => if b then "logged" else "unlogged"
  | .statistics .. => "statistics"
  | .storage .. => "storage"
  | .compression .. => "compression"
  | .replicaIdentity .. => "replica-identity"
  | .rowSecurity .. => "row-security"
  | .withoutOids => "without-oids"
  | .trigger .. => "trigger"
  | .rule .. => "rule"

def requirements (cmd : AlterRelationSettings) : Json :=
  let kinds := eligibleKinds cmd
  let blocked := impossible cmd
  let resolution := if blocked then "catalog-independent-refutation"
    else if kinds.isEmpty then "absence-only" else "lookup"
  Json.mkObj [
    ("kind",toJson "relation-setting-prerequisites"), ("stage",toJson "catalog-check"),
    ("resolution",toJson resolution), ("status",toJson (if blocked then "invalid" else "unsupported")),
    ("database",toJson cmd.relation.database), ("schema",toJson cmd.relation.schema),
    ("name",toJson cmd.relation.name), ("ifExists",toJson cmd.ifExists),
    ("eligibleKinds",toJson kinds), ("actions",toJson (cmd.settings.map action)),
    ("conditions",toJson catalogConditions),
    ("obligations",Json.arr #[Json.mkObj [("field",toJson "relationSettings"),
      ("type",toJson "RelationSettingsContract.State")]])]

def check (state : Option State) (cmd : AlterRelationSettings) (fuel : Nat)
    (explicitSnapshot : Bool := true) : Except Failure (Certificate state cmd) := do
  if fuel == 0 then throw exhausted
  if invalidOrdinal cmd then throw (fail .value)
  match hs : state with
  | none =>
    if !explicitSnapshot then throw (unsupported "relation_settings.catalog" "Supply the relation settings, attributes, indexes, triggers and rules")
    match catalogDecision cmd with
    | .blocked _ => throw (invalid "relation_settings.impossible"
        "No relation kind supports all requested actions and setting values")
    | .pending _ => throw (unsupported "relation_settings.catalog" "Supply the relation settings, attributes, indexes, triggers and rules")
  | some s =>
    if wf : legal s = true then
      match decideSettings s cmd wf with
      | .failed why _ _ => throw (fail why)
      | .accepted c => return ⟨c.before,c.after,hs.trans c.supplied,c.input,c.transition,c.output⟩
      | .inconsistent .. => throw (invalid "relation_settings.catalog" "Invalid relation settings successor")
    else throw (invalid "relation_settings.catalog" "Inconsistent relation inventory")
end SQLean.RelationSettingsContract
