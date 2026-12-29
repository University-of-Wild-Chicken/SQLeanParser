import SQLean.InitialCatalog.Administration

/-! First mandatory relation lookup for ALTER and CREATE INDEX in an
independent PostgreSQL 16.15 bootstrap session. A missing target can
discharge IF EXISTS. A foreign database name and protection of a catalog
relation are unconditional failures, including for guarded commands. -/
namespace SQLean.InitialCatalog.RelationAnalysis
open Advanced
open Lean (Json toJson)

def profileName := "sqlean-pg16-stock-relation-analysis-v0.1"

def conditions : List String := [
  "Standalone PostgreSQL 16.15 command in database postgres as bootstrap superuser sqlean_test, with default search path pg_catalog, public. The public schema is empty and this session has no temporary namespace.",
  "Stock pg_class names and kinds, allow_system_table_mods off, no extensions beyond plpgsql, event triggers, hooks or concurrent DDL. IF EXISTS can skip only an absent target."]

def relevant : Advanced.Statement → Bool
  | .relationAlteration _ | .relationSettings _ | .sequenceDDL _ | .createIndex _ => true
  | _ => false

inductive Command where
  | alter (kind : RelationCommandKind)
  | createIndex
  deriving Repr, BEq

def Command.label : Command → String
  | .alter .table => "ALTER TABLE"
  | .alter .index => "ALTER INDEX"
  | .alter .sequence => "ALTER SEQUENCE"
  | .alter .view => "ALTER VIEW"
  | .alter .materializedView => "ALTER MATERIALIZED VIEW"
  | .alter .foreignTable => "ALTER FOREIGN TABLE"
  | .createIndex => "CREATE INDEX"

structure Request where
  command : Command
  target : TruncateTarget
  ifExists : Bool
  deriving Repr, BEq

private def qualified (path : List Name) (inh : TruncateInheritance) : Option TruncateTarget :=
  match path with
  | [n] => some ⟨n,none,none,inh⟩
  | [ns,n] => some ⟨n,some ns,none,inh⟩
  | [db,ns,n] => some ⟨n,some ns,some db,inh⟩
  | _ => none

/-- Exclude forms whose grammar actions or transaction requirements may
fail before RangeVar resolution. CREATE INDEX IF NOT EXISTS applies to
the index name, never to the source relation. -/
def request? (reason : String) (stmt : Advanced.Statement) : Option Request := do
  match reason,stmt with
  | "relation_settings.catalog",.relationSettings c =>
    guard (!c.settings.isEmpty && !RelationSettingsContract.invalidOrdinal c)
    return ⟨.alter c.kind,c.relation,c.ifExists⟩
  | "relation_alter.catalog",.relationAlteration c =>
    let .relation guarded inh ⟨path,[]⟩ steps := c.target | none
    guard (!steps.isEmpty && (ConstraintActions.relation c).isNone &&
      !steps.any (fun step => step matches .detach _ true _))
    return ⟨.alter c.kind,← qualified path inh,guarded⟩
  | "sequence.catalog",.sequenceDDL c =>
    guard (!c.create && c.persistence == .permanent && !c.options.isEmpty)
    return ⟨.alter .sequence,{name := c.target.name, schema := c.target.schema},c.conditional⟩
  | "index_environment",.createIndex c =>
    guard (!c.concurrently && !c.keys.isEmpty && c.name.all TableNamespace.idOK &&
      c.keys.all (fun k => TableNamespace.idOK k.name))
    return ⟨.createIndex,{name := c.table, schema := c.schema},false⟩
  | _,_ => none

inductive Stage where
  | database
  | namespaceMissing
  | relationMissing
  | protectedHeap
  | protectedIndex
  | viewKind
  deriving Repr, BEq, DecidableEq

def Stage.label : Stage → String
  | .database => "cross-database"
  | .namespaceMissing => "missing-schema"
  | .relationMissing => "missing-relation"
  | .protectedHeap => "protected-heap"
  | .protectedIndex => "protected-index"
  | .viewKind => "view-kind"

def Stage.relkind : Stage → Option String
  | .protectedHeap => some "r"
  | .protectedIndex => some "i"
  | .viewKind => some "v"
  | _ => none

def Stage.error (guarded : Bool) : Stage → Option String
  | .database => some "0A000"
  | .namespaceMissing => if guarded then none else some "3F000"
  | .relationMissing => if guarded then none else some "42P01"
  | .protectedHeap | .protectedIndex => some "42501"
  | .viewKind => some "42809"

theorem Stage.skip_iff (s : Stage) (guarded : Bool) :
    s.error guarded = none ↔ guarded = true ∧ (s = .namespaceMissing ∨ s = .relationMissing) := by
  cases s <;> cases guarded <;> simp [Stage.error]

/-- pg_temp is an alias for this backend's temporary namespace. It has
no binding before the first temporary object. Do not infer absence for
physical temporary namespace names or unmodeled pg_toast entries. -/
def resolve? (req : Request) : Option Stage := do
  let t := req.target
  guard (TableNamespace.idOK t.name && t.schema.all TableNamespace.idOK &&
    t.database.all TableNamespace.idOK && (t.database.isNone || t.schema.isSome))
  if t.database.any (· != "postgres") then return .database
  if let some ns := t.schema then
    if ns == "pg_temp" || unknownSchema ns then return .namespaceMissing
    if ns == "public" then return .relationMissing
    guard (ns == "pg_catalog")
  unless relationNames.contains t.name do return .relationMissing
  -- The ALTER and index-creation callbacks protect the system relation
  -- before inspecting its compatibility with the written command kind.
  if Administration.heaps.contains t.name then return .protectedHeap
  if Administration.indexes.contains t.name then return .protectedIndex
  -- Remaining pg_catalog relations in the pinned inventory are views.
  if let .alter kind := req.command then
    guard (!RelationSettingsContract.accepts kind "v")
  return .viewKind

structure Result where
  request : Request
  stage : Stage
  deriving Repr, BEq

structure Valid (reason : String) (stmt : Advanced.Statement) (r : Result) : Prop where
  projected : request? reason stmt = some r.request
  resolved : resolve? r.request = some r.stage

def check? (reason : String) (stmt : Advanced.Statement) : Option Result := do
  let req ← request? reason stmt
  return ⟨req,← resolve? req⟩

theorem checked_iff (reason : String) (stmt : Advanced.Statement) (r : Result) :
    check? reason stmt = some r ↔ Valid reason stmt r := by
  constructor
  · intro h
    unfold check? at h
    cases hp : request? reason stmt with
    | none => simp [hp] at h
    | some req =>
      cases hs : resolve? req with
      | none => simp [hp,hs] at h
      | some stage =>
        simp [hp,hs] at h
        subst r
        exact ⟨hp,hs⟩
  · intro h
    simp [check?,h.projected,h.resolved]

theorem Valid.unique {a b : Result} (ha : Valid reason stmt a) (hb : Valid reason stmt b) : a = b :=
  Option.some.inj (((checked_iff _ _ _).mpr ha).symm.trans ((checked_iff _ _ _).mpr hb))

def Result.code (r : Result) := r.stage.error r.request.ifExists

def Result.unchanged (r : Result) : Bool := r.code.isNone

theorem Result.unchanged_iff (r : Result) :
    r.unchanged = true ↔ r.request.ifExists = true ∧ (r.stage = .namespaceMissing ∨ r.stage = .relationMissing) := by
  simp [unchanged,code,Stage.skip_iff]

def Result.issue (r : Result) : Option SelectContract.Diagnostic :=
  r.code.map fun state => ⟨"postgresql." ++ state,
    "PostgreSQL rejects " ++ r.request.command.label ++ " at relation lookup (" ++ r.stage.label ++ ")"⟩

def Result.json (r : Result) : Json :=
  let t := r.request.target
  Json.mkObj [("command",toJson r.request.command.label),("database",toJson t.database),
    ("schema",toJson t.schema),("name",toJson t.name),("ifExists",toJson r.request.ifExists),
    ("relkind",toJson r.stage.relkind),("rule",toJson r.stage.label),
    ("effect",toJson (if r.unchanged then "skip" else "reject")),
    ("sqlstate",toJson (r.code.getD "00000"))]

end SQLean.InitialCatalog.RelationAnalysis
