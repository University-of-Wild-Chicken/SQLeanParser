import SQLean.AdvancedSyntax
namespace SQLean.RelationSettingsContract
open Advanced

def profileName := "sqlean-pg16-relation-settings-v0.1"

structure Column where
  name : Name
  ordinal : Nat
  statistics : Int
  defaultStorage : String
  storage : String
  compression : String
  indexExpression : Bool
  deriving Repr, BEq, Inhabited

structure Switch where
  name : Name
  mode : String
  internal : Bool
  deriving Repr, BEq, Inhabited

structure Index where
  name : Name
  keys : List Nat
  unique : Bool
  immediate : Bool
  expressions : Bool
  isPartial : Bool
  notNull : Bool
  replica : Bool
  deriving Repr, BEq, Inhabited

structure Relation where
  schema : Name
  name : Name
  kind : String
  owned : Bool
  systemProtected : Bool
  hasChildren : Bool
  hasOwnedSequences : Bool
  published : Bool
  /-- Non-self FK to an unlogged relation or from a permanent relation. -/
  referencesUnlogged : Bool
  referencedByLogged : Bool
  persistence : String
  rowSecurity : Bool
  forceSecurity : Bool
  identity : String
  columns : List Column
  indexes : List Index
  triggers : List Switch
  rules : List Switch
  deriving Repr, BEq, Inhabited

/-- The complete set of pg_depend ownership edges for the represented
tables, when supplied. Both automatic and identity-sequence ownership
propagate persistence on a table rewrite. -/
structure SequenceLink where
  schema : Name
  table : Name
  column : Nat
  sequence : Name
  dependency : String
  deriving Repr, BEq, Inhabited

structure State where
  database : String
  searchPath : List Name
  usableSchemas : List Name
  superuser : Bool
  lz4 : Bool
  closedNames : List Name
  relations : List Relation
  sequenceLinks : Option (List SequenceLink) := none
  deriving Repr, BEq, Inhabited

private def legalLinks (s : State) (links : List SequenceLink) : Bool :=
  (links.map fun l => (l.schema,l.sequence)).Nodup &&
    s.relations.all (fun r =>
      r.hasOwnedSequences == links.any (fun l => r.name == l.table && r.schema == l.schema)) &&
    links.all fun l =>
      ["a","i"].contains l.dependency &&
      s.relations.any (fun r => r.name == l.table && r.schema == l.schema &&
        ["r","p"].contains r.kind && r.columns.any (·.ordinal == l.column)) &&
      s.relations.any (fun r => r.name == l.sequence && r.schema == l.schema && r.kind == "S" &&
        r.indexes.isEmpty && !r.hasChildren && !r.systemProtected)

def storageCodes := ["p","e","m","x"]
def legal (s : State) :=
  s.sequenceLinks.all (legalLinks s) && !s.database.isEmpty && s.searchPath.Nodup && s.searchPath.all s.usableSchemas.contains && s.closedNames.Nodup &&
  (s.relations.map fun r => (r.schema,r.name)).Nodup && s.relations.all (fun r => s.closedNames.contains r.name &&
    ["p","u","t"].contains r.persistence && ["d","n","f","i"].contains r.identity &&
    (r.indexes.filter (·.replica)).length == (r.identity == "i").toNat &&
    (r.columns.map (·.ordinal)).Nodup && (r.columns.map (·.name)).Nodup && (r.indexes.map (·.name)).Nodup &&
    r.columns.all (fun c => c.ordinal > 0 && -1 ≤ c.statistics && c.statistics ≤ 10000 &&
      storageCodes.contains c.storage && storageCodes.contains c.defaultStorage && ["","p","l"].contains c.compression) &&
    [r.rules,r.triggers].all (fun xs => (xs.map (·.name)).Nodup && xs.all (fun x => ["O","R","A","D"].contains x.mode)))

inductive Error where | outside | kind | privilege | missing | unknown | missingIndex | column | feature | value | table | prerequisite deriving Repr

def accepts (k : RelationCommandKind) (kind : String) := match k with
  | .table => true | .index => ["i","I"].contains kind | .sequence => kind == "S"
  | .view => kind == "v" | .materializedView => kind == "m" | .foreignTable => kind == "f"

def allowed : RelationSetting → List String
  | .rowSecurity .. | .rule .. => ["r","p"]
  | .replicaIdentity _ => ["r","p","m"]
  | .withoutOids | .trigger .. => ["r","p","f"]
  | .logged _ => ["r","p","S"]
  | .statistics .. => ["r","p","f","m","i","I"]
  | .storage .. | .compression .. => ["r","p","f","m"]

def recurse : RelationSetting → Bool
  | .statistics .. | .storage .. | .compression .. | .trigger .. => true | _ => false

/-- A persistence rewrite of a plain index changes the index relation as
well. A partial, expression, inherited, missing or inconsistent index needs
more facts. The relation projection must identify every physical key. -/
private def plainIndex (s : State) (parent : Relation) (i : Index) : Bool := Id.run do
  if i.expressions || i.isPartial || i.keys.isEmpty then return false
  let some row := s.relations.find? (fun r => r.schema == parent.schema && r.name == i.name)
    | return false
  return row.kind == "i" && !row.systemProtected && !row.hasChildren &&
    row.persistence == parent.persistence && row.columns.length == i.keys.length &&
    i.keys.all (fun n => parent.columns.any (·.ordinal == n)) &&
    row.columns.all (fun c => !c.indexExpression && c.ordinal ≤ i.keys.length) &&
    s.relations.all (fun r => r.schema != parent.schema || r.name == parent.name ||
      !r.indexes.any (·.name == i.name))

def persistence (r : Relation) (logged : Bool) (catalog : Option State := none) : Except Error String := do
  let code := if logged then "p" else "u"
  if r.persistence == code then return code
  if r.persistence == "t" then throw .table
  if !logged && r.published then throw .prerequisite
  if (logged && r.referencesUnlogged) || (!logged && r.referencedByLogged) then throw .table
  -- Direct sequence edits target only that sequence. Rewriting an owning
  -- table requires its complete set of registered sequence dependencies.
  unless ["r","S"].contains r.kind && !r.hasChildren do throw .outside
  if r.hasOwnedSequences && !(catalog.bind (·.sequenceLinks)).isSome then throw .outside
  unless r.indexes.isEmpty || catalog.any (fun s => r.indexes.all (plainIndex s r)) do throw .outside
  return code

def mode : EventEnable → String
  | .origin => "O" | .always => "A" | .replica => "R" | .disabled => "D"

def selected (t : Switch) : TriggerSelection → Bool
  | .all => true | .user => !t.internal | .named n => t.name == n

def setIdentity (r : Relation) (id : ReplicaIdentity) (catalog : Option State := none) :
    Except Error Relation := do
  let code ← match id with
    | .standard => pure "d" | .nothing => pure "n" | .full => pure "f"
    | .index n => do
      let some i := r.indexes.find? (·.name == n) | do
        -- Replica identity resolves in the table namespace. An existing
        -- non-index and another table's index are both wrong objects. Only
        -- a closed name with no relation row proves an absent index.
        let some s := catalog | throw .outside
        unless s.closedNames.contains n do throw .outside
        let some other := s.relations.find? (fun row => row.schema == r.schema && row.name == n)
          | throw .missingIndex
        if !["i","I"].contains other.kind ||
            s.relations.any (fun parent => parent.schema == r.schema && parent.name != r.name &&
              parent.indexes.any (·.name == n)) then throw .kind
        throw .outside
      unless i.unique do throw .kind
      unless i.immediate && !i.expressions && !i.isPartial do throw .feature
      unless i.notNull do throw .kind
      pure "i"
  return {r with identity := code, indexes := r.indexes.map (fun i => {i with replica := id == .index i.name})}

def findColumn (r : Relation) (c : StatisticColumn) : Except Error Column := do
  let out ← match c with
    | .named n =>
      if ["tableoid","xmin","cmin","xmax","cmax","ctid"].contains n then throw .outside
      pure (r.columns.find? (·.name == n))
    | .numbered i =>
      unless ["i","I"].contains r.kind do throw .feature
      pure (r.columns.find? (·.ordinal == i))
  let some a := out | throw .column
  return a

def updateColumn (r : Relation) (c : Column) := {r with columns := r.columns.map (fun (x : Column) => if x.ordinal == c.ordinal then c else x)}

def applyOne (s : State) (r : Relation) : RelationSetting → Except Error Relation
  | .rowSecurity true b => pure {r with forceSecurity := b}
  | .rowSecurity false b => pure {r with rowSecurity := b}
  | .withoutOids => pure r
  | .logged b => do return {r with persistence := ← persistence r b (some s)}
  | .trigger sel m => do
    let triggered := r.triggers.filter (selected · sel)
    if (sel matches .named _) && triggered.isEmpty then throw .unknown
    if !s.superuser && triggered.any (·.internal) then throw .privilege
    return {r with triggers := r.triggers.map (fun t => if selected t sel then {t with mode := mode m} else t)}
  | .rule n m => do
    unless r.rules.any (·.name == n) do throw .unknown
    return {r with rules := r.rules.map (fun t => if t.name == n then {t with mode := mode m} else t)}
  | .replicaIdentity id => setIdentity r id (some s)
  | .statistics c n => do
    if (c matches .numbered _) && !(["i","I"].contains r.kind) then throw .feature
    if n < -1 then throw .value
    let a ← findColumn r c
    if ["i","I"].contains r.kind && !a.indexExpression then throw .feature
    return updateColumn r {a with statistics := min n 10000}
  | .storage n strategy => do
    let a ← findColumn r (.named n)
    let code ← match strategy.map String.toLower with
      | none | some "default" => pure a.defaultStorage
      | some "plain" => pure "p" | some "extended" => pure "x" | some "external" => pure "e"
      | some "main" => pure "m" | _ => throw .value
    if a.defaultStorage == "p" && code != "p" then throw .feature
    return updateColumn r {a with storage := code}
  | .compression n method => do
    let a ← findColumn r (.named n)
    let code ← match method with
      | none | some "default" => pure ""
      | some m => do
        if a.defaultStorage == "p" then throw .feature
        if m == "pglz" then pure "p" else if m == "lz4" then
          if s.lz4 then pure "l" else throw .outside
        else throw .value
    return updateColumn r {a with compression := code}

/-- PostgreSQL propagates SET STORAGE and COMPRESSION to the first matching
    physical attribute of each index, including its included columns. -/
def propagateIndex (parent : Relation) (commands : List RelationSetting) (other : Relation)
    (rewrite : Bool := false) : Relation := Id.run do
  if other.schema != parent.schema then return other
  let some index := parent.indexes.find? (·.name == other.name) | return other
  let mut next := if rewrite then {other with persistence := parent.persistence} else other
  for cmd in commands do
    let field := match cmd with | .storage n _ => some (n,true) | .compression n _ => some (n,false) | _ => none
    if let some (n,storage) := field then
      if let some col := parent.columns.find? (·.name == n) then
        if let some pos := index.keys.idxOf? col.ordinal then
          next := {next with columns := next.columns.map fun a =>
            if a.ordinal != pos+1 then a else if storage then {a with storage := col.storage}
            else {a with compression := col.compression}}
  return next

/-- The ALTER statistics grammar action validates the signed int16 ordinal
before looking up the relation, even when IF EXISTS is written. -/
def invalidOrdinal (c : AlterRelationSettings) : Bool :=
  c.settings.any fun
    | .statistics (.numbered n) _ => n == 0 || n > 32767
    | _ => false

/-- Keep preparation in command order. For example, the first rewrite can
fail before a later command encounters an incompatible relation kind. -/
def prepare (s : State) (c : AlterRelationSettings) (r : Relation) (changing : Bool) :
    List RelationSetting → Except Error Bool
  | [] => .ok changing
  | cmd :: rest => do
    unless (allowed cmd).contains r.kind do throw .kind
    if r.hasChildren && c.relation.inheritance != .only && recurse cmd then throw .outside
    match cmd with
    | .logged b =>
      if changing then throw .feature
      prepare s c r ((← persistence r b (some s)) != r.persistence) rest
    | _ => prepare s c r changing rest

def applySettings (s : State) (c : AlterRelationSettings) : Except Error State := do
  let id := c.relation
  unless id.database.all (· == s.database) && id.schema.all s.usableSchemas.contains &&
      s.closedNames.contains id.name && !c.settings.isEmpty do throw .outside
  let path := (id.schema.map List.singleton).getD s.searchPath
  let some r := path.findSome? (fun ns => s.relations.find? fun r => r.name == id.name && r.schema == ns)
    | if c.ifExists then return s else throw .missing
  unless r.owned && !r.systemProtected do throw .privilege
  unless accepts c.kind r.kind do throw .kind
  let changing ← prepare s c r false c.settings
  let after ← c.settings.foldlM (applyOne s) r
  let propagate := fun (other : Relation) =>
    if other.name == r.name && other.schema == r.schema then after
    else if changing && s.sequenceLinks.any (fun links => links.any fun l =>
        l.schema == r.schema && l.table == r.name && other.schema == l.schema && other.name == l.sequence) then
      {other with persistence := after.persistence}
    else propagateIndex after c.settings other changing
  return {s with relations := s.relations.map propagate}

def change (s : State) (c : AlterRelationSettings) : Except Error State :=
  if invalidOrdinal c then .error .value else applySettings s c

structure Certificate (state : Option State) (cmd : AlterRelationSettings) where
  before : State
  after : State
  supplied : state = some before
  input : legal before = true
  transition : change before cmd = .ok after
  output : legal after = true

theorem no_certificate_of_failure {s : State} {cmd : AlterRelationSettings} {why : Error}
    (h : change s cmd = .error why) : ¬ Nonempty (Certificate (some s) cmd) := by
  rintro ⟨cert⟩
  have same : s = cert.before := Option.some.inj cert.supplied
  have ht := cert.transition
  rw [← same, h] at ht
  contradiction

theorem no_certificate_of_invalid_ordinal (state : Option State) (cmd : AlterRelationSettings)
    (invalid : invalidOrdinal cmd = true) : ¬ Nonempty (Certificate state cmd) := by
  rintro ⟨c⟩
  have h := c.transition
  simp [change, invalid] at h

/-- Necessary conditions on a present target. An ordinal identifies an
index expression. Storage accepts case-insensitive names, compression
uses exact method names and can additionally depend on build options. -/
def possibleValue (k : String) : RelationSetting → Bool
  | .statistics col n => (match col with
    | .numbered _ => ["i","I"].contains k
    | .named _ => true) && n >= -1
  | .storage _ strategy =>
    (strategy.map String.toLower).all fun x => ["plain","extended","external","main","default"].contains x
  | .compression _ method => method.all fun x => ["pglz","lz4","default"].contains x
  | _ => true

def eligibleKinds (c : AlterRelationSettings) : List String :=
  match c.settings with
  | [] => []
  | head :: tail =>
    (allowed head).filter fun k =>
      accepts c.kind k && tail.all (fun cmd => (allowed cmd).contains k) &&
        c.settings.all (possibleValue k)

def impossible (c : AlterRelationSettings) : Bool :=
  !c.ifExists && (eligibleKinds c).isEmpty

private theorem prepare_kinds {s : State} {c : AlterRelationSettings} {r : Relation}
    {changing result : Bool} {cmds : List RelationSetting}
    (ok : prepare s c r changing cmds = .ok result) :
    cmds.all (fun cmd => (allowed cmd).contains r.kind) = true := by
  induction cmds generalizing changing with
  | nil => rfl
  | cons cmd rest ih =>
    simp only [prepare] at ok
    rw [List.all_cons, Bool.and_eq_true]
    split at ok
    next h =>
      refine ⟨h, ?_⟩
      split at ok
      · contradiction
      split at ok
      · split at ok
        · contradiction
        simp only [Bind.bind, Except.bind] at ok
        split at ok
        · contradiction
        · exact ih ok
      · exact ih ok
    · contradiction

private theorem action_success {s : State} {r out : Relation} {cmd : RelationSetting}
    (ok : applyOne s r cmd = .ok out) :
    possibleValue r.kind cmd = true ∧ out.kind = r.kind := by
  cases cmd <;> simp only [applyOne, possibleValue, setIdentity, Bind.bind, Except.bind,
    pure, Except.pure, true_and, throw, throwThe, MonadExceptOf.throw] at ok ⊢
  all_goals
    repeat' first | contradiction | (cases ok; rfl) | split at ok
  all_goals
    cases ok
    simp_all only [Option.all, updateColumn]
    simp_all <;> grind

private theorem actions_success {s : State} {r out : Relation} {cmds : List RelationSetting}
    (ok : cmds.foldlM (applyOne s) r = .ok out) : cmds.all (possibleValue r.kind) = true := by
  induction cmds generalizing r with
  | nil => rfl
  | cons cmd rest ih =>
    simp only [List.foldlM_cons, Bind.bind, Except.bind] at ok
    split at ok
    · contradiction
    next x h =>
      obtain ⟨first, kind⟩ := action_success h
      have tail := ih ok
      rw [kind] at tail
      simp only [List.all_cons, first, tail, Bool.and_self]

private theorem eligible_of_success {c : AlterRelationSettings} {s out : State}
    (required : c.ifExists = false) (ok : applySettings s c = .ok out) :
    ∃ r ∈ s.relations, r.name = c.relation.name ∧ r.kind ∈ eligibleKinds c := by
  simp only [applySettings, required, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
    pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  repeat' first | contradiction | split at ok
  rename_i guard _ row located _ accepted _ _ prepared _ _ applied
  obtain ⟨_, _, _, _, found, _⟩ := List.findSome?_eq_some_iff.mp located
  refine ⟨row, List.mem_of_find?_eq_some found,
    by have hd := List.find?_some found; simp only [Bool.and_eq_true] at hd; exact eq_of_beq hd.1, ?_⟩
  have kinds := prepare_kinds prepared
  have values := actions_success applied
  cases eq : c.settings with
  | nil => simp [eq] at guard
  | cons head tail =>
    rw [eq, List.all_cons, Bool.and_eq_true] at kinds
    simp only [eligibleKinds, eq, List.mem_filter, Bool.and_eq_true]
    exact ⟨List.contains_iff_mem.mp kinds.1, ⟨accepted, kinds.2⟩, eq ▸ values⟩

/-- No completion of the catalog admits the command in this profile.
With IF EXISTS, an absent target can still make the command a no-op. -/
theorem no_certificate_of_impossible (state : Option State) (cmd : AlterRelationSettings)
    (excluded : impossible cmd = true) : ¬ Nonempty (Certificate state cmd) := by
  rintro ⟨cert⟩
  simp only [impossible, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at excluded
  have ok := cert.transition
  unfold change at ok
  split at ok
  · contradiction
  obtain ⟨_, _, _, member⟩ := eligible_of_success excluded.1 ok
  simp [excluded.2] at member

end SQLean.RelationSettingsContract
