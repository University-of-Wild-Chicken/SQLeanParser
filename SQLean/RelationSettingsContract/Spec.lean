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

structure State where
  database : String
  searchPath : List Name
  usableSchemas : List Name
  superuser : Bool
  lz4 : Bool
  closedNames : List Name
  relations : List Relation
  deriving Repr, BEq, Inhabited

def storageCodes := ["p","e","m","x"]
def legal (s : State) :=
  !s.database.isEmpty && s.searchPath.Nodup && s.searchPath.all s.usableSchemas.contains && s.closedNames.Nodup &&
  (s.relations.map fun r => (r.schema,r.name)).Nodup && s.relations.all (fun r => s.closedNames.contains r.name &&
    ["p","u","t"].contains r.persistence && ["d","n","f","i"].contains r.identity &&
    (r.indexes.filter (·.replica)).length == (r.identity == "i").toNat &&
    (r.columns.map (·.ordinal)).Nodup && (r.columns.map (·.name)).Nodup && (r.indexes.map (·.name)).Nodup &&
    r.columns.all (fun c => c.ordinal > 0 && -1 ≤ c.statistics && c.statistics ≤ 10000 &&
      storageCodes.contains c.storage && storageCodes.contains c.defaultStorage && ["","p","l"].contains c.compression) &&
    [r.rules,r.triggers].all (fun xs => (xs.map (·.name)).Nodup && xs.all (fun x => ["O","R","A","D"].contains x.mode)))

inductive Error where | outside | kind | privilege | missing | unknown | column | feature | value | table | prerequisite deriving Repr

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

def persistence (r : Relation) (logged : Bool) : Except Error String := do
  let code := if logged then "p" else "u"
  if r.persistence == code then return code
  if r.persistence == "t" then throw .table
  if !logged && r.published then throw .prerequisite
  if (logged && r.referencesUnlogged) || (!logged && r.referencedByLogged) then throw .table
  -- A heap rewrite may propagate to its owned sequences, indexes and toast.
  -- The state projects registered relation rows; cross-relation rewrites need
  -- their own successor identities.
  unless r.kind == "r" && !r.hasChildren && !r.hasOwnedSequences && r.indexes.isEmpty do throw .outside
  return code

def mode : EventEnable → String
  | .origin => "O" | .always => "A" | .replica => "R" | .disabled => "D"

def selected (t : Switch) : TriggerSelection → Bool
  | .all => true | .user => !t.internal | .named n => t.name == n

def setIdentity (r : Relation) (id : ReplicaIdentity) : Except Error Relation := do
  let code ← match id with
    | .standard => pure "d" | .nothing => pure "n" | .full => pure "f"
    | .index n => do
      let some i := r.indexes.find? (·.name == n) | throw .outside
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
  | .logged b => do return {r with persistence := ← persistence r b}
  | .trigger sel m => do
    let triggered := r.triggers.filter (selected · sel)
    if (sel matches .named _) && triggered.isEmpty then throw .unknown
    if !s.superuser && triggered.any (·.internal) then throw .privilege
    return {r with triggers := r.triggers.map (fun t => if selected t sel then {t with mode := mode m} else t)}
  | .rule n m => do
    unless r.rules.any (·.name == n) do throw .unknown
    return {r with rules := r.rules.map (fun t => if t.name == n then {t with mode := mode m} else t)}
  | .replicaIdentity id => setIdentity r id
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
def propagateIndex (parent : Relation) (commands : List RelationSetting) (other : Relation) : Relation := Id.run do
  if other.schema != parent.schema then return other
  let some index := parent.indexes.find? (·.name == other.name) | return other
  let mut next := other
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

private def applySettings (s : State) (c : AlterRelationSettings) : Except Error State := do
  let id := c.relation
  unless id.database.all (· == s.database) && id.schema.all s.usableSchemas.contains &&
      s.closedNames.contains id.name && !c.settings.isEmpty do throw .outside
  let path := (id.schema.map List.singleton).getD s.searchPath
  let some r := path.findSome? (fun ns => s.relations.find? fun r => r.name == id.name && r.schema == ns)
    | if c.ifExists then return s else throw .missing
  unless r.owned && !r.systemProtected do throw .privilege
  unless accepts c.kind r.kind do throw .kind
  let mut changing := false
  for cmd in c.settings do
    unless (allowed cmd).contains r.kind do throw .kind
    if r.hasChildren && id.inheritance != .only && recurse cmd then throw .outside
    if let .logged b := cmd then
      if changing then throw .feature
      changing := (← persistence r b) != r.persistence
  let after ← c.settings.foldlM (applyOne s) r
  return {s with relations := s.relations.map (fun x => if x.name == r.name && x.schema == r.schema then after else propagateIndex after c.settings x)}

def change (s : State) (c : AlterRelationSettings) : Except Error State :=
  if invalidOrdinal c then .error .value else applySettings s c

structure Certificate (state : Option State) (cmd : AlterRelationSettings) where
  before : State
  after : State
  supplied : state = some before
  input : legal before = true
  transition : change before cmd = .ok after
  output : legal after = true
theorem no_certificate_of_invalid_ordinal (state : Option State) (cmd : AlterRelationSettings)
    (invalid : invalidOrdinal cmd = true) : ¬ Nonempty (Certificate state cmd) := by
  rintro ⟨c⟩
  have h := c.transition
  simp [change, invalid] at h

end SQLean.RelationSettingsContract
