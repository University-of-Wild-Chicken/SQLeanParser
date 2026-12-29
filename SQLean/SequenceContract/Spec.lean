import SQLean.SequenceContract.Parameters
import SQLean.DatabaseContract.Spec
import SQLean.NominalContract.Spec

namespace SQLean.SequenceContract
open Advanced NominalContract
def profileName := "sqlean-pg16-sequence-ddl-v0.1"

structure TableOwner where
  id : Identity
  owner : Name
  deriving Repr, BEq, DecidableEq

structure OwnedColumn where
  id : Identity
  column : Name
  deriving Repr, BEq, DecidableEq

structure Row where
  id : Identity
  owner : Name
  params : Parameters
  ownedBy : Option OwnedColumn
  identity : Bool
  persistence : TablePersistence := .permanent
  deriving Repr, BEq, DecidableEq

/-- closedNames identifies the relation names for which typeCatalog.relations contains
all identities in the inspected namespaces. CREATE and USAGE lists are effective for actor. -/
structure Inventory where
  actor : Name
  closedNames : List Name
  createSchemas : List Name
  usageSchemas : List Name
  defaultAclSchemas : List Name
  tables : List TableOwner
  entries : List Row
  /-- Physical namespace of this backend and its effective TEMP database privilege. -/
  tempNamespace : Option Name := none
  tempPrivilege : Bool := false
  /-- For these spellings all matching type identities on the effective path
  and in registered usable schemas are included in the nominal snapshot. -/
  closedTypeNames : List Name := []
  deriving Repr, BEq, DecidableEq

structure State where
  roles : RoleContract.State
  types : Snapshot
  sequences : Inventory
  deriving Repr, BEq

def tableAt (tables : Advanced.Catalog) (id : Identity) :=
  tables.find? fun t => t.schema == some id.schema && t.name == id.name

def ownerAt (s : State) (id : Identity) := s.sequences.tables.find? (·.id == id)

def referenceOK (s : State) (tables : Advanced.Catalog) (id : Identity) (owner : Name) (c : OwnedColumn) :=
  id.schema == c.id.schema && (ownerAt s c.id).any (·.owner == owner) &&
    (tableAt tables c.id).any (fun t => t.columns.any (·.name == c.column))

def State.legal (s : State) (tables : Advanced.Catalog) : Bool := Id.run do
  let a := s.sequences
  let ids := a.entries.map (·.id) ++ a.tables.map (·.id)
  let nsKnown := fun n => s.roles.schema.namespaces.any (·.name == n)
  let tableIds := tables.map (·.identity)
  return s.roles.wellFormed && decide (WellFormed s.types) && s.roles.schema.currentUser == a.actor &&
    a.tempNamespace.all (fun ns => ns.startsWith "pg_temp_" && (ns.drop 8).toString.toNat?.isSome && nsKnown ns &&
      s.types.closedNamespaces.contains ns) &&
    a.closedTypeNames.Nodup && a.closedTypeNames.all nameOK &&
    a.closedNames.Nodup && a.closedNames.all nameOK && a.createSchemas.Nodup && a.usageSchemas.Nodup &&
    a.createSchemas.all nsKnown && a.usageSchemas.all nsKnown && a.defaultAclSchemas.Nodup &&
    a.defaultAclSchemas.all nsKnown && tableIds.Nodup &&
    ids.Nodup && ids.all s.types.relations.contains &&
    s.types.relations.all (fun id => !a.closedNames.contains id.name || nsKnown id.schema) &&
    tables.all (fun t => !a.closedNames.contains t.name ||
      t.schema.any (fun ns => s.types.relations.contains ⟨ns,t.name⟩)) &&
    a.tables.all (fun t => s.roles.schema.roles.contains t.owner && (tableAt tables t.id).isSome) &&
    a.entries.all (fun r => s.roles.schema.roles.contains r.owner && r.params.legal &&
      (r.persistence != .temporary || a.tempNamespace == some r.id.schema) &&
      (!r.identity || r.ownedBy.isSome) && r.ownedBy.all (referenceOK s tables r.id r.owner))

def findRelation (s : State) (ref : SequenceName) : Option Identity :=
  ((ref.schema.map List.singleton).getD s.types.searchPath).findSome? fun ns =>
    s.types.relations.find? (· == ⟨ns,ref.name⟩)

def creationId (s : State) (ref : SequenceName) :=
  (ref.schema.orElse (fun _ => s.types.creationSchema)).map fun ns => Identity.mk ns ref.name

def closed (s : State) (ref : SequenceName) := s.sequences.closedNames.contains ref.name &&
  ref.schema.all (fun n => !n.startsWith "pg_" && n != "information_schema")

def missingSchema (s : State) (ref : SequenceName) :=
  ref.schema.any fun ns => !s.roles.schema.namespaces.any (·.name == ns)

def usable (s : State) (ref : SequenceName) := ref.schema.all s.sequences.usageSchemas.contains

def creatable (s : State) (id : Identity) := s.sequences.createSchemas.contains id.schema &&
  !id.schema.startsWith "pg_" && id.schema != "information_schema" &&
  s.types.closedNamespaces.contains id.schema && nameOK id.name

def createNamespace (s : State) (ref : SequenceName) (kind : TablePersistence) : Option Identity :=
  if kind == .temporary then do
    let ns ← s.sequences.tempNamespace
    guard (ref.schema.all fun written => written == ns || written == "pg_temp")
    return ⟨ns,ref.name⟩
  else creationId s ref

def createAllowed (s : State) (id : Identity) (kind : TablePersistence) : Bool :=
  if kind == .temporary then s.sequences.tempPrivilege && s.sequences.tempNamespace == some id.schema && nameOK id.name
  else creatable s id

def creationLookupClosed (s : State) (ref : SequenceName) (kind : TablePersistence) : Bool :=
  if kind == .temporary then s.sequences.closedNames.contains ref.name else closed s ref

inductive OptionIssue where
  | duplicate | standaloneName | standaloneLogging | literal | overflow | bounds
  deriving BEq, DecidableEq, Repr

/-- The initial option scan rejects the first repeated key or misplaced
identity option before attempting type resolution or any numeric conversion. -/
def scanIssue (seen : List Nat) : List SequenceOption → Option OptionIssue
  | [] => none
  | .logged _ :: _ => some .standaloneLogging
  | .sequenceName _ :: _ => some .standaloneName
  | opt :: rest =>
    let key := optionKey opt
    if seen.contains key then some .duplicate else scanIssue (key :: seen) rest

private def inputIssue (opts : List SequenceOption) (representative : SequenceOption) : Option OptionIssue := do
  let opt ← opts.find? (fun o => optionKey o == optionKey representative)
  if let .numericLiteral _ raw := opt then
    -- The PostgreSQL scanner has already normalized digit separators.
    -- An overflowing decimal accumulator fails before trailing junk.
    let body := if raw.startsWith "-" then (raw.drop 1).toString else raw
    let digits := body.toList.takeWhile Char.isDigit
    let head := String.ofList digits.dropLast
    if head.toNat?.any (· > 922337203685477580) then return .overflow
    return .literal
  guard (!numberInRange opt)
  return .overflow

/-- PostgreSQL 16 init_params processes values by key after resolving AS.
Bound checks are interleaved with the conversions. In particular a bad
increment is detected before the spelling of CACHE is examined. -/
def parameterIssue (old : Option Parameters) (opts : List SequenceOption) : Option OptionIssue := Id.run do
  let p := parameters old opts
  if let some e := inputIssue opts (.increment 0) then return some e
  if p.increment == 0 then return some .bounds
  if let some e := inputIssue opts (.maximum none) then return some e
  if p.max < lower p.type || p.max > upper p.type then return some .bounds
  if let some e := inputIssue opts (.minimum none) then return some e
  if p.min < lower p.type || p.min ≥ p.max then return some .bounds
  if let some e := inputIssue opts (.start 0) then return some e
  if p.start < p.min || p.start > p.max then return some .bounds
  if let some e := inputIssue opts (.restart none) then return some e
  if p.last < p.min || p.last > p.max then return some .bounds
  if let some e := inputIssue opts (.cache 0) then return some e
  return if p.cache ≤ 0 then some .bounds else none

def regularOption : SequenceOption → Bool
  | .numericLiteral .. | .asNamed _ | .asInterval _ | .ownedName _ | .logged _ | .sequenceName _ => false
  | _ => true

def ownedOption (opts : List SequenceOption) :=
  opts.findSome? fun o => match o with | .owned c => some c | _ => none

inductive Ownership (s : State) (tables : Advanced.Catalog) (id : Identity) (owner : Name)
    (old : Option OwnedColumn) : Option (Option SequenceColumn) → Option OwnedColumn → Prop where
  | preserve : Ownership s tables id owner old none old
  | detach : Ownership s tables id owner old (some none) none
  | attach (complete : closed s req.table = true) (usage : usable s req.table = true)
      (resolved : findRelation s req.table = some tableId)
      (column : referenceOK s tables id owner ⟨tableId,req.column⟩ = true) :
      Ownership s tables id owner old (some (some req)) (some ⟨tableId,req.column⟩)

structure CreationGrants where
  target : Identity
  owner : Name
  grantees : List Name
  deriving Repr, BEq, DecidableEq

def granteesFor (s : State) (id : Identity) (policy : Option CreationGrants) : Option (List Name) := do
  match policy with
  | none => guard (s.sequences.defaultAclSchemas.contains id.schema); return []
  | some p =>
    guard (p.target == id && p.owner == s.sequences.actor && p.grantees.all s.roles.schema.roles.contains)
    return p.grantees

def created (s : State) (row : Row) (grantees : List Name := []) : State :=
  {roles := grantees.foldl DatabaseContract.ownerDependency (DatabaseContract.ownerDependency s.roles row.owner)
   types := {s.types with relations := s.types.relations ++ [row.id]}
   sequences := {s.sequences with entries := s.sequences.entries ++ [row]}}

def changed (s : State) (row : Row) : State :=
  {s with sequences := {s.sequences with entries := s.sequences.entries.map fun r => if r.id == row.id then row else r}}

/-- A new temporary sequence can hide another ordinary sequence when the
backend's namespace is searched first. No unqualified table binding may
be displaced. Both counters and their qualified identities are retained. -/
def stableNames (s : State) (tables : Advanced.Catalog) (id : Identity) (kind : TablePersistence) :=
  !s.types.relations.any (·.name == id.name) ||
    (kind == .temporary && s.sequences.tempNamespace == some id.schema &&
      s.types.searchPath.head? == some id.schema && !tables.any (·.name == id.name) &&
      s.types.relations.all (fun r => r.name != id.name || s.sequences.entries.any (·.id == r)))

def integerAlias? : Name → Option SequenceType
  | "int2" => some .smallint | "int4" => some .integer | "int8" => some .bigint
  | _ => none

def hasAlias : SequenceOption → Bool
  | .asNamed [n] => (integerAlias? n).isSome
  | _ => false

/-- Unqualified int2, int4 and int8 are ordinary type names. A temporary
type, including an enum, can hide a built-in on the effective lookup path. -/
def shadowed (s : State) (n : Name) : Bool :=
  (s.types.searchPath.takeWhile (· != "pg_catalog")).any fun ns =>
    s.types.otherTypes.contains ⟨ns,n⟩ || s.types.enums.any (·.id == ⟨ns,n⟩)

def bindAlias (s : State) : SequenceOption → SequenceOption
  | opt@(.asNamed [n]) =>
    if (s.sequences.closedTypeNames.contains n || s.types.searchPath.head? == some "pg_catalog") &&
        !shadowed s n then
      ((integerAlias? n).map SequenceOption.asType).getD opt
    else opt
  | opt => opt

def boundOptions (s : State) (opts : List SequenceOption) :=
  if opts.any hasAlias then opts.map (bindAlias s) else opts

inductive TransitionWith (grants : Option CreationGrants) (s : State) (tables : Advanced.Catalog) (actor : RoleContract.Entry) : SequenceDDL → State → Prop where
  | create {id : Identity} {cond : Bool} (complete : creationLookupClosed s ref kind = true) (resolved : createNamespace s ref kind = some id) (eligible : createAllowed s id kind = true)
      (fresh : ¬ s.types.relations.contains id = true) (typeFresh : !s.types.enums.any (·.id == id) && !s.types.otherTypes.contains id)
      (defaultAcl : granteesFor s id grants = some recipients)
      (visibility : stableNames s tables id kind = true)
      (options : (boundOptions s opts).all regularOption = true) (unique : ((boundOptions s opts).map optionKey).Nodup)
      (bounds : (parameters none (boundOptions s opts)).legal = true)
      (dep : Ownership s tables id actor.name none (ownedOption opts) owned) :
      TransitionWith grants s tables actor ⟨true,cond,ref,opts,kind⟩ (created s ⟨id,actor.name,parameters none (boundOptions s opts),owned,false,kind⟩ recipients)
  | exists {id : Identity} (complete : creationLookupClosed s ref kind = true) (resolved : createNamespace s ref kind = some id) (eligible : createAllowed s id kind = true)
      (occupied : s.types.relations.contains id = true) : TransitionWith grants s tables actor ⟨true,true,ref,opts,kind⟩ s
  | missingNamespace (complete : closed s ref = true) (unknown : missingSchema s ref = true)
      (absent : findRelation s ref = none) (nonempty : opts ≠ []) :
      TransitionWith grants s tables actor ⟨false,true,ref,opts,.permanent⟩ s
  | missing (complete : closed s ref = true) (usage : usable s ref = true)
      (absent : findRelation s ref = none) (nonempty : opts ≠ []) : TransitionWith grants s tables actor ⟨false,true,ref,opts,.permanent⟩ s
  | alter {r : Row} {cond : Bool} (complete : closed s ref = true) (usage : usable s ref = true) (resolved : findRelation s ref = some r.id)
      (bound : r ∈ s.sequences.entries) (ordinary : r.identity = false)
      (owner : DatabaseContract.canOwn s.roles actor r.owner = true) (nonempty : opts ≠ [])
      (options : (boundOptions s opts).all regularOption = true) (unique : ((boundOptions s opts).map optionKey).Nodup)
      (bounds : (parameters (some r.params) (boundOptions s opts)).legal = true)
      (dep : Ownership s tables r.id r.owner r.ownedBy (ownedOption opts) owned) :
      TransitionWith grants s tables actor ⟨false,cond,ref,opts,.permanent⟩ (changed s {r with params := parameters (some r.params) (boundOptions s opts), ownedBy := owned})

/-- A name collision cannot bypass parameter validation unless the CREATE
statement has an IF NOT EXISTS clause. -/
theorem TransitionWith.unconditional
    (h : TransitionWith grants s tables actor ⟨true,false,ref,opts,kind⟩ out) :
    (boundOptions s opts).all regularOption = true ∧ ((boundOptions s opts).map optionKey).Nodup ∧
      (parameters none (boundOptions s opts)).legal = true := by
  cases h with
  | create _ _ _ _ _ _ _ options unique bounds _ => exact ⟨options,unique,bounds⟩

/-- No existence guard evaluates the options of a skipped command. -/
theorem TransitionWith.occupied {id : Identity}
    (h : TransitionWith grants s tables actor ⟨true,true,ref,opts,kind⟩ out)
    (ns : createNamespace s ref kind = some id)
    (used : s.types.relations.contains id = true) : out = s := by
  cases h with
  | create _ resolved _ fresh _ _ _ _ _ _ _ =>
    have same := Option.some.inj (resolved.symm.trans ns)
    cases same
    exact (fresh used).elim
  | _ => rfl

theorem TransitionWith.absent
    (h : TransitionWith grants s tables actor ⟨false,true,ref,opts,.permanent⟩ out)
    (missing : findRelation s ref = none) : out = s := by
  cases h with
  | alter _ _ resolved _ _ _ _ _ _ _ _ => simp [missing] at resolved
  | _ => rfl

abbrev Transition (s : State) (tables : Advanced.Catalog) (actor : RoleContract.Entry) (cmd : SequenceDDL)
    (out : State) (grants : Option CreationGrants := none) := TransitionWith grants s tables actor cmd out

structure Certificate (tables : Advanced.Catalog) (schemas : Option SchemaContract.Context)
    (roles : Option RoleContract.Catalog) (types : Option Snapshot) (sequences : Option Inventory) (cmd : SequenceDDL) (grants : Option CreationGrants := none) where
  before : State
  schemaSupplied : schemas = some before.roles.schema
  rolesSupplied : roles = some before.roles.roles
  typesSupplied : types = some before.types
  sequencesSupplied : sequences = some before.sequences
  environment : before.legal tables = true
  actor : RoleContract.Entry
  session : before.roles.lookup before.sequences.actor = some actor
  output : State
  valid : Transition before tables actor cmd output grants
  successor : output.legal tables = true

end SQLean.SequenceContract
