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
    a.closedNames.Nodup && a.closedNames.all nameOK && a.createSchemas.Nodup && a.usageSchemas.Nodup &&
    a.createSchemas.all nsKnown && a.usageSchemas.all nsKnown && a.defaultAclSchemas.Nodup &&
    a.defaultAclSchemas.all nsKnown && tableIds.Nodup &&
    ids.Nodup && ids.all s.types.relations.contains &&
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

inductive TransitionWith (grants : Option CreationGrants) (s : State) (tables : Advanced.Catalog) (actor : RoleContract.Entry) : SequenceDDL → State → Prop where
  | create {id : Identity} {cond : Bool} (complete : creationLookupClosed s ref kind = true) (resolved : createNamespace s ref kind = some id) (eligible : createAllowed s id kind = true)
      (fresh : ¬ s.types.relations.contains id = true) (typeFresh : !s.types.enums.any (·.id == id) && !s.types.otherTypes.contains id)
      (defaultAcl : granteesFor s id grants = some recipients)
      (noShadow : s.types.relations.any (·.name == id.name) = false)
      (options : opts.all regularOption = true) (unique : (opts.map optionKey).Nodup) (bounds : (parameters none opts).legal = true)
      (dep : Ownership s tables id actor.name none (ownedOption opts) owned) :
      TransitionWith grants s tables actor ⟨true,cond,ref,opts,kind⟩ (created s ⟨id,actor.name,parameters none opts,owned,false,kind⟩ recipients)
  | exists {id : Identity} (complete : creationLookupClosed s ref kind = true) (resolved : createNamespace s ref kind = some id) (eligible : createAllowed s id kind = true)
      (occupied : s.types.relations.contains id = true) : TransitionWith grants s tables actor ⟨true,true,ref,opts,kind⟩ s
  | missing (complete : closed s ref = true) (usage : usable s ref = true)
      (absent : findRelation s ref = none) (nonempty : opts ≠ []) : TransitionWith grants s tables actor ⟨false,true,ref,opts,.permanent⟩ s
  | alter {r : Row} {cond : Bool} (complete : closed s ref = true) (usage : usable s ref = true) (resolved : findRelation s ref = some r.id)
      (bound : r ∈ s.sequences.entries) (ordinary : r.identity = false)
      (owner : DatabaseContract.canOwn s.roles actor r.owner = true) (nonempty : opts ≠ []) (options : opts.all regularOption = true) (unique : (opts.map optionKey).Nodup)
      (bounds : (parameters (some r.params) opts).legal = true)
      (dep : Ownership s tables r.id r.owner r.ownedBy (ownedOption opts) owned) :
      TransitionWith grants s tables actor ⟨false,cond,ref,opts,.permanent⟩ (changed s {r with params := parameters (some r.params) opts, ownedBy := owned})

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
