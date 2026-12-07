import SQLean.CreateSchemaSyntax
import SQLean.SelectContract.Profile

namespace SQLean.SchemaContract
open Advanced

def profileName := "sqlean-pg16-create-schema-v0.1"

structure NamespaceEntry where
  name : Name
  owner : Name
  deriving Repr, BEq, DecidableEq

/-- Effective privileges on the current database for currentUser. settableRoles
contains the roles it can become (including transitive memberships with SET). -/
structure Context where
  roles : List Name
  sessionUser : Name
  currentUser : Name
  databaseCreate : Bool
  settableRoles : List Name
  namespaces : List NamespaceEntry
  deriving Repr, BEq, DecidableEq

def catalogName (n : Name) : Bool :=
  !n.isEmpty && n.utf8ByteSize ≤ 63 && !n.contains (Char.ofNat 0)

def ordinaryRole (n : Name) : Bool := catalogName n && n != "public" && n != "none"

def Context.wellFormed (ctx : Context) : Bool :=
  ctx.roles.all ordinaryRole && ctx.roles.Nodup && ctx.roles.contains ctx.sessionUser &&
    ctx.roles.contains ctx.currentUser && ctx.settableRoles.all ctx.roles.contains &&
    (ctx.namespaces.map (·.name)).Nodup &&
    ctx.namespaces.all (fun ns => catalogName ns.name && ctx.roles.contains ns.owner)

def roleOf (ctx : Context) (cmd : CreateSchema) : Option Name := Id.run do
  let auth := match cmd.target with
    | .named _ r => r
    | .authorization r => some r
  return match auth with
    | none | some .currentUser | some .currentRole => some ctx.currentUser
    | some .sessionUser => some ctx.sessionUser
    | some (.named n) => some n
    | some .publicRole => none

def schemaName (cmd : CreateSchema) (owner : Name) : Name :=
  match cmd.target with
  | .named n _ => n
  | .authorization _ => owner

structure Eligible (ctx : Context) (cmd : CreateSchema) (owner : Name) : Prop where
  inventory : ctx.wellFormed = true
  authorization : roleOf ctx cmd = some owner
  roleExists : owner ∈ ctx.roles
  canCreate : ctx.databaseCreate = true
  canSet : owner = ctx.currentUser ∨ owner ∈ ctx.settableRoles
  representable : catalogName (schemaName cmd owner) = true
  unreserved : (schemaName cmd owner).startsWith "pg_" = false

/-- A skipped statement preserves the exact namespace inventory, including the
prior owner's identity even when AUTHORIZATION specified someone else. -/
inductive Transition (ctx : Context) (cmd : CreateSchema) (owner : Name) :
    Bool → List NamespaceEntry → List SelectContract.OutputColumn → Prop where
  | created (eligible : Eligible ctx cmd owner)
      (absent : schemaName cmd owner ∉ ctx.namespaces.map NamespaceEntry.name) :
      Transition ctx cmd owner true (⟨schemaName cmd owner, owner⟩ :: ctx.namespaces) []
  | skipped (eligible : Eligible ctx cmd owner) (conditional : cmd.ifNotExists = true)
      (occupied : schemaName cmd owner ∈ ctx.namespaces.map NamespaceEntry.name) :
      Transition ctx cmd owner false ctx.namespaces []

structure Certificate (environment : Option Context) (cmd : CreateSchema) where
  before : Context
  supplied : environment = some before
  requestedOwner : Name
  created : Bool
  after : List NamespaceEntry
  valid : Transition before cmd requestedOwner created after []

end SQLean.SchemaContract
