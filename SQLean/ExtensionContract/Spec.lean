import SQLean.CommentContract.Spec

namespace SQLean.ExtensionContract
open Advanced

def profileName := "sqlean-pg16-extension-v0.1"

structure VersionControl where
  version : String
  namespaceName : Option Name
  relocatable : Bool
  superuser : Bool
  trusted : Bool
  requires : List Name
  comment : Option String
  deriving Repr, BEq, DecidableEq, Inhabited

structure Script where
  fromVersion : Option String
  toVersion : String
  source : String
  deriving Repr, BEq, DecidableEq, Inhabited

structure Package where
  name : Name
  defaultVersion : Option String
  versions : List VersionControl
  scripts : List Script
  deriving Repr, BEq, DecidableEq, Inhabited

structure Configuration where
  tableOid : Nat
  condition : String
  deriving Repr, BEq, DecidableEq, Inhabited

structure Installed where
  name : Name
  owner : Name
  schema : Name
  version : String
  relocatable : Bool
  requires : List Name
  comment : Option String
  config : List Configuration
  deriving Repr, BEq, DecidableEq, Inhabited

structure Acl where
  subId : Nat
  items : List String
  deriving Repr, BEq, DecidableEq, Inhabited

structure Member where
  object : CommentContract.Object
  extension : Option Name
  acl : List Acl
  initialAcl : List Acl
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  database : Name
  actor : Name
  superuser : Bool
  databaseCreate : Bool
  ownedRoles : List Name
  schemas : List Name
  creationSchema : Option Name
  usableSchemas : List Name
  searchPath : List Name
  closedPackages : List Name
  packages : List Package
  installed : List Installed
  closedObjects : List Name
  objects : List Member
  deriving Repr, BEq, DecidableEq, Inhabited

def filePart (n : String) := !n.isEmpty && !n.contains "--" && !n.startsWith "-" && !n.endsWith "-" &&
  !n.contains "/" && !n.contains (Char.ofNat 0)

def idOk := SchemaContract.catalogName

def supportedKind : CommentKind → Bool
  | .table | .view | .materializedView | .sequence | .foreignTable | .schema => true
  | _ => false

def owns (s : State) (n : Name) := s.superuser || s.actor == n || s.ownedRoles.contains n

def canRun (s : State) (v : VersionControl) := !v.superuser || s.superuser || (v.trusted && s.databaseCreate)

def scriptIsEmpty (sql : String) := sql.toList.all (fun c => [' ','\t','\r','\n'].contains c)

def legal (s : State) := Id.run do
  let names := s.installed.map (·.name)
  let objOk := fun (m : Member) => Id.run do
    let o := m.object
    let rel := o.catalog == .pgClass
    let aclOk := fun (a : Acl) => a.subId == 0 || (rel && o.columns.any (fun c => c.number == Int.ofNat a.subId))
    return (rel || o.catalog == .pgNamespace) && 0 < o.oid && o.oid < 4294967296 && idOk o.name &&
      o.owner.any idOk && o.schema.isSome == rel && o.schema.all s.schemas.contains && (rel || s.schemas.contains o.name) &&
      o.relkind.isSome == rel && (m.acl.map (·.subId)).Nodup && (m.initialAcl.map (·.subId)).Nodup &&
      (m.acl ++ m.initialAcl).all aclOk && m.extension.all names.contains && (m.extension.isSome || m.initialAcl.isEmpty)
  return idOk s.database && idOk s.actor && s.ownedRoles.all idOk && s.schemas.Nodup && s.schemas.all idOk &&
    s.usableSchemas.all s.schemas.contains && s.searchPath.Nodup && s.searchPath.all s.usableSchemas.contains &&
    s.creationSchema.all s.schemas.contains && (s.packages.map (·.name)).Nodup && s.closedPackages.all filePart &&
    s.packages.all (fun p => filePart p.name && p.defaultVersion.all filePart && (p.versions.map (·.version)).Nodup &&
      (p.scripts.map (fun f => (f.fromVersion,f.toVersion))).Nodup && p.versions.all (fun v => filePart v.version &&
        v.namespaceName.all idOk && (!v.relocatable || v.namespaceName.isNone) && v.requires.Nodup && !v.requires.contains p.name) &&
      p.scripts.all (fun f => f.fromVersion.all filePart && filePart f.toVersion && f.fromVersion != some f.toVersion &&
        p.versions.any (·.version == f.toVersion))) &&
    names.Nodup && s.installed.all (fun e => filePart e.name && filePart e.version && idOk e.owner &&
      s.schemas.contains e.schema && e.requires.all names.contains && (e.config.map (·.tableOid)).Nodup) &&
    s.closedObjects.all idOk && s.schemas.all (fun n => !s.closedObjects.contains n ||
      s.objects.any (fun m => m.object.catalog == .pgNamespace && m.object.name == n)) &&
    s.installed.all (fun e => e.config.all (fun cfg => s.objects.all (fun m => m.object.catalog != .pgClass ||
      m.object.oid != cfg.tableOid || m.extension == some e.name))) &&
    (s.objects.map (fun m => (m.object.catalog,m.object.schema,m.object.name))).Nodup &&
    (s.objects.map (fun m => (m.object.catalog,m.object.oid))).Nodup && s.objects.all objOk

def schemas (os : List ExtensionOption) := os.filterMap fun o => match o with | .schema n => some n | _ => none
def versions (os : List ExtensionOption) := os.filterMap fun o => match o with | .version v => some v | _ => none
def uniqueOptions (os : List ExtensionOption) := (schemas os).length ≤ 1 && (versions os).length ≤ 1 && os.count .cascade ≤ 1
def requested (p : Package) (vs : List String) := vs.head? <|> p.defaultVersion

def resolve (s : State) (k : CommentKind) (r : ConstraintRef) :=
  let path := if k == .schema then [none] else if r.schema.isSome then [r.schema] else s.searchPath.map some
  path.findSome? fun ns => s.objects.find? (fun m => m.object.catalog == CommentContract.classOf k &&
    m.object.name == r.name && m.object.schema == ns)

def changeMember (s : State) (e : Installed) (m : Member) (add : Bool) : State :=
  let objects := s.objects.map fun obj => if obj == m then
    {m with extension := if add then some e.name else none, initialAcl := if add then m.acl else []} else obj
  let extensions := s.installed.map fun old => if !add && old.name == e.name && m.object.catalog == .pgClass then
    {old with config := old.config.filter (·.tableOid != m.object.oid)} else old
  {s with objects := objects, installed := extensions}

def added (s : State) (p : Package) (v : VersionControl) (schema : Name) : State :=
  {s with installed := s.installed ++ [⟨p.name,s.actor,schema,v.version,v.relocatable,v.requires,
    v.comment.bind (fun c => if c.isEmpty then none else some c),[]⟩]}

def upgraded (s : State) (e : Installed) (v : VersionControl) : State :=
  {s with installed := s.installed.map (fun x => if x.name == e.name then
    {x with relocatable := v.relocatable, version := v.version, requires := v.requires} else x)}

/-- Direct install or direct single update. A script's literal contents establish its empty SQL effect. -/
structure ScriptStep (s : State) (p : Package) (old : Option String) (v : VersionControl) : Prop where
  control : v ∈ p.versions
  script : ∃ f ∈ p.scripts, f.fromVersion = old ∧ f.toVersion = v.version ∧ scriptIsEmpty f.source = true
  auth : canRun s v = true
  requires : v.requires.all (fun n => s.installed.any (·.name == n)) = true

inductive Transition (s : State) : ExtensionDDL → State → Prop where
  | existing (e : Installed) (found : e ∈ s.installed) : Transition s ⟨e.name,.create true os⟩ s
  | create (package : p ∈ s.packages) (newName : s.installed.any (·.name == p.name) = false)
      (options : uniqueOptions os = true) (version : requested p (versions os) = some v.version)
      (namespaceExists : (schemas os).all s.schemas.contains = true)
      (fixed : v.namespaceName.isNone || (schemas os).all (fun n => v.namespaceName == some n) || os.contains .cascade)
      (chosen : (v.namespaceName <|> (schemas os).head? <|> s.creationSchema) = some ns) (known : ns ∈ s.schemas)
      (install : ScriptStep s p none v) : Transition s ⟨p.name,.create guarded os⟩ (added s p v ns)
  | current (installed : e ∈ s.installed) (owner : owns s e.owner = true) (package : p ∈ s.packages)
      (same : p.name = e.name) (options : vs.length ≤ 1) (version : requested p vs = some e.version) :
      Transition s ⟨e.name,.update vs⟩ s
  | update (installed : e ∈ s.installed) (owner : owns s e.owner = true) (package : p ∈ s.packages)
      (same : p.name = e.name) (options : vs.length ≤ 1) (version : requested p vs = some v.version)
      (run : ScriptStep s p (some e.version) v) : Transition s ⟨e.name,.update vs⟩ (upgraded s e v)
  | member (installed : e ∈ s.installed) (owner : owns s e.owner = true) (profiled : supportedKind k = true)
      (pathShape : (r.database.isNone || r.schema.isSome) && (k != .schema || r.schema.isNone))
      (localDb : r.database.all (· == s.database) = true) (schemaAccess : r.schema.all s.usableSchemas.contains = true)
      (closed : r.name ∈ s.closedObjects) (bound : resolve s k r = some m)
      (kind : CommentContract.correctKind k m.object = true) (ordinary : 16384 ≤ m.object.oid)
      (authorized : m.object.owner.any (owns s) = true) (prior : m.extension = (if add then none else some e.name))
      (acyclic : !(add && k == .schema && r.name == e.schema)) :
      Transition s ⟨e.name,.member add k r⟩ (changeMember s e m add)

structure Certificate (s : State) (cmd : ExtensionDDL) where
  beforeValid : legal s = true
  after : State
  step : Transition s cmd after
  afterValid : legal after = true

end SQLean.ExtensionContract
