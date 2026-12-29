import SQLean.SelectContract.Profile

namespace SQLean.AlterObjectContract
open Advanced

def profileName := "sqlean-pg16-object-schema-dependencies-v0.1"

inductive Kind where
  | table | view | materializedView | foreignTable | sequence | index
  | function | procedure | trigger | rowType | arrayType | otherType | constraint
  deriving Repr, BEq, DecidableEq, Inhabited

def Kind.className : Kind → String
  | .function | .procedure => "pg_proc"
  | .trigger => "pg_trigger"
  | .rowType | .arrayType | .otherType => "pg_type"
  | .constraint => "pg_constraint"
  | _ => "pg_class"

/-- parent identifies the owning pg_class row for an index, owned sequence, attached
constraint or trigger, or a table's composite type and its implicit array. -/
structure Object where
  kind : Kind
  oid : Nat
  schema : Name
  name : Name
  owner : Name
  parent : Option Nat
  arguments : List String
  deriving Repr, DecidableEq, BEq, Inhabited

structure Dependency where
  catalog : String
  oid : Nat
  extensionName : Name
  deriving Repr, DecidableEq, BEq, Inhabited

structure State where
  database : Name
  actor : Name
  superuser : Bool
  ownedRoles : List Name
  schemas : List Name
  usable : List Name
  writable : List Name
  searchPath : List Name
  extensions : List Name
  objects : List Object
  dependencies : List Dependency
  deriving Repr, BEq, DecidableEq, Inhabited

def supportedArgument (t : DataType) : Option String := do
  guard t.modifierValues.isEmpty
  match t.name with
  | .int => return "integer"
  | .bigInt => return "bigint"
  | .smallInt => return "smallint"
  | .bool => return "boolean"
  | .text => return "text"
  | .varchar => return "character varying"
  | .numeric => return "numeric"
  | .uuid => return "uuid"
  | _ => none

def Object.key (o : Object) := (o.kind.className,o.oid)

def Object.nameKey (o : Object) :=
  (o.kind.className,o.schema,o.name,o.arguments,
    if [.trigger,.constraint].contains o.kind then o.parent else none)

def regular (s : Name) : Bool := !s.isEmpty && !s.toList.contains (Char.ofNat 0) && s.utf8ByteSize ≤ 63

def legal (s : State) : Bool :=
  regular s.database && regular s.actor && s.schemas.Nodup && s.schemas.all (fun n => regular n && !n.startsWith "pg_temp" && !n.startsWith "pg_toast") &&
  [s.ownedRoles,s.usable,s.writable,s.searchPath,s.extensions].all (fun xs => xs.Nodup && xs.all regular) &&
  s.ownedRoles.contains s.actor && s.usable.all s.schemas.contains && s.writable.all s.schemas.contains &&
  s.searchPath.all s.usable.contains && (s.objects.map Object.key).Nodup && (s.objects.map Object.nameKey).Nodup &&
  s.objects.all (fun o => o.oid ≥ 16384 && o.oid < 4294967296 && regular o.name && regular o.owner &&
    s.schemas.contains o.schema && (o.kind.className == "pg_proc" || o.arguments.isEmpty) &&
    o.arguments.all (["integer","bigint","smallint","boolean","text","character varying","numeric","uuid"].contains ·) &&
    (([.rowType,.arrayType,.index,.constraint,.trigger].contains o.kind || o.kind == .sequence) || o.parent.isNone) &&
    (![.rowType,.arrayType,.index,.constraint,.trigger].contains o.kind || o.parent.isSome) &&
    o.parent.all (fun id => s.objects.any (fun parent => parent.kind.className == "pg_class" &&
      parent.oid == id && [.table,.view,.materializedView,.foreignTable].contains parent.kind &&
      parent.schema == o.schema && parent.owner == o.owner))) &&
  s.objects.all (fun t => ![.table,.view,.materializedView,.foreignTable].contains t.kind ||
    (s.objects.any (fun o => o.kind == .rowType && o.parent == some t.oid && o.name == t.name) &&
     s.objects.any (fun o => o.kind == .arrayType && o.parent == some t.oid))) &&
  s.dependencies.Nodup && s.dependencies.all (fun d => s.extensions.contains d.extensionName &&
    s.objects.any (fun o => o.key == (d.catalog,d.oid) &&
      [.function,.procedure,.trigger,.materializedView,.index].contains o.kind))

def namespaceOf : AlterIdentity → Option Name
  | .relation _ r _ => r.schema | .routine _ f => f.schema | .trigger _ r => r.schema

def databaseOf : AlterIdentity → Option Name
  | .relation _ r _ => r.database | .trigger _ r => r.database | .routine .. => none

def canUse (s : State) (ns : Name) := s.superuser || s.usable.contains ns

def candidates (s : State) (ref : AlterIdentity) : List Object := Id.run do
  let path := (namespaceOf ref).map (fun ns => [ns]) |>.getD s.searchPath
  let forName := fun (name cl : String) => path.flatMap fun ns =>
    s.objects.filter (fun o => o.schema == ns && o.name == name && o.kind.className == cl)
  match ref with
  | .relation _ r _ => return (forName r.name "pg_class").take 1
  | .trigger n r =>
    let some t := (forName r.name "pg_class").head? | return []
    return s.objects.filter (fun o => o.kind == .trigger && o.parent == some t.oid && o.name == n)
  | .routine _ f =>
    let named := forName f.name "pg_proc"
    if let some args := f.arguments then
      let sig := args.filterMap supportedArgument
      return (named.filter (fun o => o.arguments == sig)).take 1
    return named

def rightKind (ref : AlterIdentity) (o : Object) : Bool := match ref with
  | .routine .routine _ => o.kind == .function || o.kind == .procedure
  | .routine .function _ => o.kind == .function
  | .routine .procedure _ => o.kind == .procedure
  | .trigger .. => o.kind == .trigger
  | .relation k .. => match k with
    | .table => [.table,.view,.materializedView,.foreignTable,.sequence].contains o.kind
    | .view => o.kind == .view | .materializedView => o.kind == .materializedView
    | .foreignTable => o.kind == .foreignTable | .sequence => o.kind == .sequence
    | .index => o.kind == .index | _ => false

/-- Omitted signatures require a unique visible candidate of the requested
kind. Earlier schemas hide an identical input signature before filtering the
kind. An explicit wrong-kind signature must survive for the 42809 diagnostic. -/
def visibleCandidates (s : State) (ref : AlterIdentity) : List Object := Id.run do
  let named := candidates s ref
  let .routine _ f := ref | return named
  if f.arguments.isSome then return named
  let mut visible : List Object := []
  for candidate in named do
    unless visible.any (fun o => o.arguments == candidate.arguments) do
      visible := candidate :: visible
  return visible.reverse.filter (rightKind ref)

def signatureOK : AlterIdentity → Bool
  | .routine _ f => f.arguments.all (·.all fun t => (supportedArgument t).isSome)
  | _ => true

def owns (s : State) (o : Object) := s.superuser || s.ownedRoles.contains o.owner

def follows (target o : Object) :=
  o.key == target.key || (target.kind.className == "pg_class" && o.parent == some target.oid)

def relocated (s : State) (target : Object) (ns : Name) : State :=
  {s with objects := s.objects.map (fun o => if follows target o then {o with schema := ns} else o)}

def depends (s : State) (target : Object) (remove : Bool) (ext : Name) : State :=
  let d : Dependency := ⟨target.kind.className,target.oid,ext⟩
  {s with dependencies := if remove then s.dependencies.erase d else if s.dependencies.contains d then s.dependencies else s.dependencies ++ [d]}

def collision (s : State) (target : Object) (ns : Name) (cl : String) :=
  s.objects.any fun o => follows target o && o.kind.className == cl &&
    s.objects.any (fun other => !follows target other && other.nameKey == ({o with schema := ns} : Object).nameKey)

def permittedForm (cmd : AlterObject) : Bool := match cmd.action,cmd.target with
  | .setSchema _, .relation k .. => [.table,.foreignTable,.view,.materializedView,.sequence].contains k
  | .setSchema _, .routine .. => true
  | .extensionDependency .., .routine .. | .extensionDependency .., .trigger .. => true
  | .extensionDependency .., .relation k t guarded => !guarded && t.inheritance == .descendants && [.index,.materializedView].contains k
  | _,_ => false

def skipOK (cmd : AlterObject) := match cmd.action, cmd.target with
  | .setSchema _, .relation _ _ true => true
  | _, _ => false

def locationOK (s : State) (ref : AlterIdentity) :=
  (databaseOf ref).all (· == s.database) && (namespaceOf ref).all (fun ns => !s.schemas.contains ns || canUse s ns)

/-- The generic pg_proc namespace operation returns immediately when the source and
destination agree. Relation relocation still checks ownership and destination CREATE. -/
def permission (s : State) (o : Object) (ns : Name) :=
  (s.superuser || s.writable.contains ns) && ((o.kind.className == "pg_proc" && o.schema == ns) || owns s o)

inductive Transition (s : State) (cmd : AlterObject) : State → Prop where
  | skip (conditional : skipOK cmd = true) (absent : visibleCandidates s cmd.target = []) : Transition s cmd s
  | move (edit : cmd.action = .setSchema ns) (lookup : visibleCandidates s cmd.target = [o]) (kind : rightKind cmd.target o = true)
      (dst : ns ∈ s.schemas) (auth : permission s o ns = true) (seq : o.kind ≠ .sequence ∨ o.parent = none)
      (available : ["pg_class","pg_proc","pg_type"].all (fun cl => !collision s o ns cl) = true) :
      Transition s cmd (relocated s o ns)
  | dependency (edit : cmd.action = .extensionDependency remove ext) (lookup : visibleCandidates s cmd.target = [o])
      (kind : rightKind cmd.target o = true) (owned : owns s o = true) (installed : ext ∈ s.extensions) :
      Transition s cmd (depends s o remove ext)

structure Certificate (inventory : Option State) (cmd : AlterObject) where
  before : State
  supplied : inventory = some before
  wf : legal before = true
  form : permittedForm cmd = true
  signature : signatureOK cmd.target = true
  location : locationOK before cmd.target = true
  after : State
  step : Transition before cmd after
  output : legal after = true

end SQLean.AlterObjectContract
