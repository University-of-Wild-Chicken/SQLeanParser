import SQLean.ObjectOwnerContract.Spec

namespace SQLean.RenameContract
open Advanced ObjectOwnerContract

def profileName := "sqlean-pg16-rename-v0.1"

/-- pg_class dependency facts for relation and composite-type rename. -/
structure Relation where
  oid : Nat
  rowType : Option Nat
  systemProtected : Bool
  parents : List Nat
  typed : Bool
  typedDependents : Bool
  deriving Repr, BEq, Inhabited

/-- A column uses pg_class + attnum. Other members use their own catalog OID.
The parent is identified by both catalog and OID (relation or domain). -/
structure Member where
  catalog : String
  oid : Nat
  subId : Nat
  parentCatalog : String
  parent : Nat
  name : Name
  inheritedCount : Nat
  /-- True for a CHECK constraint propagated to descendants. -/
  inheritable : Bool
  index : Option Nat
  deriving Repr, BEq, Inhabited

/-- pg_proc.proallargtypes (falling back to proargtypes when absent). -/
structure RoutineSignature where
  oid : Nat
  allArgs : List Nat
  deriving Repr, BEq, Inhabited

structure State where
  owners : ObjectOwnerContract.State
  relations : List Relation
  members : List Member
  signatures : List RoutineSignature
  deriving Repr, BEq, Inhabited

structure Output where
  objects : List Object
  members : List Member
  deriving Repr, BEq, Inhabited

def project (s : State) : Output := ⟨s.owners.objects,s.members⟩

def object? (s : State) (cat : String) (id : Nat) :=
  s.owners.objects.find? (fun o => o.catalog == cat && o.oid == id)

def legal (s : State) : Bool :=
  ObjectOwnerContract.legal s.owners &&
  (s.signatures.map (·.oid)).Nodup && s.signatures.all (fun sig => (object? s "pg_proc" sig.oid).isSome) &&
  (s.relations.map (·.oid)).Nodup &&
  s.relations.all (fun r => (object? s "pg_class" r.oid).isSome &&
    r.rowType.all (fun t => (object? s "pg_type" t).isSome) && r.parents.Nodup &&
    !r.parents.contains r.oid && r.parents.all (s.relations.map (·.oid)).contains) &&
  (s.members.map fun m => (m.catalog,m.oid,m.subId)).Nodup &&
  (s.members.map fun m => (m.catalog,m.parentCatalog,m.parent,m.name)).Nodup &&
  s.members.all (fun m => (object? s m.parentCatalog m.parent).isSome && m.oid > 0 &&
    m.index.all (fun i => (object? s "pg_class" i).isSome))

inductive Issue where | outside | sql (code : String) deriving Repr, BEq
abbrev Result := Except Issue

private def need (cond : Bool) (code : String) : Result Unit :=
  unless cond do throw (.sql code)

private def inside (cond : Bool) : Result Unit := unless cond do throw .outside

private def known : Option α → Result α
  | some x => pure x | none => throw .outside

private def byId (s : State) (cat : String) (id : Nat) : Result Object :=
  known (object? s cat id)

private def own (s : State) (o : Object) : Result Role := do
  let some a := s.owners.roles.find? (·.name == s.owners.actor) | throw .outside
  let some r := s.owners.roles.find? (·.name == o.owner) | throw .outside
  need (a.superuser || a.name == r.name || r.inherited) "42501"
  return a

private def scopePath (s : State) (ns : List Name) : Result Unit := do
  if let [db,_,_] := ns then need (db == s.owners.database) "0A000"
  if let _ :: schema :: _ := ns.reverse then inside (s.owners.usableSchemas.contains schema)
  inside (ns.length ≤ 3 && !ns.isEmpty)

private def setName (out : Output) (o : Object) (fresh : Name) : Output :=
  {out with objects := out.objects.map (fun x => if x.catalog == o.catalog && x.oid == o.oid then {x with name := fresh} else x)}

private def collides (out : Output) (o : Object) (n : Name) : Bool :=
  out.objects.any (fun x => x.catalog == o.catalog && x.schema == o.schema && x.name == n &&
    (o.catalog != "pg_proc" || x.args == o.args) &&
    (!["pg_opclass","pg_opfamily"].contains o.catalog || x.method == o.method))

/-- Derived array names in the untruncated, unoccupied underscore case.
An occupied name can invoke PostgreSQL's more general array relocation. -/
private def typeNameUpdate (s : State) (out : Output) (o : Object) (n : Name) : Result Output := do
  if collides out o n then
    inside (!out.objects.any (fun x => x.catalog == "pg_type" && x.schema == o.schema && x.name == n && x.implicitArray))
    throw (.sql "42710")
  let u := setName out o n
  let some id := o.arrayOid | return u
  let ar ← byId s "pg_type" id
  let next := "_" ++ n
  inside (ar.implicitArray && ar.schema == o.schema && next.utf8ByteSize ≤ 63 && !collides u ar next)
  return setName u ar next

private def memberUpdate (out : Output) (m : Member) (n : Name) (duplicate : String) : Result Output := do
  need (!out.members.any (fun x => x.catalog == m.catalog && x.parentCatalog == m.parentCatalog &&
    x.parent == m.parent && x.name == n)) duplicate
  return {out with members := out.members.map (fun x => if (x.catalog,x.oid,x.subId) == (m.catalog,m.oid,m.subId) then {x with name := n} else x)}

private def classUpdate (s : State) (r : Relation) (o : Object) (n : Name) : Result Output := do
  let out := project s
  need (!collides out o n) "42P07"
  let mut next := setName out o n
  if let some t := r.rowType then next ← typeNameUpdate s next (← byId s "pg_type" t) n
  if ["i","I"].contains o.kind then
    if let some m := s.members.find? (·.index == some o.oid) then
      next ← memberUpdate next m n "42710"
  return next

private def relational (s : State) (k : RelationCommandKind) (guarded : Bool)
    (ref : TruncateTarget) (member : RenameMember) (n : Name) : Result Output := do
  let path := ref.database.toList ++ ref.schema.toList ++ [ref.name]
  scopePath s path
  let some o := lookup s.owners "pg_class" true path (fun _ => true) |
    if guarded then return project s else throw (.sql "42P01")
  let some r := s.relations.find? (·.oid == o.oid) | throw .outside
  let a ← own s o
  need (!r.systemProtected) "42501"
  if member == .relation then
    need (a.superuser || o.schema.all a.createSchemas.contains) "42501"
    let correct := match k with
      | .table | .index => o.kind != "c" | .foreignTable => o.kind == "f" | .sequence => o.kind == "S"
      | .view => o.kind == "v" | .materializedView => o.kind == "m"
    need correct "42809"
    return ← classUpdate s r o n
  need (!r.typed && ["r","p","v","m","f","i","I","c"].contains o.kind) "42809"
  inside (!r.typedDependents)
  let old ← match member with | .column n | .constraint n => pure n | _ => throw .outside
  let column := member matches .column _
  let cat := if column then "pg_class" else "pg_constraint"
  let byParent := fun (id : Nat) => s.members.find? (fun x => x.catalog == cat && x.parentCatalog == "pg_class" &&
    x.parent == id && x.name == old)
  if column then
    inside (!["ctid","xmin","xmax","cmin","cmax","tableoid"].contains n &&
      !["ctid","xmin","xmax","cmin","cmax","tableoid"].contains old)
  let some m := byParent o.oid | throw (.sql (if column then "42703" else "42704"))
  if let some i := m.index then
    let idx ← byId s "pg_class" i
    let some ir := s.relations.find? (·.oid == i) | throw .outside
    return ← classUpdate s ir idx n
  let duplicate := if column then "42701" else "42710"
  if !column && !m.inheritable then return ← memberUpdate (project s) m n duplicate
  -- find_all_inheritors supplies the number of parents reached inside the
  -- particular subtree, including diamonds with more than one parent.
  let descendants := (List.range s.relations.length).foldl (fun (ids : List Nat) _ =>
    ids ++ (s.relations.filter (fun x => !ids.contains x.oid && x.parents.any ids.contains)).map (·.oid)) [r.oid]
  need (ref.inheritance != .only || descendants.length == 1) "42P16"
  let mut next := project s
  for id in descendants.drop 1 ++ [r.oid] do
    let child ← byId s "pg_class" id
    let info ← known (s.relations.find? (·.oid == id))
    let _ ← own s child
    inside (!info.systemProtected && !info.typedDependents)
    let field ← known (byParent id)
    let allowed := if id == r.oid then 0 else (info.parents.filter descendants.contains).length
    need (field.inheritedCount ≤ allowed) "42P16"
    next ← memberUpdate next field n duplicate
  return next

private def renameAttached (s : State) (k : RenameAttachment) (_g : Bool) (path : List Name)
    (old n : Name) : Result Output := do
  scopePath s path
  let some o := lookup s.owners "pg_class" true path (fun _ => true) | throw (.sql "42P01")
  let some r := s.relations.find? (·.oid == o.oid) | throw .outside
  inside (!r.systemProtected && (k != .trigger || o.kind != "p" || !s.relations.any (·.parents.contains o.oid)))
  let allowed := match k with | .rule => ["r","p","v"] | .trigger => ["r","p","v","f"] | .policy => ["r","p"]
  inside (allowed.contains o.kind)
  let _ ← own s o
  let cat := match k with | .rule => "pg_rewrite" | .trigger => "pg_trigger" | .policy => "pg_policy"
  let isMember :=  fun (m : Member) => m.catalog == cat && m.parentCatalog == "pg_class" && m.parent == o.oid
  if k == .policy then need (!s.members.any (fun m => isMember m && m.name == n)) "42710"
  let some m := s.members.find? (fun m => isMember m && m.name == old) | throw (.sql "42704")
  inside (m.inheritedCount == 0)
  if k == .rule && (old == "_RETURN" || n == "_RETURN") then
    need (!s.members.any (fun x => isMember x && x.name == n)) "42710"
    throw (.sql "42P17")
  memberUpdate (project s) m n "42710"

private def typeMember (s : State) (domain : Bool) (ns : List Name) (old n : Name) : Result Output := do
  scopePath s ns
  let some o := resolve s.owners (.typeName domain ns) | throw .outside
  let _ ← own s o
  if domain then
    need (o.kind == "d") "42809"
    let some m := s.members.find? (fun x => x.catalog == "pg_constraint" && x.parentCatalog == "pg_type" &&
      x.parent == o.oid && x.name == old) | throw (.sql "42704")
    return ← memberUpdate (project s) m n "42710"
  inside (o.kind == "c" && !o.relationRow)
  let some r := s.relations.find? (·.rowType == some o.oid) | throw .outside
  let c ← byId s "pg_class" r.oid
  inside (c.kind == "c")
  relational s .table false ⟨c.name,c.schema,none,.descendants⟩ (.column old) n

def aggregateArgumentError (args ordered : Option (List RenameArgument)) : Option String := Id.run do
  let ds := args.getD []
  let os := ordered.getD []
  if (ds ++ os).any (fun a => a.mode == .output || a.mode == .inout) then return some "0A000"
  if ordered.isSome && ds.getLast?.any (·.mode == .variadic) then
    unless os.length == 1 && os.head?.any (fun a => a.mode == .variadic && ds.getLast?.any (·.type == a.type)) do
      return some "0A000"
  return none

def actionError : RenameCommand → Option String
  | .reservedRole _ a b =>
    let reserved : SchemaRole → Bool := fun | .named n => n == "none" || n == "public" | _ => true
    if reserved a || reserved b then some "42939" else none
  | .rename (.routine .aggregate _ args ordered) _ => aggregateArgumentError args ordered
  | _ => none

/-- pg_proc input/full signature selection after the caller has resolved each input type OID. -/
def resolveRoutineOids (s : State) (k : LabelRoutineKind) (ns : List Name)
    (ids : List Nat) (explicit considerFull : Bool) : Result Object := do
  scopePath s ns
  let name ← known ns.getLast?
  let namespaces := match ns.reverse with
    | _ :: sc :: _ => [sc]
    | _ => s.owners.searchPath
  let all := namespaces.flatMap (fun sc => s.owners.objects.filter (fun x =>
    x.catalog == "pg_proc" && x.name == name && x.schema == some sc))
  let acceptsKind := fun (o : Object) => match k with
    | .routine => true | .procedure => o.kind == "p" | _ => o.kind != "p"
  let inputMatch ← if explicit then pure (all.find? (·.args == ids))
    else do
      -- FuncnameGetCandidates masks equal signatures in later schemas before
      -- applying its procedure/function kind filter.
      let visible := all.foldl (fun (rows : List Object) row => if rows.any (·.args == row.args) then rows else rows ++ [row]) []
      let candidates := visible.filter acceptsKind
      need (candidates.length ≤ 1) "42725"
      pure candidates.head?
  let mut selected := inputMatch
  if (k == .procedure || k == .routine) && considerFull then
    inside (all.all (fun o => s.signatures.any (·.oid == o.oid)))
    let exact := all.filter (fun o => s.signatures.any (fun sig => sig.oid == o.oid && sig.allArgs == ids))
    if let some first := exact.head? then
      let tier := exact.filter (·.schema == first.schema)
      need (tier.length ≤ 1) "42725"
      if acceptsKind first then
        need (selected.all (·.oid == first.oid)) "42725"
        selected := some first
  let some o := selected | throw (.sql "42883")
  need (acceptsKind o && (k != .aggregate || o.kind == "a")) "42809"
  return o

def resolveRoutine (s : State) (k : LabelRoutineKind) (ns : List Name)
    (direct ordered : Option (List RenameArgument)) : Result Object := do
  scopePath s ns
  let mut args := direct.getD []
  if let some os := ordered then
    unless args.getLast?.any (·.mode == .variadic) do args := args ++ os
  let inputs := args.filter (·.mode != .output)
  need (inputs.length ≤ 100) "54023"
  let ids ← inputs.mapM (fun a => known (bindType s.owners a.type))
  let explicit := direct.isSome
  resolveRoutineOids s k ns ids explicit (!args.isEmpty && args.all (·.mode == .unspecified))

def typeObject (s : State) (t : RoutineTargetType) : Result Object :=
  let bind := fun (ty : DataType) => do
    let oid ← ObjectOwnerContract.bindType s.owners ty
    object? s "pg_type" oid
  (ConversionContract.addressType s.owners.database bind (fun o => (o.schema,o.name,o.kind)) t).mapError
    (fun | .outside => .outside | .sql code => .sql code)

def resolveWrittenRoutine (s : State) (k : LabelRoutineKind) (ids : List Name)
    (ds os : Option (List RoutineTargetArg)) : Result Object := do
  scopePath s ids
  let args := ds.getD [] ++ os.getD []
  inside (os.isNone || !args.any (·.mode == .variadic))
  if k == .aggregate then need (!args.any (fun a => a.mode == .output || a.mode == .inout)) "0A000"
  let inputs := args.filter (·.mode != .output)
  need (inputs.length ≤ 100) "54023"
  let types ← inputs.mapM fun a => return (← typeObject s a.type).oid
  resolveRoutineOids s k ids types ds.isSome (!args.isEmpty && args.all (·.mode == .unspecified))

private def generic (s : State) (target : RenameTarget) (n : Name) : Result Output := do
  let o ← match target with
    | .routine k ns args ordered => resolveRoutine s k ns args ordered
    | .writtenRoutine k ns ds os => resolveWrittenRoutine s k ns ds os
    | .catalog (.named k ns) =>
      if [.tsParser,.tsTemplate].contains k then
        known (lookup s.owners (SecurityLabelContract.catalogOf k) true ns (fun _ => true))
      else do
        inside ([.collation,.conversion,.eventTrigger,.fdw,.server,.schema,.publication,.subscription,.statistics,.tsConfig,.tsDictionary,.language].contains k)
        known (resolve s.owners (.named k ns))
    | .catalog t@(.typeName ..) | .catalog t@(.operatorGroup ..) => known (resolve s.owners t)
    | _ => throw .outside
  if o.catalog == "pg_namespace" then need (!collides (project s) o n) "42P06"
  let a ← own s o
  if let .catalog (.typeName domain _) := target then
    need (!domain || o.kind == "d") "42809"
    need (!o.relationRow && !o.implicitArray) "42809"
    if o.kind == "c" then
      let some r := s.relations.find? (·.rowType == some o.oid) | throw .outside
      return ← classUpdate s r (← byId s "pg_class" r.oid) n
    return ← typeNameUpdate s (project s) o n
  if o.catalog == "pg_namespace" then
    need (a.superuser || a.createDatabaseObjects) "42501"
    inside (!o.name.startsWith "pg_" && !n.startsWith "pg_")
  else
    need (a.superuser || o.schema.all a.createSchemas.contains) "42501"
  if ["pg_ts_template","pg_ts_parser"].contains o.catalog then need a.superuser "42501"
  if o.catalog == "pg_subscription" then need (a.superuser || (o.passwordRequired && a.createDatabaseObjects)) "42501"
  if collides (project s) o n then
    if o.catalog == "pg_proc" then throw (.sql "42723")
    if o.catalog == "pg_namespace" then throw (.sql "42P06")
    throw (.sql "42710")
  let out := setName (project s) o n
  if o.catalog == "pg_foreign_data_wrapper" then
    return {out with objects := out.objects.map (fun x => if x.catalog == "pg_foreign_server" && x.wrapper == some o.name then {x with wrapper := some n} else x)}
  if o.catalog == "pg_namespace" then
    return {out with objects := out.objects.map (fun x => if x.schema == some o.name then {x with schema := some n} else x)}
  return out

/-- Existing simple-table AST constructors denote the same PostgreSQL RENAME
operation when a session object inventory is supplied. -/
def tableAction (table : Name) : List AlterAction → Option RenameCommand
  | [.renameColumn n fresh] => some (.rename (.relation .table false ⟨table,none,none,.descendants⟩ (.column n)) fresh)
  | [.renameTable fresh] => some (.rename (.relation .table false ⟨table,none,none,.descendants⟩ .relation) fresh)
  | _ => none

def transition (s : State) : RenameCommand → Result Output
  | cmd@(.reservedRole ..) => .error ((actionError cmd).map .sql |>.getD .outside)
  | cmd@(.rename target n) => do
    if let some code := actionError cmd then throw (.sql code)
    inside (!n.isEmpty && n.utf8ByteSize ≤ 63)
    match target with
    | .relation k g r m => relational s k g r m n
    | .attached k g ns old => renameAttached s k g ns old n
    | .typeMember d ns old _ => typeMember s d ns old n
    | _ => generic s target n

structure Certificate (state : Option State) (cmd : RenameCommand) where
  before : State
  after : Output
  supplied : state = some before
  input : legal before = true
  written : transition before cmd = .ok after

end SQLean.RenameContract
