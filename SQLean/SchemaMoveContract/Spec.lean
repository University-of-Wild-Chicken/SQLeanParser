import SQLean.CatalogObjectContract.Spec

namespace SQLean.SchemaMoveContract
open Advanced
abbrev Address := SecurityLabelContract.Address
abbrev Object := ObjectOwnerContract.Object
abbrev Result := RenameContract.Result

def profileName := "sqlean-pg16-catalog-schema-moves-v0.1"

/-- The namespace column of a registered physical row, addressed by catalog and OID. -/
structure Location where
  address : Address
  schemaOid : Nat
  deriving Repr, BEq, Inhabited

structure Extension where
  oid : Nat
  relocatable : Bool
  members : List Address
  /-- Dependent extensions whose control files specify no_relocate for this extension. -/
  noRelocate : List Nat
  deriving Repr, BEq, Inhabited

structure State where
  catalog : CatalogObjectContract.State
  locations : List Location
  /-- Ordinary whole-object pg_depend edges pointing to pg_namespace. -/
  dependencies : List Location
  extensions : List Extension
  /-- Conversions with condefault and their encoding pairs. -/
  defaultConversions : List (Nat × Nat × Nat)
  accessMethods : List Name
  deriving Repr, BEq, Inhabited

structure Output where
  locations : List Location
  dependencies : List Location
  deriving Repr, BEq, Inhabited

def project (s : State) : Output := ⟨s.locations,s.dependencies⟩

def schema? (s : State) (oid : Nat) := RenameContract.object? s.catalog.inventory "pg_namespace" oid

def legal (s : State) :=
  s.accessMethods.Nodup && CatalogObjectContract.legal s.catalog && (s.locations.map (·.address)).Nodup &&
  s.locations.all (fun l => l.address.oid > 0 && l.address.subId == 0 && (schema? s l.schemaOid).isSome) &&
  (s.dependencies.map (·.address)).Nodup && s.dependencies.all s.locations.contains &&
  (s.extensions.map (·.oid)).Nodup && s.extensions.all (fun e => e.members.Nodup && e.noRelocate.Nodup &&
    (RenameContract.object? s.catalog.inventory "pg_extension" e.oid).isSome) &&
  (s.defaultConversions.map Prod.fst).Nodup && s.defaultConversions.all (fun c =>
    (RenameContract.object? s.catalog.inventory "pg_conversion" c.1).isSome)

private def known : Option α → Result α
  | some v => pure v | none => throw .outside

private def inside (condition : Bool) : Result Unit := unless condition do throw .outside
private def need (condition : Bool) (error : String) : Result Unit := unless condition do throw (.sql error)

private def byId (s : State) (address : Address) :=
  known (RenameContract.object? s.catalog.inventory address.catalog address.oid)

private def loc (s : State) (addr : Address) := known (s.locations.find? (·.address == addr))

private def ns (s : State) (name : Name) : Result Object := do
  inside (name != "pg_temp" && s.catalog.closedNames.contains ("pg_namespace",name))
  let some row := s.catalog.inventory.owners.objects.find? (fun o => o.catalog == "pg_namespace" && o.name == name)
    | throw (.sql "3F000")
  return row

/-- The effective search path from current_schemas(true) includes the
session's temporary namespace whenever one has been allocated. A path
mentioning another temporary namespace cannot prove the alias absent. -/
def inactiveTemp (s : State) : Bool :=
  let owners := s.catalog.inventory.owners
  owners.searchPath.contains "pg_catalog" &&
    !owners.searchPath.any (fun n => n.startsWith "pg_temp_" || n == "pg_temp") &&
    !owners.usableSchemas.contains "pg_temp" &&
    !owners.objects.any (fun o => o.catalog == "pg_namespace" && o.name == "pg_temp")

/-- In a matching session, an allocated temporary namespace must appear
in the effective path. A schema alias is never a permanent schema. -/
theorem inactiveTemp_excludes (s : State) (session : Option Name)
    (effective : ∀ n, session = some n →
      n ∈ s.catalog.inventory.owners.searchPath ∧ n.startsWith "pg_temp_" = true)
    (inactive : inactiveTemp s = true) : session = none := by
  cases session with
  | none => rfl
  | some n =>
    obtain ⟨here,tmp⟩ := effective n rfl
    have used : s.catalog.inventory.owners.searchPath.any
        (fun n => n.startsWith "pg_temp_" || n == "pg_temp") = true :=
      List.any_eq_true.mpr ⟨n,here,by simp [tmp]⟩
    simp [inactiveTemp,used] at inactive

def sessionConditions (cmd : SchemaMove) : List String :=
  if cmd.destination == "pg_temp" || (match cmd.target with
      | .typePath _ ns | .catalog (.named _ ns) | .catalog (.routine _ ns ..) => ns.contains "pg_temp"
      | .catalog (.operator op) => op.ref.schema == some "pg_temp"
      | .catalog (.operatorGroup _ r _) => r.schema == some "pg_temp"
      | _ => false)
    then ["The search path is current_schemas(true) in a writable session with standard reserved namespaces. Normal temporary namespace initialization and stock privileges apply."]
    else []

private def path (s : State) (ids : List Name) : Result Unit := do
  inside (!ids.isEmpty && ids.length ≤ 3)
  if let [db,_,_] := ids then need (db == s.catalog.inventory.owners.database) "0A000"
  if let _ :: name :: _ := ids.reverse then
    if name == "pg_temp" && inactiveTemp s then throw (.sql "3F000")
    let _ ← ns s name
    need (s.catalog.inventory.owners.usableSchemas.contains name) "42501"

private def genericKind : LabelNamedKind → Bool
  | .collation | .conversion | .statistics | .tsParser | .tsTemplate | .tsDictionary | .tsConfig | .extension => true
  | _ => false

private def argumentType (s : State) (t : DataType) : Result Nat := do
  inside t.modifierValues.isEmpty
  let (sc,n) ← match t.name.scalarBase with
    | .text => pure (none,"text") | .json => pure (none,"json") | .name => pure (none,"name")
    | base => known (ConversionContract.typeName base)
  let names := sc.toList ++ [n]
  -- A usable schema is positive namespace evidence even when the
  -- registration closes the type name but omits the namespace row.
  unless sc.any s.catalog.inventory.owners.usableSchemas.contains do path s names
  inside (s.catalog.closedNames.contains ("pg_type",n))
  let some o := ObjectOwnerContract.lookup s.catalog.inventory.owners "pg_type" true names (fun _ => true)
    | throw (.sql "42704")
  if t.name.isArray then
    let some oid := o.arrayOid | throw (.sql "42704")
    return oid
  return o.oid

def resolve (s : State) (target : SchemaMoveTarget) : Result CatalogObjectContract.Bound := do
  match target with
  | .typePath domain ids =>
    path s ids
    let n ← known ids.getLast?
    inside (s.catalog.closedNames.contains ("pg_type",n))
    let some o := ObjectOwnerContract.lookup s.catalog.inventory.owners "pg_type" true ids (fun _ => true)
      | throw (.sql "42704")
    need (!domain || o.kind == "d") "42809"
    return ⟨CatalogObjectContract.address o,CatalogObjectContract.owns s.catalog o⟩
  | .catalog ref =>
    -- PostgreSQL includes temporary schemas in type lookup but excludes them for
    -- several other object classes. This snapshot has one shared search path.
    inside (!s.catalog.inventory.owners.searchPath.any (·.startsWith "pg_temp_"))
    match ref with
    | .named k ids =>
      inside (genericKind k)
      if k != .extension then path s ids
      if k == .collation then
        let n ← known ids.getLast?
        inside (s.catalog.closedNames.contains ("pg_collation",n))
        let paths := match ids.reverse with | _ :: sc :: _ => [sc] | _ => s.catalog.inventory.owners.searchPath
        if !s.catalog.inventory.owners.objects.any (fun o => o.catalog == "pg_collation" && o.name == n &&
            o.schema.any paths.contains) then throw (.sql "42704")
    | .routine k ids args ordered =>
      if k == .aggregate then
        if let some e := RenameContract.aggregateArgumentError args ordered then throw (.sql e)
      let direct := args.getD []
      let all := if direct.getLast?.any (·.mode == .variadic) then direct else direct ++ ordered.getD []
      let inputs := all.filter (·.mode != .output)
      need (inputs.length ≤ 100) "54023"
      let types ← inputs.mapM (fun a => argumentType s a.type)
      path s ids
      let n ← known ids.getLast?
      inside (s.catalog.closedNames.contains ("pg_proc",n))
      let o ← RenameContract.resolveRoutineOids s.catalog.inventory k ids types args.isSome
        (!all.isEmpty && all.all (·.mode == .unspecified))
      return ⟨CatalogObjectContract.address o,CatalogObjectContract.owns s.catalog o⟩
    | .writtenRoutine .. =>
      -- Preserve SETOF, array bounds and type modifiers during identity
      -- lookup. The owner ledger must cover the input types as well.
      inside s.catalog.inventory.owners.closedNames?.isSome
    | .operator id =>
      let left ← id.left.mapM (argumentType s)
      let right ← id.right.mapM (argumentType s)
      if let some sc := id.ref.schema then
        -- Missing operator namespaces are reported as undefined operators.
        if sc == "pg_temp" && inactiveTemp s then throw (.sql "42883")
        inside (sc != "pg_temp" && s.catalog.closedNames.contains ("pg_namespace",sc))
        if !s.catalog.inventory.owners.objects.any (fun o => o.catalog == "pg_namespace" && o.name == sc) then
          throw (.sql "42883")
        path s [sc,id.ref.name]
      inside (s.catalog.closedNames.contains ("pg_operator",id.ref.name))
      let some o := ObjectOwnerContract.lookup s.catalog.inventory.owners "pg_operator" true
          (id.ref.schema.toList ++ [id.ref.name]) (fun x => x.args == [left.getD 0,right.getD 0])
        | throw (.sql "42883")
      return ⟨CatalogObjectContract.address o,CatalogObjectContract.owns s.catalog o⟩
    | .operatorGroup cls r method =>
      if s.catalog.inventory.owners.closedNames?.isSome then
        let owners := s.catalog.inventory.owners
        let am ← RenameContract.ownerLookup (ObjectOwnerContract.closedObject owners "pg_am" false [method])
        need (am.kind != "t") "55000"
        inside (am.kind == "i")
        -- An observed but inaccessible namespace fails after method lookup.
        if let some sc := r.schema then
          if !owners.usableSchemas.contains sc then path s [sc,r.name]
        let o ← RenameContract.ownerLookup (ObjectOwnerContract.closedGroup owners cls r method)
        inside (s.accessMethods.contains method && s.catalog.closedNames.contains (o.catalog,o.name))
        return ⟨CatalogObjectContract.address o,CatalogObjectContract.owns s.catalog o⟩
      need (s.accessMethods.contains method) "42704"
      path s (r.schema.toList ++ [r.name])
      inside (s.catalog.closedNames.contains (if cls then "pg_opclass" else "pg_opfamily",r.name))
      let some o := ObjectOwnerContract.resolve s.catalog.inventory.owners (.operatorGroup cls r method)
        | throw (.sql "42704")
      return ⟨CatalogObjectContract.address o,CatalogObjectContract.owns s.catalog o⟩
    | .shortOperator .. => throw (.sql "42601")
    | _ => throw .outside
    return ← CatalogObjectContract.resolve s.catalog ref

private def genericCatalogs := ["pg_proc","pg_operator","pg_opclass","pg_opfamily","pg_collation",
  "pg_conversion","pg_statistic_ext","pg_ts_parser","pg_ts_template","pg_ts_dict","pg_ts_config"]

def scopeChange (s : State) (old dst : Nat) : Result Unit := do
  for id in [old,dst] do
    let key ← known (schema? s id)
    need (!key.name.startsWith "pg_temp_" && !key.name.startsWith "pg_toast_temp_" && key.name != "pg_toast") "0A000"
    -- PostgreSQL suppresses normal dependency rows for pinned namespaces.
    inside (id ≥ 16384 || key.name == "public")

private def whereObject (s : State) (o : Object) : Result Location := do
  let l ← loc s (CatalogObjectContract.address o)
  let sc ← known (schema? s l.schemaOid)
  inside (o.schema == some sc.name)
  return l

def peers (s : State) (o dst : Object) :=
  s.catalog.inventory.owners.objects.filter fun x =>
    x.catalog == o.catalog && x.oid != o.oid && x.schema == some dst.name && x.name == o.name

/-- SET SCHEMA checks object keys. The pg_conversion default index includes
the OID, so distinct conversion names can keep the same encoding pair. -/
def collisions (s : State) (o dst : Object) : Result Unit := do
  inside (s.catalog.closedNames.contains (o.catalog,o.name))
  let others := peers s o dst
  let keyMatch := fun (x : Object) =>
    (!["pg_operator","pg_proc"].contains o.catalog || x.args == o.args) &&
    (!["pg_opclass","pg_opfamily"].contains o.catalog || x.method == o.method)
  let code := match o.catalog with
    | "pg_proc" => "42723" | "pg_operator" => "23505" | "pg_class" => "42P07" | _ => "42710"
  need (!others.any keyMatch) code

private def generic (s : State) (o dst : Object) (auth : Bool) : Result (List Address) := do
  inside (genericCatalogs.contains o.catalog)
  let l ← whereObject s o
  if l.schemaOid == dst.oid then return []
  scopeChange s l.schemaOid dst.oid
  need auth "42501"
  collisions s o dst
  return [l.address]

private def typeObjects (s : State) (o dst : Object) (auth : Bool) : Result (List Address) := do
  need auth "42501"
  need (!o.implicitArray) "42809"
  let l ← whereObject s o
  if l.schemaOid != dst.oid then
    scopeChange s l.schemaOid dst.oid
    collisions s o dst
  need (!o.relationRow) "42809"
  if l.schemaOid == dst.oid then return []
  inside (["b","d","e","c","r","m"].contains o.kind)
  let mut moves := [l.address]
  if o.kind == "c" then
    let rel ← known (s.catalog.inventory.relations.find? (·.rowType == some o.oid))
    let c ← byId s ⟨"pg_class",rel.oid,0⟩
    inside (c.kind == "c" && (← whereObject s c).schemaOid == l.schemaOid)
    collisions s c dst
    moves := CatalogObjectContract.address c :: moves
  if o.kind == "d" then
    for constraint in s.catalog.inventory.members.filter (fun m => m.catalog == "pg_constraint" &&
        m.parentCatalog == "pg_type" && m.parent == o.oid) do
      let addr : Address := ⟨constraint.catalog,constraint.oid,0⟩
      inside ((← loc s addr).schemaOid == l.schemaOid)
      moves := addr :: moves
  if let some id := o.arrayOid then
    let ar ← byId s ⟨"pg_type",id,0⟩
    inside (ar.implicitArray && (← whereObject s ar).schemaOid == l.schemaOid)
    collisions s ar dst
    moves := CatalogObjectContract.address ar :: moves
  return moves

private def extensionObjects (s : State) (o dst : Object) (auth : Bool) : Result (List Address) := do
  need auth "42501"
  let e ← known (s.extensions.find? (·.oid == o.oid))
  need (!e.members.contains (CatalogObjectContract.address dst)) "55000"
  let l ← loc s (CatalogObjectContract.address o)
  if l.schemaOid == dst.oid then return []
  need e.relocatable "0A000"
  -- Dependency scan order affects precedence when different members can fail.
  inside e.noRelocate.isEmpty
  scopeChange s l.schemaOid dst.oid
  let mut moves := [l.address]
  for addr in e.members do
    let row ← byId s addr
    -- A closed extension containing only generic namespace objects has no
    -- recursive dependent relations or types.
    inside (genericCatalogs.contains row.catalog)
    let old ← whereObject s row
    inside (old.schemaOid == l.schemaOid)
    let allowed := if ["pg_ts_parser","pg_ts_template"].contains row.catalog then
      s.catalog.inventory.owners.roles.any (fun r => r.name == s.catalog.inventory.owners.actor && r.superuser)
      else CatalogObjectContract.owns s.catalog row
    moves := moves ++ (← generic s row dst allowed)
  return moves

/-- Destination lookup and CREATE precede all relocation-specific work,
including dependency reads and same-namespace shortcuts. -/
def destination (s : State) (cmd : SchemaMove) : Result Object := do
  let dst ← ns s cmd.destination
  let role ← known (s.catalog.inventory.owners.roles.find? (·.name == s.catalog.inventory.owners.actor))
  need (role.superuser || role.createSchemas.contains dst.name) "42501"
  return dst

/-- A temporary destination is initialized at use, unlike a source
qualification. With TEMP privilege, type ownership and the implicit
array check precede the namespace barrier. Generic objects encounter
the barrier before the owner test. -/
def temporaryError (o : Object) (authorized canTemp : Bool) : String :=
  if !canTemp then "42501"
  else if o.catalog == "pg_type" && !authorized then "42501"
  else if o.catalog == "pg_type" && o.implicitArray then "42809"
  else "0A000"

/-- TEMP is not a schema CREATE privilege. Only a superuser has TEMP
by construction. For everyone else, both possibilities must agree. -/
def tempVerdict (o : Object) (authorized superuser : Bool) : Option String :=
  let code := temporaryError o authorized true
  if superuser || temporaryError o authorized false == code then some code else none

theorem tempVerdict_iff :
    tempVerdict o authorized superuser = some code ↔
      ∀ canTemp : Bool, (superuser = true → canTemp = true) →
        temporaryError o authorized canTemp = code := by
  constructor
  · intro h can compatible
    dsimp only [tempVerdict] at h
    split at h
    · rename_i agree
      cases can
      · have no : superuser ≠ true := fun e => Bool.noConfusion (compatible e)
        simp [no] at agree
        exact agree.trans (Option.some.inj h)
      · exact Option.some.inj h
    · contradiction
  · intro every
    have yes := every true (fun _ => rfl)
    cases superuser
    · have no := every false (by simp)
      simp [tempVerdict,yes,no]
    · simp [tempVerdict,yes]

def temporaryIssue (s : State) (cmd : SchemaMove)
    (b : CatalogObjectContract.Bound) : RenameContract.Issue := Id.run do
  unless cmd.destination == "pg_temp" && inactiveTemp s do return .outside
  let .ok o := byId s b.address | return .outside
  unless (o.catalog == "pg_type" || genericCatalogs.contains o.catalog) &&
      o.schema.any (fun n => n != "pg_temp" && !n.startsWith "pg_temp_" &&
        n != "pg_toast" && !n.startsWith "pg_toast_temp_") do return .outside
  let owners := s.catalog.inventory.owners
  let some role := owners.roles.find? (·.name == owners.actor) | return .outside
  let some code := tempVerdict o b.authorized role.superuser | return .outside
  return .sql code

def placement (s : State) (cmd : SchemaMove) (b : CatalogObjectContract.Bound) : Result Object :=
  match destination s cmd with
  | .error .outside => .error (temporaryIssue s cmd b)
  | other => other

theorem placement_ok (ok : placement s cmd b = .ok dst) : destination s cmd = .ok dst := by
  unfold placement at ok
  cases h : destination s cmd with
  | error e => cases e <;> rw [h] at ok <;> contradiction
  | ok d => rw [h] at ok; exact ok

def plan (s : State) (cmd : SchemaMove) (found : CatalogObjectContract.Bound) : Result (Nat × List Address) := do
  let dst ← placement s cmd found
  let o ← byId s found.address
  let moved ← match o.catalog with
    | "pg_extension" => extensionObjects s o dst found.authorized
    | "pg_type" => typeObjects s o dst found.authorized
    | _ => generic s o dst found.authorized
  return (dst.oid,moved)

/-- For a same-namespace move the ordinary and type paths can both
finish before inspecting collisions or dependent locations. -/
def addressed (s : State) (b : CatalogObjectContract.Bound) := byId s b.address

def stationary (o : Object) (auth : Bool) : Bool :=
  o.catalog != "pg_extension" &&
  (if o.catalog == "pg_type" then auth && !o.implicitArray && !o.relationRow
   else genericCatalogs.contains o.catalog)

def Located (s : State) (o dst : Object) : Prop :=
  whereObject s o = .ok ⟨CatalogObjectContract.address o, dst.oid⟩

theorem stays (source : addressed s b = .ok o) (found : destination s cmd = .ok dst)
    (ok : stationary o b.authorized = true) (location : Located s o dst) :
    plan s cmd b = .ok (dst.oid,[]) := by
  unfold addressed at source
  unfold Located at location
  simp only [stationary,Bool.and_eq_true,bne_iff_ne] at ok
  obtain ⟨ext,kind⟩ := ok
  simp only [plan,placement,found,bind,Except.bind,source]
  split
  · contradiction
  · rename_i ty
    simp [ty] at kind
    obtain ⟨⟨auth,arr⟩,row⟩ := kind
    simp [typeObjects,need,auth,arr,row,location,pure,Except.pure,bind,Except.bind]
  · rename_i _ ty
    have notType : o.catalog ≠ "pg_type" := ty
    simp [notType] at kind
    simp [generic,inside,kind,location,pure,Except.pure,bind,Except.bind]

theorem Located.present {s : State} {o old : Object} (w : Located s o old) :
    ∃ l, s.locations.find? (·.address == CatalogObjectContract.address o) = some l := by
  unfold Located whereObject loc at w
  cases f : s.locations.find? (·.address == CatalogObjectContract.address o) with
  | some l => exact ⟨l,rfl⟩
  | none =>
    rw [f] at w
    contradiction

/-- An ordinary namespace with an unpinned catalog dependency. The physical
OID of a public schema is not inferred from the name. -/
def ordinary (sc : Object) : Bool :=
  (!sc.name.startsWith "pg_temp_" && !sc.name.startsWith "pg_toast_temp_" && sc.name != "pg_toast") &&
    (sc.oid ≥ 16384 || sc.name == "public")

theorem scope_ordinary (fromRow : schema? s old.oid = some old)
    (toRow : schema? s dst.oid = some dst) (src : ordinary old = true) (tgt : ordinary dst = true) :
    scopeChange s old.oid dst.oid = .ok () := by
  simp [ordinary] at src tgt
  simp [scopeChange,fromRow,toRow,src,tgt,known,inside,need,bind,Except.bind,pure,Except.pure]

/-- Only the primary type checks can be decided without type satellites.
An ordinary catalog row needs a single namespace update on success. -/
def primary (s : State) (o dst : Object) (auth : Bool) : Result Unit := do
  if o.catalog = "pg_type" then
    need auth "42501"
    need (!o.implicitArray) "42809"
    if o.schema != some dst.name then collisions s o dst
    need (!o.relationRow) "42809"
    throw .outside
  inside (genericCatalogs.contains o.catalog && o.schema != some dst.name)
  need auth "42501"
  collisions s o dst

/-- The primary checks predict either a refusal or an update of one
address. Extensions and successful type relocations need more facts. -/
def primaryResult (o dst : Object) : Result Unit → Result (Nat × List Address)
  | .ok _ => .ok (dst.oid,[CatalogObjectContract.address o])
  | .error e => .error e

private theorem throw_error (e : RenameContract.Issue) : (throw e : Result α) = .error e := rfl

set_option maxHeartbeats 1800000 in
theorem primary_plan {s : State} {b : CatalogObjectContract.Bound} {cmd : SchemaMove}
    {o old dst : Object} {result : Result Unit}
    (source : addressed s b = .ok o) (found : destination s cmd = .ok dst)
    (position : Located s o old) (name : o.schema = some old.name)
    (identity : old.name = dst.name ↔ old.oid = dst.oid)
    (scope : scopeChange s old.oid dst.oid = .ok ())
    (knownResult : primary s o dst b.authorized = result) (decided : result ≠ .error .outside) :
    plan s cmd b = primaryResult o dst result := by
  unfold addressed at source
  unfold Located at position
  subst result
  simp only [plan,placement,found,bind,Except.bind,source]
  split
  · rename_i ext
    simp [primary,ext,genericCatalogs,inside,bind,Except.bind,throw_error] at decided
  · rename_i ty
    by_cases eq : old.oid = dst.oid
    · have eqName := identity.mpr eq
      cases au : b.authorized <;> cases ar : o.implicitArray <;> cases ro : o.relationRow <;>
        simp [primary,ty,typeObjects,need,bind,Except.bind,pure,Except.pure,position,name,eqName,eq,
          primaryResult,au,ar,ro,throw_error] at decided ⊢
    · have diff := mt identity.mp eq
      cases au : b.authorized <;> cases ar : o.implicitArray <;> cases ro : o.relationRow <;>
        cases c : collisions s o dst <;>
        simp [primary,ty,typeObjects,need,bind,Except.bind,pure,Except.pure,position,name,
          diff,eq,scope,c,primaryResult,au,ar,ro,throw_error] at decided ⊢
  · rename_i ext ty
    have nt : o.catalog ≠ "pg_type" := ty
    have can : o.catalog ∈ genericCatalogs ∧ old.oid ≠ dst.oid := by
      by_cases h : o.catalog ∈ genericCatalogs
      · refine ⟨h,?_⟩
        intro eq
        simp [primary,nt,h,name,identity.mpr eq,inside,bind,Except.bind,throw_error] at decided
      · simp [primary,nt,h,inside,bind,Except.bind,throw_error] at decided
    have diff := mt identity.mp can.2
    cases au : b.authorized <;> cases c : collisions s o dst <;>
      simp [generic,primary,nt,inside,can.1,can.2,scope,position,name,diff,need,
        bind,Except.bind,pure,Except.pure,c,throw_error,primaryResult]

def relocate (s : State) (destination : Nat) (moved : List Address) : Output :=
  let update := fun (l : Location) => if moved.contains l.address then {l with schemaOid := destination} else l
  ⟨s.locations.map update,s.dependencies.map update⟩

/-- Reuse the projected rows as an input snapshot. Globally named extensions
retain their global lookup identity while extnamespace changes. -/
def successor (s : State) (out : Output) : State :=
  let owners := s.catalog.inventory.owners
  let objects := owners.objects.map fun o =>
    if o.schema.isNone then o else
      match out.locations.find? (·.address == CatalogObjectContract.address o) with
      | none => o
      | some l => {o with schema := (schema? s l.schemaOid).map (·.name)}
  let inventory := {s.catalog.inventory with owners := {owners with objects}}
  {s with catalog := {s.catalog with inventory}, locations := out.locations, dependencies := out.dependencies}

def actionError (cmd : SchemaMove) : Option String :=
  match cmd.target with
  | .catalog ref => CatalogObjectContract.actionError (.comment ref none)
  | _ => none

structure Certificate (snapshot : Option State) (cmd : SchemaMove) where
  before : State
  grammarAction : actionError cmd = none
  supplied : snapshot = some before
  wellFormed : legal before = true
  target : CatalogObjectContract.Bound
  resolved : resolve before cmd.target = .ok target
  destination : Nat
  moved : List Address
  permitted : plan before cmd target = .ok (destination,moved)
  after : Output
  transition : after = relocate before destination moved
  postcondition : legal (successor before after) = true

theorem not_certified_of_actionError (err : actionError cmd = some code) : ¬ Nonempty (Certificate snapshot cmd) := by
  rintro ⟨c⟩
  simp [c.grammarAction] at err


theorem noSource {s : State} {cmd : SchemaMove} {e : RenameContract.Issue}
    (failed : resolve s cmd.target = .error e) : ¬ Nonempty (Certificate (some s) cmd) := by
  rintro ⟨cert⟩
  have eq : s = cert.before := Option.some.inj cert.supplied
  rw [eq,cert.resolved] at failed
  contradiction

theorem noMove {s : State} {cmd : SchemaMove} {b : CatalogObjectContract.Bound} {e : RenameContract.Issue}
    (source : resolve s cmd.target = .ok b) (failed : plan s cmd b = .error e) :
    ¬ Nonempty (Certificate (some s) cmd) := by
  rintro ⟨cert⟩
  have eq : s = cert.before := Option.some.inj cert.supplied
  rw [eq,cert.resolved] at source
  rw [eq,← Except.ok.inj source,cert.permitted] at failed
  contradiction

/-- A successful move binds a registered destination and verifies CREATE there. -/
def Destination (s : State) (cmd : SchemaMove) (oid : Nat) : Prop :=
  cmd.destination ≠ "pg_temp" ∧ ("pg_namespace",cmd.destination) ∈ s.catalog.closedNames ∧
  (∃ row ∈ s.catalog.inventory.owners.objects,
    row.catalog = "pg_namespace" ∧ row.name = cmd.destination ∧ row.oid = oid) ∧
  ∃ role ∈ s.catalog.inventory.owners.roles, role.name = s.catalog.inventory.owners.actor ∧
    (role.superuser = true ∨ cmd.destination ∈ role.createSchemas)

theorem destination_required (cert : Certificate state cmd) :
    Destination cert.before cmd cert.destination := by
  have h := cert.permitted
  let s := cert.before
  change plan s cmd cert.target = .ok (cert.destination,cert.moved) at h
  have normal : placement s cmd cert.target = destination s cmd := by
    cases e : destination s cmd with
    | ok => simp [placement,e]
    | error x => cases x <;> simp [plan,placement,e,bind,Except.bind] at h
  simp only [plan,normal,destination,ns,inside,known,need,bind,Except.bind,pure,Except.pure] at h
  cases closed : (cmd.destination != "pg_temp" &&
      s.catalog.closedNames.contains ("pg_namespace",cmd.destination)) <;>
    simp only [closed,Bool.false_eq_true,ite_false,ite_true] at h
  · contradiction
  cases dst : s.catalog.inventory.owners.objects.find?
      (fun o => o.catalog == "pg_namespace" && o.name == cmd.destination) with
  | none => rw [dst] at h; contradiction
  | some row =>
    rw [dst] at h
    cases actor : s.catalog.inventory.owners.roles.find? (·.name == s.catalog.inventory.owners.actor) with
    | none => rw [actor] at h; contradiction
    | some r =>
      rw [actor] at h
      cases auth : (r.superuser || r.createSchemas.contains row.name) <;>
        simp only [auth,Bool.false_eq_true,ite_false,ite_true] at h
      · contradiction
      have key := List.find?_some dst
      have who := List.find?_some actor
      simp at closed key who
      simp [key.2] at auth
      refine ⟨closed.1,closed.2,
        ⟨row,List.mem_of_find?_eq_some dst,key.1,key.2,?_⟩,
        r,List.mem_of_find?_eq_some actor,who,auth⟩
      repeat' first | contradiction | split at h
      all_goals exact congrArg Prod.fst (Except.ok.inj h)

end SQLean.SchemaMoveContract
