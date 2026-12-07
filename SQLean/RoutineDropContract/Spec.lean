import SQLean.RenameContract.Spec

namespace SQLean.RoutineDropContract
open Advanced
open ObjectOwnerContract (Object)
abbrev Result := RenameContract.Result
abbrev Issue := RenameContract.Issue

def profileName := "sqlean-pg16-routine-drop-catalog-v0.1"

abbrev Address := SecurityLabelContract.Address

structure Dependency where
  dependent : Address
  referenced : Address
  /-- pg_depend.deptype (normal, auto, internal, extension, auto-extension, partition primary/secondary). -/
  kind : String
  deriving Repr, BEq, DecidableEq, Inhabited

structure Column where
  relation : Nat
  number : Int
  name : Name
  typeOid : Nat
  deriving Repr, BEq, Inhabited

structure State where
  names : RenameContract.State
  columns : List Column
  temporarySchema : Option Name
  /-- Addresses such as rewrite rules that have no independent owner entry. -/
  additional : List Address
  dependencies : List Dependency
  /-- Complete deletion dependencies in both directions for these addresses. -/
  closed : List Address
  pinned : List Address
  deriving Repr, BEq, Inhabited

def objAddr (o : Object) : Address := ⟨o.catalog,o.oid,0⟩
private def colAddr (c : Column) : Address := ⟨"pg_class",c.relation,c.number⟩
private def addresses (s : State) := ((s.names.owners.objects.map objAddr ++ s.additional ++ s.columns.map colAddr).eraseDups)

private def covers (xs : List Address) (v : Address) :=
  xs.any fun a => a.oid == v.oid && a.catalog == v.catalog && (a.subId == 0 || a.subId == v.subId)

def legal (s : State) : Bool :=
  let nodes := addresses s
  RenameContract.legal s.names && (s.columns.map colAddr).Nodup && s.additional.Nodup &&
  s.columns.all (fun c => c.number != 0 && (RenameContract.object? s.names "pg_class" c.relation).isSome &&
    (RenameContract.object? s.names "pg_type" c.typeOid).isSome) &&
  [s.closed,s.pinned].all (fun xs => xs.Nodup && xs.all nodes.contains) &&
  s.dependencies.Nodup && s.dependencies.all (fun e =>
    ["n","a","i","e","x","P","S"].contains e.kind && nodes.contains e.dependent && nodes.contains e.referenced)

private def require (p : Bool) (code : String) : Result Unit := unless p do throw (.sql code)
private def within (p : Bool) : Result Unit := unless p do throw .outside
private def known : Option α → Result α | some x => pure x | none => throw .outside

def checkPath (s : State) (path : List Name) : Result Unit := do
  require (!path.isEmpty && path.length ≤ 3) "42601"
  if let [db,_,_] := path then require (db == s.names.owners.database) "0A000"
  if let _ :: ns :: _ := path.reverse then
    require (s.names.owners.objects.any (fun o => o.catalog == "pg_namespace" && o.name == ns)) "3F000"
    require (s.names.owners.usableSchemas.contains ns) "42501"

/-- Built-in typmod input runs during type lookup, before PostgreSQL discards
the resulting typmod when it compares pg_proc argument OIDs. -/
private def modifiersOK (typ : Object) (items : List Advanced.Expr) : Result Unit := do
  match ConversionContract.checkTypeModifiers typ.schema typ.name typ.kind items with
  | .ok () => pure ()
  | .error .outside => throw .outside
  | .error (.sql state) => throw (.sql state)

def namedType (s : State) (ref : ObjectTypeName) (modifiers : List Advanced.Expr) (leading : List Name := []) : Result Object := do
  let d := ref.lookupType
  let base := d.name.scalarBase
  let (schema,name) ← match base with
    | .text => pure (none,"text") | .json => pure (none,"json") | .name => pure (none,"name")
    | _ => known (ConversionContract.typeName (match base with | .intervalRange _ => .interval | x => x))
  let path := leading ++ schema.toList ++ [name]
  checkPath s path
  let some typ := ObjectOwnerContract.lookup s.names.owners "pg_type" true path (fun _ => true)
    | throw (.sql "42704")
  if typ.name == "interval" && !modifiers.isEmpty then
    within (base == .interval || (match base with | .intervalRange _ => true | _ => false))
  modifiersOK typ modifiers
  if d.name.isArray then
    let some oid := typ.arrayOid | throw (.sql "42704")
    known (RenameContract.object? s.names "pg_type" oid)
  else pure typ

private def bindArgument (s : State) (a : RoutineTargetArg) : Result Nat := do
  let t ← match a.type with
    | .named ref => namedType s ref (ConversionContract.modifierExprs ref.base)
    | .modified ref ms leading => namedType s ref ms leading
    | .columnType _ path => do
      require (path.length ≥ 2) "42601"
      let rel := path.dropLast
      checkPath s rel
      let some table := ObjectOwnerContract.lookup s.names.owners "pg_class" true rel (fun _ => true)
        | throw (.sql "42P01")
      let some col := s.columns.find? (fun c => c.relation == table.oid && some c.name == path.getLast?)
        | throw (.sql "42703")
      known (RenameContract.object? s.names "pg_type" col.typeOid)
  return t.oid

private def labelKind : DroppedRoutineKind → LabelRoutineKind
  | .function => .function | .procedure => .procedure | .routine => .routine

/-- Resolve the shared object_with_args grammar. FUNCTION privilege targets admit aggregates. -/
def lookupRoutine (s : State) (kind : DroppedRoutineKind) (t : RoutineTarget) : Result Object := do
  require ((t.arguments.getD []).countP (·.mode != .output) ≤ 100) "54023"
  let arguments := t.arguments.getD []
  let ids ← (arguments.filter (·.mode != .output)).mapM (bindArgument s)
  checkPath s t.path
  let owners := s.names.owners
  let search := owners.searchPath.filter (fun n => s.temporarySchema != some n)
  let o ← RenameContract.resolveRoutineOids {s.names with owners := {owners with searchPath := search}}
    (labelKind kind) t.path ids t.arguments.isSome (!arguments.isEmpty && arguments.all (·.mode == .unspecified))
  return o

private def lookup (s : State) (kind : DroppedRoutineKind) (t : RoutineTarget) : Result Object := do
  let o ← lookupRoutine s kind t
  require (!(kind == .function && o.kind == "a")) "42809"
  return o

private def owns (s : State) (n : Name) := s.names.owners.roles.any (fun r =>
  r.name == n && (r.inherited || r.name == s.names.owners.actor))

def mayDrop (s : State) (o : Object) :=
  (s.names.owners.roles.find? (·.name == s.names.owners.actor)).any (·.superuser) || owns s o.owner ||
  s.names.owners.objects.any (fun ns => ns.catalog == "pg_namespace" && o.schema == some ns.name && owns s ns.owner)

private def implicitlyOwned (kind : String) := kind == "i" || kind == "e"
private def partitionEdge (kind : String) := kind == "P" || kind == "S"

/-- Reachability includes incoming dependency edges and redirection to an internal
owner (e.g. a view's _RETURN rule). Normal edges participate in the CASCADE closure. -/
private def closure (s : State) (roots : List Address) (cascade : Bool) : List Address := Id.run do
  let mut seen := roots.eraseDups
  for _ in List.range (addresses s).length do
    let extra := s.dependencies.filterMap fun edge =>
      if covers seen edge.referenced && (cascade || edge.kind != "n") then some edge.dependent
      else if implicitlyOwned edge.kind && covers seen edge.dependent then some edge.referenced
      else none
    let next := (seen ++ extra).eraseDups
    if next.length == seen.length then break
    seen := next
  return seen

private def remove (s : State) (dropped : List Address) : State :=
  let keep := fun a => !covers dropped a
  let owners := s.names.owners
  let names := {s.names with
    owners := {owners with objects := owners.objects.filter (fun o => keep (objAddr o))}
    relations := s.names.relations.filter (fun r => keep ⟨"pg_class",r.oid,0⟩)
    members := s.names.members.filter (fun m => keep ⟨m.catalog,m.oid,m.subId⟩ && keep ⟨m.parentCatalog,m.parent,0⟩)
    signatures := s.names.signatures.filter (fun r => keep ⟨"pg_proc",r.oid,0⟩)}
  {s with
    names := names
    columns := s.columns.filter (fun c => keep (colAddr c))
    additional := s.additional.filter keep
    dependencies := s.dependencies.filter (fun e => keep e.dependent && keep e.referenced)
    closed := s.closed.filter keep
    pinned := s.pinned.filter keep}

structure Output where
  after : State
  /-- One result per named target in source order, including repeated targets and IF EXISTS misses. -/
  targets : List (Option Nat)
  removed : List Address
  deriving Repr, BEq, Inhabited

/-- gram.y's check_func_name accepts only string components. -/
def malformedName (cmd : RoutineRemoval) :=
  (cmd.first :: cmd.rest).any (fun t => !t.indirection.isEmpty)

/-- PostgreSQL processes the original targets simultaneously. An exposed
whole-object address covers its columns in the dependency relation. -/
def deleteAddresses (s : State) (roots : List Address) (cascade : Bool) : Result (State × List Address) := do
  for a in roots do
    within (s.closed.contains a)
    require (!s.pinned.contains a && !s.dependencies.any (fun e => e.dependent == a &&
      implicitlyOwned e.kind && !covers roots e.referenced)) "2BP01"
  let deleted := closure s roots cascade
  within (deleted.all s.closed.contains)
  require (!deleted.any s.pinned.contains) "2BP01"
  require (s.dependencies.all fun e => !covers deleted e.referenced || covers deleted e.dependent) "2BP01"
  for a in deleted do
    let parents := s.dependencies.filter (fun e => e.dependent == a && partitionEdge e.kind)
    require (parents.isEmpty || parents.any (fun e => covers deleted e.referenced)) "2BP01"
  return (remove s deleted,deleted)

def transition (s : State) (cmd : RoutineRemoval) : Result Output := do
  require (!malformedName cmd) "42601"
  let mut ids := []
  for t in cmd.first :: cmd.rest do
    match lookup s cmd.kind t with
    | .error (.sql code) =>
      if cmd.ifExists && ["42883","42704","3F000","42P01","42703"].contains code then ids := ids ++ [none]
      else throw (.sql code)
    | .error .outside => throw .outside
    | .ok o =>
      require (mayDrop s o) "42501"
      ids := ids ++ [some o.oid]
  let roots := ids.filterMap (fun x => x.map fun oid => SecurityLabelContract.Address.mk "pg_proc" oid 0)
  let (after,removed) ← deleteAddresses s roots cmd.cascade
  return ⟨after,ids,removed⟩

structure Certificate (s : State) (cmd : RoutineRemoval) where
  output : Output
  input : legal s = true
  step : transition s cmd = .ok output
  successor : legal output.after = true

end SQLean.RoutineDropContract
