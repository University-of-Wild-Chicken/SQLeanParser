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
  -- Projected inventories cannot omit the PostgreSQL 16 system pin
  -- for a closed pg_type or pg_proc address below FirstUnpinnedObjectId.
  (s.names.owners.closedNames?.isNone || s.closed.all (fun a =>
    !["pg_proc","pg_type"].contains a.catalog || a.oid ≥ 12000 || s.pinned.contains a)) &&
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
    within (RenameContract.covered s.names "pg_namespace" ns &&
      (s.names.owners.closedNames?.isNone || ns != "pg_temp"))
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
  within (RenameContract.covered s.names "pg_type" name)
  let some typ := ObjectOwnerContract.lookup s.names.owners "pg_type" true path (fun _ => true)
    | throw (.sql "42704")
  if typ.name == "interval" && !modifiers.isEmpty then
    within (base == .interval || (match base with | .intervalRange _ => true | _ => false))
  modifiersOK typ modifiers
  if d.name.isArray then
    let some oid := typ.arrayOid | throw (.sql "42704")
    let arr ← known (RenameContract.object? s.names "pg_type" oid)
    within (s.names.owners.closedNames?.isNone || (arr.implicitArray && arr.schema == typ.schema))
    return arr
  else pure typ

private def bindArgument (s : State) (a : RoutineTargetArg) : Result Nat := do
  let t ← match a.type with
    | .named ref => namedType s ref (ConversionContract.modifierExprs ref.base)
    | .modified ref ms leading => namedType s ref ms leading
    | .columnType _ path => do
      require (path.length ≥ 2) "42601"
      let rel := path.dropLast
      checkPath s rel
      within (rel.getLast?.any (RenameContract.covered s.names "pg_class"))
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

/-- An index internally owned by a constraint cannot be deleted as the
sole root. This check precedes traversal even under CASCADE. -/
theorem ownedIndexRefusal (s : State) (i c : Nat) (cascade : Bool)
    (closed : s.closed.contains ⟨"pg_class",i,0⟩ = true)
    (linked : ⟨⟨"pg_class",i,0⟩,⟨"pg_constraint",c,0⟩,"i"⟩ ∈ s.dependencies) :
    deleteAddresses s [⟨"pg_class",i,0⟩] cascade = .error (.sql "2BP01") := by
  let index : Address := ⟨"pg_class",i,0⟩
  have blocked : s.dependencies.any (fun e => e.dependent == index &&
      implicitlyOwned e.kind && !covers [index] e.referenced) = true := by
    refine List.any_eq_true.mpr ⟨_,linked,?_⟩
    have same : (index == index) = true := by
      change ("pg_class" == "pg_class" && (i == i && (0 : Int) == 0)) = true
      simp
    simp [same,implicitlyOwned,covers,index]
  rw [deleteAddresses,List.forIn_cons,closed,blocked,Bool.not_true,Bool.and_false]
  rfl

/-- Column type references require pg_attribute. All other argument
identities can be checked from the name and signature inventory. -/
def needsColumns (cmd : RoutineRemoval) : Bool :=
  (cmd.first :: cmd.rest).any fun t =>
    (t.arguments.getD []).any fun a => a.type matches .columnType ..

def nameSlice (s : State) (cmd : RoutineRemoval) : State :=
  {names := s.names, temporarySchema := s.temporarySchema,
   columns := if needsColumns cmd then s.columns else [], additional := [],
   dependencies := [], closed := [], pinned := []}

def lookupTargets (s : State) (cmd : RoutineRemoval) : Result (List (Option Nat)) := do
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
  -- Dependency traversal starts after all lookups, including later
  -- targets whose resolution may fail before a pin matters.
  if let first :: _ := ids.reduceOption then
    require (s.names.owners.closedNames?.isNone || first ≥ 12000) "2BP01"
  return ids

def transition (s : State) (cmd : RoutineRemoval) : Result Output := do
  let ids ← lookupTargets (nameSlice s cmd) cmd
  if ids.reduceOption.isEmpty then return ⟨s,ids,[]⟩
  let roots := ids.filterMap (fun x => x.map fun oid => SecurityLabelContract.Address.mk "pg_proc" oid 0)
  let (after,removed) ← deleteAddresses s roots cmd.cascade
  return ⟨after,ids,removed⟩

theorem lookup_refusal {s facts : State} {cmd : RoutineRemoval} {code : String}
    (same : nameSlice s cmd = facts)
    (failed : lookupTargets facts cmd = .error (.sql code)) :
    transition s cmd = .error (.sql code) := by
  simp [transition, same, failed, bind, Except.bind]

theorem lookup_skipped {s facts : State} {cmd : RoutineRemoval} {ts : List (Option Nat)}
    (same : nameSlice s cmd = facts) (resolved : lookupTargets facts cmd = .ok ts)
    (missing : ts.reduceOption.isEmpty = true) :
    transition s cmd = .ok ⟨s,ts,[]⟩ := by
  simp [transition, same, resolved, missing, bind, Except.bind, pure, Except.pure]

structure Certificate (s : State) (cmd : RoutineRemoval) where
  output : Output
  input : legal s = true
  step : transition s cmd = .ok output
  successor : legal output.after = true

theorem noCertificate (failure : transition s cmd = .error issue) :
    ¬ Nonempty (Certificate s cmd) := by
  rintro ⟨cert⟩
  have h := cert.step
  rw [failure] at h
  contradiction

/-- A removal address also covers columns of the same whole object. -/
def Covered (xs : List Address) (v : Address) : Prop :=
  ∃ a ∈ xs, a.oid = v.oid ∧ a.catalog = v.catalog ∧ (a.subId = 0 ∨ a.subId = v.subId)

private theorem covered_iff : covers xs v = true ↔ Covered xs v := by
  simp only [covers,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Covered,and_assoc]

/-- Membership of the explicit address list, independent of the implementation's
round limit. Incoming NORMAL edges require CASCADE. Internal and extension
ownership also permit redirection from a dependent to its owner. -/
inductive Reachable (s : State) (roots : List Address) (cascade : Bool) : Address → Prop where
  | root : a ∈ roots → Reachable s roots cascade a
  | dependent : e ∈ s.dependencies → Reachable s roots cascade a →
      Covered [a] e.referenced → (cascade = true ∨ e.kind ≠ "n") →
      Reachable s roots cascade e.dependent
  | owner : e ∈ s.dependencies → Reachable s roots cascade a →
      Covered [a] e.dependent → (e.kind = "i" ∨ e.kind = "e") →
      Reachable s roots cascade e.referenced

private theorem addressEq : LawfulBEq Address := by
  haveI : ReflBEq Address := by
    constructor
    rintro ⟨n,i,j⟩
    change (n == n && (i == i && j == j)) = true
    simp
  constructor
  rintro ⟨n,i,j⟩ ⟨m,k,l⟩
  change (n == m && (i == k && j == l)) = true → _
  simp

private theorem iterate {f : Nat → List Address → Id (ForInStep (List Address))}
    {inv : List Address → Prop}
    (preserve : ∀ i seen, inv seen → match f i seen with
      | .yield xs | .done xs => inv xs)
    (rounds : List Nat) (init : inv seen) : inv (forIn (m := Id) rounds seen f) := by
  induction rounds generalizing seen with
  | nil => exact init
  | cons x xs ih =>
    have next := preserve x seen init
    simp only [List.forIn_cons,bind,pure]
    cases h : f x seen <;> simp only [h] at next
    · exact next
    · exact ih next

private theorem closure_bounds (s : State) (roots : List Address) (cascade : Bool) :
    roots ⊆ closure s roots cascade ∧
    ∀ a ∈ closure s roots cascade, Reachable s roots cascade a := by
  haveI := addressEq
  let inv := fun seen => roots ⊆ seen ∧ ∀ a ∈ seen, Reachable s roots cascade a
  change inv (closure s roots cascade)
  have start : inv roots.eraseDups :=
    ⟨fun _ h => List.mem_eraseDups.mpr h, fun _ h => .root (List.mem_eraseDups.mp h)⟩
  unfold closure
  refine iterate (inv := inv) ?_ _ start
  · intro i seen start
    have both (next : List Address) (ok : inv next) :
        match (if next.length == seen.length then ForInStep.done seen else .yield next) with
        | .yield xs | .done xs => inv xs := by
      by_cases same : next.length == seen.length <;> simp only [same,↓reduceIte] <;> assumption
    apply both
    constructor
    · intro a ha
      exact List.mem_eraseDups.mpr (List.mem_append_left _ (start.1 ha))
    intro a ha
    rcases List.mem_append.mp (List.mem_eraseDups.mp ha) with prev | extra
    · exact start.2 a prev
    obtain ⟨e,he,how⟩ := List.mem_filterMap.mp extra
    split at how
    next dep =>
      cases how
      obtain ⟨covered,kind⟩ := Bool.and_eq_true_iff.mp dep
      obtain ⟨b,hb,matchObj⟩ := covered_iff.mp covered
      exact .dependent he (start.2 b hb) ⟨b,List.mem_singleton_self _,matchObj⟩
        (by simpa using kind)
    split at how
    next redirect =>
      cases how
      obtain ⟨kind,covered⟩ := Bool.and_eq_true_iff.mp redirect
      obtain ⟨b,hb,matchObj⟩ := covered_iff.mp covered
      exact .owner he (start.2 b hb) ⟨b,List.mem_singleton_self _,matchObj⟩
        (by simpa [implicitlyOwned] using kind)
    contradiction

private theorem delete_bounds {s g : State}
    (ok : deleteAddresses s roots cascade = .ok (g,removed)) :
    g = remove s removed ∧ removed = closure s roots cascade ∧
    removed.all s.closed.contains = true ∧ removed.any s.pinned.contains = false ∧
    ∀ e ∈ s.dependencies, Covered removed e.referenced → Covered removed e.dependent := by
  simp only [deleteAddresses,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  next _ closed =>
    split at ok
    · contradiction
    next _ unpinned =>
      split at ok
      · contradiction
      next _ linked =>
        split at ok
        · contradiction
        cases ok
        simp only [within,require] at closed unpinned linked
        split at closed <;> try contradiction
        split at unpinned <;> try contradiction
        split at linked <;> try contradiction
        rename_i hc hp hl
        simp only [Bool.not_eq_true'] at hp
        simp only [List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at hl
        exact ⟨rfl,rfl,hc,hp,fun e he h =>
          covered_iff.mp ((hl e he).resolve_left (by simp [covered_iff.mpr h]))⟩

/-- The deletion list includes all live roots, contains only reachable
addresses with closed, unpinned dependency evidence, and leaves no
surviving dependent whose reference was removed. -/
structure RemovalBounds (s : State) (roots : List Address) (cascade : Bool)
    (removed : List Address) : Prop where
  targets : roots ⊆ removed
  justified : ∀ a ∈ removed, Reachable s roots cascade a
  observed : removed ⊆ s.closed
  unpinned : ∀ a ∈ removed, a ∉ s.pinned
  references : ∀ e ∈ s.dependencies, Covered removed e.referenced → Covered removed e.dependent

theorem removal_bounds (ok : deleteAddresses s roots cascade = .ok (g,removed)) :
    RemovalBounds s roots cascade removed := by
  haveI := addressEq
  obtain ⟨_,rfl,closed,unpinned,refs⟩ := delete_bounds ok
  obtain ⟨hits,justified⟩ := closure_bounds s roots cascade
  exact ⟨hits,justified,fun _ h => List.contains_iff_mem.mp (List.all_eq_true.mp closed _ h),
    fun _ h mem => (List.any_eq_false.mp unpinned _ h) (List.contains_iff_mem.mpr mem),refs⟩

/-- The filter acts on the entire original inventory at once, retaining
the order of objects, columns and attachment rows that survive. -/
def kept (removed : List Address) (a : Address) := !covers removed a

theorem kept_iff : kept removed a = true ↔ ¬ Covered removed a := by
  simp only [kept,← covered_iff,Bool.not_eq_true',Bool.not_eq_true]

structure Survivors (s g : State) (removed : List Address) : Prop where
  objects : g.names.owners.objects = s.names.owners.objects.filter (fun o => kept removed (objAddr o))
  members : g.names.members = s.names.members.filter (fun m =>
    kept removed ⟨m.catalog,m.oid,m.subId⟩ && kept removed ⟨m.parentCatalog,m.parent,0⟩)
  relations : g.names.relations = s.names.relations.filter (fun r => kept removed ⟨"pg_class",r.oid,0⟩)
  signatures : g.names.signatures = s.names.signatures.filter (fun r => kept removed ⟨"pg_proc",r.oid,0⟩)
  columns : g.columns = s.columns.filter (fun c => kept removed ⟨"pg_class",c.relation,c.number⟩)
  additional : g.additional = s.additional.filter (kept removed)
  edges : g.dependencies = s.dependencies.filter (fun e => kept removed e.dependent && kept removed e.referenced)
  observed : g.closed = s.closed.filter (kept removed)
  pins : g.pinned = s.pinned.filter (kept removed)

theorem removal_survivors (ok : deleteAddresses s roots cascade = .ok (g,removed)) :
    Survivors s g removed := by
  rw [(delete_bounds ok).1]
  constructor <;> rfl

theorem Survivors.object_iff (frame : Survivors s g removed) :
    o ∈ g.names.owners.objects ↔ o ∈ s.names.owners.objects ∧ ¬ Covered removed (objAddr o) := by
  rw [frame.objects,List.mem_filter,kept_iff]

end SQLean.RoutineDropContract
