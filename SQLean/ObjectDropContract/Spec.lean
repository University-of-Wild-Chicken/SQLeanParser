import SQLean.RoutineDropContract.Spec

namespace SQLean.ObjectDropContract
open Advanced
open RoutineDropContract (Address)
abbrev Object := ObjectOwnerContract.Object
abbrev Result := RenameContract.Result

def profileName := "sqlean-pg16-object-drop-catalog-v0.1"

/-- Complete per-catalog name observations supply negative lookup evidence.
The dependency graph describes all incoming/outgoing edges for its closed roots. -/
structure State where
  graph : RoutineDropContract.State
  closedNames : List (String × Name)
  /-- True inside an explicit or implicit multi-command transaction, stored function or subtransaction. -/
  inTransactionBlock : Option Bool := none
  databaseEncoding : Option Int := none
  /-- pg_collation.collencoding, with -1 denoting any database encoding. -/
  collationEncodings : List (Nat × Int) := []
  deriving Repr, BEq, Inhabited

private def globalCatalogs := ["pg_extension","pg_namespace","pg_language","pg_publication","pg_event_trigger",
  "pg_foreign_server","pg_foreign_data_wrapper","pg_am"]
private def uniqueCatalogs := globalCatalogs ++ ["pg_type","pg_class","pg_conversion","pg_statistic_ext",
  "pg_ts_config","pg_ts_dict","pg_ts_parser","pg_ts_template"]

def legal (s : State) : Bool :=
  let os := s.graph.names.owners.objects
  RoutineDropContract.legal s.graph && s.closedNames.Nodup &&
    s.graph.names.owners.closedNames?.all (fun keys => s.closedNames.all keys.contains) &&
    os.all (fun o => !globalCatalogs.contains o.catalog || o.schema.isNone) &&
    ((os.filter (fun o => uniqueCatalogs.contains o.catalog)).map (fun o => (o.catalog,o.schema,o.name))).Nodup &&
    (s.collationEncodings.map Prod.fst).Nodup &&
    s.collationEncodings.all (fun (id,e) => e ≥ -1 && (RenameContract.object? s.graph.names "pg_collation" id).isSome) &&
    ((os.filterMap (fun o => do guard (o.catalog == "pg_collation"); let e ← s.collationEncodings.lookup o.oid
                                return (o.schema,o.name,e)))).Nodup

def within (test : Bool) : Result Unit := unless test do throw .outside
def need (test : Bool) (state : String) : Result Unit := unless test do throw (.sql state)

def closedPath (s : State) (catalog : String) (path : List Name) : Result Unit := do
  need (!path.isEmpty && path.length ≤ 3) "42601"
  if let [db,_,_] := path then need (db == s.graph.names.owners.database) "0A000"
  let some name := path.getLast? | throw (.sql "42601")
  within (s.closedNames.contains (catalog,name))
  if let _ :: schema :: _ := path.reverse then
    within (s.closedNames.contains ("pg_namespace",schema))

private def typeTarget (s : State) (domain : Bool) (ref : RoutineTargetType) : Result Object := do
  let (t,mods,leading) ← match ref with
    | .named t => pure (t,t.base.modifiers.map (fun n => Advanced.Expr.literal (.int n)),[])
    | .modified t mods leading => pure (t,mods,leading)
    | .columnType .. => throw (.sql "42601")
  let base := t.lookupType.name.scalarBase
  let (ns,name) ← match base with
    | .text => pure (none,"text") | .json => pure (none,"json") | .name => pure (none,"name")
    | _ => match ConversionContract.typeName (match base with | .intervalRange _ => .interval | x => x) with
      | none => throw .outside | some p => pure p
  closedPath s "pg_type" (leading ++ ns.toList ++ [name])
  let t ← RoutineDropContract.namedType s.graph t mods leading
  need (!domain || t.kind == "d") "42809"
  return t

private def relationKinds : DroppedRelationKind → List String
  | .table => ["r","p"] | .index => ["i","I"] | .sequence => ["S"] | .view => ["v"]
  | .materializedView => ["m"] | .foreignTable => ["f"]

def namedTarget (s : State) (kind : Option DroppedRelationKind) (path : List Name) : Result Object := do
  let catalog := if kind.isSome then "pg_class" else "pg_extension"
  closedPath s catalog path
  if kind.isSome then RoutineDropContract.checkPath s.graph path else need (path.length == 1) "42601"
  let some obj := ObjectOwnerContract.lookup s.graph.names.owners catalog kind.isSome path (fun _ => true)
    | throw (.sql (match kind with | some .table | some .view | some .sequence | some .materializedView => "42P01" | _ => "42704"))
  if let some k := kind then
    need ((relationKinds k).contains obj.kind) "42809"
    within (!(obj.schema.any (·.startsWith "pg_")))
  return obj

private def actorOwns (s : State) (owner : Name) :=
  s.graph.names.owners.roles.any fun r => r.name == owner && (r.name == s.graph.names.owners.actor || r.inherited)

private def superuser (s : State) :=
  s.graph.names.owners.roles.any fun r => r.name == s.graph.names.owners.actor && r.superuser

private def ordinary (s : State) (o : Object) : Result Address := do
  need (RoutineDropContract.mayDrop s.graph o) "42501"
  return RoutineDropContract.objAddr o

private def lookupCollation (s : State) (path : List Name) : Result Object := do
  let owners := s.graph.names.owners
  let ns := (path.reverse[1]?).map List.singleton |>.getD (owners.searchPath.filter (fun n => some n != s.graph.temporarySchema))
  let candidates := owners.objects.filter (fun o => o.catalog == "pg_collation" && some o.name == path.getLast? &&
    o.schema.any ns.contains)
  if candidates.isEmpty then throw (.sql "42704")
  let some encoding := s.databaseEncoding | throw .outside
  within (encoding ≥ 0)
  -- lookup_collation consults ICU's encoding support for a wildcard ICU row.
  -- PG_UTF8 (6) is supported; other ICU combinations need the provider's evidence.
  within (candidates.all fun o => (s.collationEncodings.lookup o.oid).isSome &&
    ["c","d","i"].contains o.kind &&
    (o.kind != "i" || s.collationEncodings.lookup o.oid != some (-1) || encoding == 6))
  let some obj := ns.findSome? (fun n => [encoding,-1].findSome? (fun e =>
        candidates.find? (fun o => o.schema == some n && s.collationEncodings.lookup o.oid == some e)))
    | throw (.sql "42704")
  return obj

private def namedObject (s : State) (k : LabelNamedKind) (path : List Name) : Result Address := do
  let some ns := k.dropScope? | throw .outside
  let catalog := SecurityLabelContract.catalogOf k
  closedPath s catalog path
  if ns then RoutineDropContract.checkPath s.graph path else need (path.length == 1) "42601"
  let owners := s.graph.names.owners
  let search := owners.searchPath.filter (fun n => some n != s.graph.temporarySchema)
  let instance? := ObjectOwnerContract.lookup {owners with searchPath := search} catalog ns path (fun _ => true)
  let o ← if k == .collation then lookupCollation s path else
    match instance? with | some obj => pure obj | none => throw (.sql (if k == .schema then "3F000" else "42704"))
  if k == .schema then within (!o.name.startsWith "pg_")
  if [.tsParser,.tsTemplate,.accessMethod].contains k then
    let schemaOwner := owners.objects.any fun n => n.catalog == "pg_namespace" && some n.name == o.schema && actorOwns s n.owner
    need (superuser s || schemaOwner) "42501"
    return RoutineDropContract.objAddr o
  ordinary s o

def attachedObject (s : State) (k : RenameAttachment) (path : List Name) (name : Name) : Result Address := do
  closedPath s "pg_class" path
  RoutineDropContract.checkPath s.graph path
  let some table := ObjectOwnerContract.lookup s.graph.names.owners "pg_class" true path (fun _ => true)
    | throw (.sql "42P01")
  let catalog := match k with | .rule => "pg_rewrite" | .trigger => "pg_trigger" | .policy => "pg_policy"
  within (s.closedNames.contains (catalog,name))
  let some m := s.graph.names.members.find? (fun m => m.catalog == catalog && m.parentCatalog == "pg_class" &&
          m.parent == table.oid && m.name == name) | throw (.sql "42704")
  within (!(table.schema.any (·.startsWith "pg_")))
  need (superuser s || actorOwns s table.owner) "42501"
  return ⟨m.catalog,m.oid,m.subId⟩

def resolve (guarded : Bool) (lookup : Result Address) : Result (Option Address) := do
  match lookup with
  | .error (.sql code) =>
    if guarded && ["3F000","42P01","42704"].contains code then return none else throw (.sql code)
  | .error .outside => throw .outside
  | .ok a => return some a

def singleTable (name : Name) (guarded cascade : Bool) : ObjectRemoval := ⟨.relations .table false [[name]],guarded,cascade⟩

def singleView (schema : Option Name) (name : Name) (guarded cascade : Bool) : ObjectRemoval :=
  ⟨.relations .view false [schema.toList ++ [name]],guarded,cascade⟩

structure Output where
  after : State
  targets : List (Option Address)
  removed : List Address
  deriving Repr, BEq, Inhabited

/-- Concurrent deletion is a single-index operation outside a transaction
block, with RESTRICT semantics. Object lookup comes later. -/
def concurrent? (cmd : ObjectRemoval) : Option (DroppedRelationKind × Nat) :=
  match cmd.targets with
  | .relations k true paths => some (k, paths.length)
  | _ => none

def checkMode (s : State) (cmd : ObjectRemoval) : Result Unit := do
  if let some (k, n) := concurrent? cmd then
    need (k == .index) "42601"
    let some blocked := s.inTransactionBlock | throw .outside
    need (!blocked) "25001"
    need (n == 1 && !cmd.cascade) "0A000"

def modeConflict (cmd : ObjectRemoval) : Bool :=
  (concurrent? cmd).any fun p => p.1 != .index || p.2 != 1 || cmd.cascade

/-- Array syntax resolves through the element's typarray link. Its
internally owned array cannot be the sole independent DROP root. A
guarded miss may succeed, and a list can also name the owning type. -/
def arrayRoot (cmd : ObjectRemoval) : Bool :=
  match cmd.targets with
  | .types _ [.named t] => !cmd.ifExists && t.lookupType.name.isArray
  | _ => false

private theorem mode_ok {s : State} {cmd : ObjectRemoval}
    (ok : checkMode s cmd = .ok ()) : modeConflict cmd = false := by
  unfold checkMode at ok
  unfold modeConflict
  cases h : concurrent? cmd with
  | none => rfl
  | some p =>
    obtain ⟨k, n⟩ := p
    simp only [h, need, Bind.bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at ok
    repeat' first | contradiction | split at ok
    simp_all [Option.any, bne]

/-- Without a matching pg_collation name, an encoding cannot affect
lookup. A name in an unsearched schema may conservatively keep it open. -/
def needsEncoding (g : RoutineDropContract.State) (cmd : ObjectRemoval) : Bool :=
  match cmd.targets with
  | .named .collation paths => g.names.owners.objects.any fun obj =>
    obj.catalog == "pg_collation" && paths.any (fun path => path.getLast? == some obj.name)
  | _ => false

/-- Object lookup reads the name ledger before the deletion traversal.
The lookup phase never sees a dependency, a closed component or a pin
list. Only collation lookup needs the database and collation encodings. -/
def nameSlice (s : State) (cmd : ObjectRemoval) : State :=
  let coll := needsEncoding s.graph cmd
  {graph := {names := s.graph.names, columns := [], temporarySchema := s.graph.temporarySchema,
             additional := [], dependencies := [], closed := [], pinned := []},
   closedNames := s.closedNames, databaseEncoding := if coll then s.databaseEncoding else none,
   collationEncodings := if coll then s.collationEncodings else []}

/-- In an explicitly closed inventory, a pg_type address below
FirstUnpinnedObjectId is protected by PostgreSQL independently of the
pg_depend rows. Check the actual resolved address, never the spelling. -/
def protectedType (a : Address) := a.catalog == "pg_type" && a.oid < 12000

def targetLookups (s : State) (cmd : ObjectRemoval) : List (Result Address) :=
  match cmd.targets with
    | .types domain ns => ns.map (fun t => typeTarget s domain t >>= ordinary s)
    | .extensions ns => ns.map (fun n => namedTarget s none [n] >>= ordinary s)
    | .relations k _ ps => ps.map (fun p => namedTarget s (some k) p >>= ordinary s)
    | .named k ps => ps.map (namedObject s k)
    | .attached k p n => [attachedObject s k p n]

def lookupTargets (s : State) (cmd : ObjectRemoval) : Result (List (Option Address)) := do
  let lookups := targetLookups s cmd
  need (!lookups.isEmpty) "42601"
  let targets ← lookups.mapM (resolve cmd.ifExists)
  if let .relations .index true _ := cmd.targets then
    for target in targets.reduceOption do
      need (!(RenameContract.object? s.graph.names "pg_class" target.oid).any (·.kind == "I")) "0A000"
  if let first :: _ := targets.reduceOption then
    if s.graph.names.owners.closedNames?.isSome && protectedType first then
      throw (.sql "2BP01")
  return targets

/-- Only removed namespaces and wrappers affect search paths or role grants.
Read their names from the inventory before deletion. -/
def deletionNames (g : RoutineDropContract.State) (removed : List Address) :
    Result (List Name × List Name) := do
  let mut schemaNames := []
  let mut wrappers := []
  for a in removed do
    if ["pg_namespace","pg_foreign_data_wrapper"].contains a.catalog then
      let some obj := RenameContract.object? g.names a.catalog a.oid | throw .outside
      if a.catalog == "pg_namespace" then
        within (!obj.name.startsWith "pg_")
        schemaNames := obj.name :: schemaNames
      else wrappers := obj.name :: wrappers
  return (schemaNames,wrappers)

/-- Apply changes to the role, namespace and collation projections after
the graph traversal has filtered catalog rows and dependencies. -/
def updateMetadata (s : State) (graph : RoutineDropContract.State) (removed : List Address)
    (names : List Name × List Name) : State :=
  let (schemaNames,wrappers) := names
  let owners := graph.names.owners
  let roles := owners.roles.map fun r => {r with createSchemas := r.createSchemas.filter (fun n => !schemaNames.contains n),
                                                 useWrappers := r.useWrappers.filter (fun n => !wrappers.contains n)}
  let owners := {owners with roles, searchPath := owners.searchPath.filter (fun n => !schemaNames.contains n),
                             usableSchemas := owners.usableSchemas.filter (fun n => !schemaNames.contains n)}
  let graph := {graph with names := {graph.names with owners}}
  let encodings := s.collationEncodings.filter (fun t => !removed.contains ⟨"pg_collation",t.1,0⟩)
  {s with graph,collationEncodings := encodings}

def removeTargets (s : State) (cmd : ObjectRemoval) : Result Output := do
  let targets ← lookupTargets (nameSlice s cmd) cmd
  if targets.reduceOption.isEmpty then return ⟨s,targets,[]⟩
  let (graph,removed) ← RoutineDropContract.deleteAddresses s.graph targets.reduceOption cmd.cascade
  let names ← deletionNames s.graph removed
  return ⟨updateMetadata s graph removed names,targets,removed⟩

def transition (s : State) (cmd : ObjectRemoval) : Result Output := do
  checkMode s cmd
  let out ← removeTargets s cmd
  -- A successful independent array deletion would expose incomplete
  -- ownership metadata. Keep prior lookup and dependency errors intact.
  if arrayRoot cmd then throw .outside
  return out

/-- A non-concurrent DROP that fails during name resolution cannot be
rescued by any choice of additional columns or dependency edges. -/
theorem lookup_refusal {s facts : State} {cmd : ObjectRemoval} {code : String}
    (ordinary : concurrent? cmd = none) (same : nameSlice s cmd = facts)
    (failed : lookupTargets facts cmd = .error (.sql code)) :
    transition s cmd = .error (.sql code) := by
  simp [transition, checkMode, ordinary, removeTargets, same, failed, bind, Except.bind, pure, Except.pure]

/-- With no surviving target after IF EXISTS processing, all graph
completions leave the original state intact. -/
theorem lookup_skipped {s facts : State} {cmd : ObjectRemoval} {ts : List (Option Address)}
    (ordinary : concurrent? cmd = none) (same : nameSlice s cmd = facts)
    (resolved : lookupTargets facts cmd = .ok ts) (missing : ts.reduceOption.isEmpty = true)
    (clear : arrayRoot cmd = false) :
    transition s cmd = .ok ⟨s,ts,[]⟩ := by
  simp [transition, checkMode, ordinary, removeTargets, same, resolved, missing,
    clear, bind, Except.bind, pure, Except.pure]

structure Certificate (snapshot : Option State) (cmd : ObjectRemoval) where
  before : State
  supplied : snapshot = some before
  input : legal before = true
  output : Output
  step : transition before cmd = .ok output
  successor : legal output.after = true

theorem noCertificate (failure : transition s cmd = .error issue) :
    ¬ Nonempty (Certificate (some s) cmd) := by
  rintro ⟨⟨before,eq,_,out,step,_⟩⟩
  cases eq
  rw [failure] at step
  contradiction

/-- Once mode checks and lookup succeed, every graph completion with
the internal dependency rejects an independent DROP of this index. -/
theorem ownedIndexRefusal (s : State) (cmd : ObjectRemoval) (i c : Nat)
    (mode : checkMode s cmd = .ok ())
    (resolved : lookupTargets (nameSlice s cmd) cmd = .ok [some ⟨"pg_class",i,0⟩])
    (closed : s.graph.closed.contains ⟨"pg_class",i,0⟩ = true)
    (linked : ⟨⟨"pg_class",i,0⟩,⟨"pg_constraint",c,0⟩,"i"⟩ ∈ s.graph.dependencies) :
    transition s cmd = .error (.sql "2BP01") := by
  have refused := RoutineDropContract.ownedIndexRefusal s.graph i c cmd.cascade closed linked
  simp [transition,mode,removeTargets,resolved,List.reduceOption,refused,bind,Except.bind]

/-- PreventInTransactionBlock runs before the single-index and RESTRICT
checks, and before all catalog lookup and dependency checks. -/
theorem concurrent_blocked {s : State} (busy : s.inTransactionBlock = some true)
    (index : concurrent? cmd = some (.index,n)) :
    transition s cmd = .error (.sql "25001") := by
  have kind : (DroppedRelationKind.index == DroppedRelationKind.index) = true := rfl
  simp [kind,transition,checkMode,index,need,busy,bind,Except.bind,pure,Except.pure,
    throw,throwThe,MonadExceptOf.throw]

def blocked (cmd : ObjectRemoval) : Bool := modeConflict cmd || arrayRoot cmd

theorem no_certificate_of_blocked {cmd : ObjectRemoval} (bad : blocked cmd = true)
    (snapshot : Option State) : ¬ Nonempty (Certificate snapshot cmd) := by
  rintro ⟨cert⟩
  have step := cert.step
  simp only [transition, Bind.bind, Except.bind] at step
  split at step
  · contradiction
  next u check =>
    cases u
    have conflict := mode_ok check
    have arr : arrayRoot cmd = true := by simpa [blocked, conflict] using bad
    rw [arr] at step
    split at step <;> contradiction

/-- A routine deletion graph has no transaction-block observation or
encoding metadata. Keep the full names, pins, graph and attributes. -/
def graphOnly (s : State) : State := {graph := s.graph, closedNames := s.closedNames}

theorem graphOnly_names (s : State) (cmd : ObjectRemoval)
    (other : needsEncoding s.graph cmd = false) :
    nameSlice (graphOnly s) cmd = nameSlice s cmd := by
  simp only [nameSlice,graphOnly,other,Bool.false_eq_true,↓reduceIte]

def graphOutput (o : Output) : Output := {o with after := graphOnly o.after}

private theorem graphOnly_remove (s : State) (cmd : ObjectRemoval)
    (same : nameSlice (graphOnly s) cmd = nameSlice s cmd) :
    removeTargets (graphOnly s) cmd = (removeTargets s cmd).map graphOutput := by
  simp only [removeTargets,same,Bind.bind,Except.bind,pure,Except.pure]
  dsimp only [graphOnly]
  repeat' first | rfl | split

/-- If lookup agrees, erasing transaction and collation information
commutes with every nonconcurrent DROP, even for cascading deletions. -/
theorem graphOnly_transition (s : State) (cmd : ObjectRemoval)
    (ordinary : concurrent? cmd = none)
    (same : nameSlice (graphOnly s) cmd = nameSlice s cmd) :
    transition (graphOnly s) cmd = (transition s cmd).map graphOutput := by
  simp only [transition,checkMode,ordinary,graphOnly_remove s cmd same,Bind.bind,Except.bind,pure,Except.pure]
  cases removeTargets s cmd <;> cases arrayRoot cmd <;> rfl

/-- Relation names that must be looked up before deletion. For triggers,
rules and policies this is the parent relation. -/
def relationPaths (cmd : ObjectRemoval) : List (List Name) :=
  match cmd.targets with
  | .relations _ _ ps => ps
  | .attached _ path _ => [path]
  | _ => []

def relationLookup (s : State) (p : List Name) :=
  ObjectOwnerContract.lookup s.graph.names.owners "pg_class" true p (fun _ => true)

private theorem required {xs : List (Result Address)}
    (ok : xs.mapM (resolve false) = .ok ys) (mem : x ∈ xs) :
    ∃ address, x = .ok address := by
  induction xs generalizing ys with
  | nil => cases mem
  | cons y rest ih =>
    simp only [List.mapM_cons, Bind.bind, Except.bind] at ok
    cases y with
    | error issue => cases issue <;> contradiction
    | ok a =>
      rcases List.mem_cons.mp mem with rfl | more
      · exact ⟨_,rfl⟩
      · simp only [resolve,pure,Except.pure] at ok
        split at ok <;> first | contradiction | exact ih (by assumption) more

/-- Any successful unguarded command must resolve every parent, even
when an earlier path might have failed first on a different execution. -/
theorem Certificate.requiresRelation (cert : Certificate (some s) cmd)
    (requiredName : cmd.ifExists = false) (mem : p ∈ relationPaths cmd) :
    relationLookup s p ≠ none := by
  intro absent
  obtain ⟨_,same,_,_,step,_⟩ := cert
  cases same
  let slice := nameSlice s cmd
  have mapped : ∃ ys, (targetLookups slice cmd).mapM (resolve false) = .ok ys := by
    simp only [transition,removeTargets,lookupTargets,requiredName,Bind.bind,Except.bind] at step
    split at step <;> try contradiction
    cases h : (targetLookups (nameSlice s cmd) cmd).mapM (resolve false) with
    | ok ys => exact ⟨ys,rfl⟩
    | error e =>
      simp only [h] at step
      cases hn : need (!(targetLookups (nameSlice s cmd) cmd).isEmpty) "42601" <;> rw [hn] at step <;> contradiction
  obtain ⟨ys,ok⟩ := mapped
  change ObjectOwnerContract.lookup slice.graph.names.owners "pg_class" true p (fun _ => true) = none at absent
  unfold targetLookups at ok
  unfold relationPaths at mem
  cases h : cmd.targets <;> simp only [h,List.not_mem_nil] at mem ok <;> try contradiction
  case attached k parent n =>
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨a,found⟩ := required ok (List.mem_singleton_self _)
    simp only [attachedObject,absent,Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at found
    repeat' first | contradiction | split at found
  case relations k con paths =>
    obtain ⟨a,found⟩ := required ok (List.mem_map_of_mem mem)
    simp only [namedTarget,Option.isSome_some,↓reduceIte,absent,Bind.bind,Except.bind,
      throw,throwThe,MonadExceptOf.throw] at found
    cases cl : closedPath slice "pg_class" p <;>
      cases ck : RoutineDropContract.checkPath slice.graph p <;>
      simp only [cl,ck] at found <;> contradiction

theorem skipped_map (xs : List (Result Address))
    (miss : ∀ x ∈ xs, resolve true x = .ok none) :
    xs.mapM (resolve true) = .ok (List.replicate xs.length none) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons, miss x (by simp), ih (fun y hy => miss y (by simp [hy])),
      List.replicate_succ, Bind.bind, Except.bind, pure, Except.pure]

theorem noAddresses (n : Nat) :
    (List.replicate n (none : Option Address)).reduceOption = [] := by
  induction n <;> simp_all only [List.replicate_succ,List.reduceOption,List.filterMap_cons,
    id_eq,List.replicate_zero,List.filterMap_nil]

private theorem skipped_targets {s : State} {cmd : ObjectRemoval}
    (guarded : cmd.ifExists = true) (nonempty : relationPaths cmd ≠ [])
    (absent : ∀ p ∈ relationPaths cmd, ∃ n, p = [n] ∧
      s.closedNames.contains ("pg_class", n) = true ∧ relationLookup s p = none) :
    lookupTargets s cmd = .ok (List.replicate (relationPaths cmd).length none) := by
  have single : ∀ n, s.closedNames.contains ("pg_class",n) = true → closedPath s "pg_class" [n] = .ok () := by
    intro n closed
    simp only [closedPath,List.getLast?_cons,List.getLast?_nil,Option.getD_none,closed]
    rfl
  have check : ∀ n, RoutineDropContract.checkPath s.graph [n] = .ok () := fun _ => rfl
  have missed : ∀ x ∈ targetLookups s cmd, resolve true x = .ok none := by
    unfold targetLookups
    unfold relationPaths at nonempty absent
    cases h : cmd.targets <;> simp only [h] at nonempty absent <;> try contradiction
    case attached k p n =>
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      obtain ⟨table,rfl,closed,miss⟩ := absent p (by simp)
      unfold relationLookup at miss
      simp [attachedObject,single table closed,check table,
        miss,resolve,Bind.bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
    case relations k con ps =>
      intro x hx
      obtain ⟨p,mem,rfl⟩ := List.mem_map.mp hx
      obtain ⟨table,rfl,closed,miss⟩ := absent p mem
      unfold relationLookup at miss
      cases k <;> simp [namedTarget,single table closed,check table,
        miss,resolve,Bind.bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  have length : (targetLookups s cmd).length = (relationPaths cmd).length := by
    unfold relationPaths at nonempty
    cases h : cmd.targets <;> simp [h,relationPaths,targetLookups] at nonempty ⊢
  have somePaths : (targetLookups s cmd).isEmpty = false := by
    have : (targetLookups s cmd).length ≠ 0 := by simp [length,nonempty]
    simpa using this
  simp only [lookupTargets,somePaths,guarded,skipped_map _ missed,length,need,Bool.not_false,
    ↓reduceIte,Bind.bind,Except.bind,pure,Except.pure,noAddresses]
  split <;> rfl

/-- A guarded deletion with all targets absent never enters the graph
traversal. Explicit transaction evidence matters for a concurrent index. -/
theorem skipRelations {s : State} {cmd : ObjectRemoval}
    (mode : modeConflict cmd = false) (top : (concurrent? cmd).isSome → s.inTransactionBlock = some false)
    (guarded : cmd.ifExists = true) (nonempty : relationPaths cmd ≠ [])
    (absent : ∀ p ∈ relationPaths cmd, ∃ n, p = [n] ∧
      s.closedNames.contains ("pg_class", n) = true ∧ relationLookup s p = none) :
    transition s cmd = .ok ⟨s,List.replicate (relationPaths cmd).length none,[]⟩ := by
  have check : checkMode s cmd = .ok () := by
    cases h : concurrent? cmd with
    | none => simp [checkMode,h]; rfl
    | some pair =>
      obtain ⟨k,n⟩ := pair
      have block := top (by simp [h])
      simp [modeConflict,h,Option.any,bne] at mode
      simp [checkMode,h,block,mode,need,Bind.bind,Except.bind,pure,Except.pure]
  have clear : arrayRoot cmd = false := by
    unfold relationPaths at nonempty
    cases h : cmd.targets <;> simp [arrayRoot,h] at nonempty ⊢
  have same : lookupTargets (nameSlice s cmd) cmd =
      .ok (List.replicate (relationPaths cmd).length none) :=
    skipped_targets guarded nonempty absent
  simp [transition,check,removeTargets,same,noAddresses,clear,Bind.bind,Except.bind,pure,Except.pure]

end SQLean.ObjectDropContract
