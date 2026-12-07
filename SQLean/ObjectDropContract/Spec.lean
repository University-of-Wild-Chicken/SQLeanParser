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
    os.all (fun o => !globalCatalogs.contains o.catalog || o.schema.isNone) &&
    ((os.filter (fun o => uniqueCatalogs.contains o.catalog)).map (fun o => (o.catalog,o.schema,o.name))).Nodup &&
    (s.collationEncodings.map Prod.fst).Nodup &&
    s.collationEncodings.all (fun (id,e) => e ≥ -1 && (RenameContract.object? s.graph.names "pg_collation" id).isSome) &&
    ((os.filterMap (fun o => do guard (o.catalog == "pg_collation"); let e ← s.collationEncodings.lookup o.oid
                                return (o.schema,o.name,e)))).Nodup

private def within (test : Bool) : Result Unit := unless test do throw .outside
private def need (test : Bool) (state : String) : Result Unit := unless test do throw (.sql state)

private def closedPath (s : State) (catalog : String) (path : List Name) : Result Unit := do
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

private def namedTarget (s : State) (kind : Option DroppedRelationKind) (path : List Name) : Result Object := do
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

private def attachedObject (s : State) (k : RenameAttachment) (path : List Name) (name : Name) : Result Address := do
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

private def resolve (guarded : Bool) (lookup : Result Address) : Result (Option Address) := do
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

def transition (s : State) (cmd : ObjectRemoval) : Result Output := do
  if let .relations k true paths := cmd.targets then
    need (k == .index) "42601"
    let some blocked := s.inTransactionBlock | throw .outside
    need (!blocked) "25001"
    need (paths.length == 1 && !cmd.cascade) "0A000"
  let lookups := match cmd.targets with
    | .types domain ns => ns.map (fun t => typeTarget s domain t >>= ordinary s)
    | .extensions ns => ns.map (fun n => namedTarget s none [n] >>= ordinary s)
    | .relations k _ ps => ps.map (fun p => namedTarget s (some k) p >>= ordinary s)
    | .named k ps => ps.map (namedObject s k)
    | .attached k p n => [attachedObject s k p n]
  need (!lookups.isEmpty) "42601"
  let targets ← lookups.mapM (resolve cmd.ifExists)
  if let .relations .index true _ := cmd.targets then
    for target in targets.reduceOption do
      need (!(RenameContract.object? s.graph.names "pg_class" target.oid).any (·.kind == "I")) "0A000"
  let (graph,removed) ← RoutineDropContract.deleteAddresses s.graph targets.reduceOption cmd.cascade
  let mut schemaNames := []
  let mut wrappers := []
  for a in removed do
    if ["pg_namespace","pg_foreign_data_wrapper"].contains a.catalog then
      let some obj := RenameContract.object? s.graph.names a.catalog a.oid | throw .outside
      if a.catalog == "pg_namespace" then
        within (!obj.name.startsWith "pg_")
        schemaNames := obj.name :: schemaNames
      else wrappers := obj.name :: wrappers
  let owners := graph.names.owners
  let roles := owners.roles.map fun r => {r with createSchemas := r.createSchemas.filter (fun n => !schemaNames.contains n),
                                                 useWrappers := r.useWrappers.filter (fun n => !wrappers.contains n)}
  let owners := {owners with roles, searchPath := owners.searchPath.filter (fun n => !schemaNames.contains n),
                             usableSchemas := owners.usableSchemas.filter (fun n => !schemaNames.contains n)}
  let graph := {graph with names := {graph.names with owners}}
  let encodings := s.collationEncodings.filter (fun t => !removed.contains ⟨"pg_collation",t.1,0⟩)
  return ⟨{s with graph,collationEncodings := encodings},targets,removed⟩

structure Certificate (snapshot : Option State) (cmd : ObjectRemoval) where
  before : State
  supplied : snapshot = some before
  input : legal before = true
  output : Output
  step : transition before cmd = .ok output
  successor : legal output.after = true

end SQLean.ObjectDropContract
