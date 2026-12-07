import SQLean.ForeignTableContract.Spec
import SQLean.ExtensionContract.Spec
import SQLean.CallableDefinitionContract.Spec
import SQLean.IndexContract.Spec
import SQLean.ViewDefinitionContract.Spec
import SQLean.DDLContract.Spec
import SQLean.TruncateContract.Spec
import SQLean.QueryMaterialization.Spec
import SQLean.MaintenanceContract.Spec
import SQLean.ExplainContract.Spec
import SQLean.SessionGucContract.Spec
import SQLean.CatalogObjectContract.Spec
import SQLean.CallContract.Signature
import SQLean.WithContract.Spec
import SQLean.CTERowsContract.Spec
import SQLean.AssignmentContract
import SQLean.PLpgSQL.Flow

/-! Static PL/pgSQL block typing. Every anonymous block has its own boolean
FOUND variable. PERFORM discards an expression result and may change FOUND at
runtime. This contract records binding, result type and collation without
assuming either value of FOUND or skipping statically unreachable branches. -/
namespace SQLean.PLpgSQL
open Advanced SelectContract

def profileName := "sqlean-pg16-plpgsql-block-v0.1"

structure Local where
  name : Name
  type : ExactType
  constant : Bool
  collation : Option CollationEntry := none
  deriving Repr, BEq, Inhabited

abbrev Locals := List Local

def initialLocals : Locals := [⟨"found", ⟨.bool, true⟩, false,none⟩]

def bindLocal (locals : Locals) (decl : PLLocalDecl) (type : ScalarType) : Locals :=
  ⟨decl.name, ⟨type, !decl.notNull⟩, decl.constant,none⟩ :: locals.filter (fun v => v.name != decl.name)

def localScope (locals : Locals) : SelectContract.Scope :=
  {output := locals.map (fun v => {name := v.name, type := v.type, collation := v.collation.map (·.id)})}

def localNameValid (name : Name) : Bool :=
  !name.isEmpty && !name.toList.contains '\u0000' && name.utf8ByteSize < 64

/-- The bound projection descriptor is captured in declaration scope. -/
structure BoundCursor where
  scroll : Option Bool
  columns : List OutputColumn
  formals : Locals := []
  origin : Option RelationIdentity := none
  cursorable : Bool := true

inductive RowResult where
  | named (columns : List OutputColumn)
  | record
  | triggerUnknown
  | triggerRow (columns : List OutputColumn)
  deriving Repr, BEq

/-- PostgreSQL composite variables carry a row descriptor. SQL table NOT NULL
constraints do not apply to individual fields of a composite value. -/
def nullableFields (cols : List OutputColumn) := cols.map nullableColumn

def tableRow? (catalog : Catalog) (schema : Option Name) (name : Name) : Option (List OutputColumn) := do
  let [table] := catalog.filter (·.matchesReference name schema) | none
  table.columns.mapM fun c => do
    let b ← concreteType c.type
    return ⟨c.name, ⟨b,true⟩, tableColumnCollation table c b⟩

def RowResult.unboundTrigger : RowResult → Bool
  | .triggerUnknown => true | _ => false

def rowResultAccepts : RowResult → List OutputColumn → Bool
  | .triggerUnknown, _ => false
  | .triggerRow expected, cols => expected.length == cols.length && (expected.zip cols).all fun (d,s) =>
      d.type.base == s.type.base || (d.type.base == d.type.base.unmodified && d.type.base == s.type.base.unmodified)
  | .record, cols => !cols.isEmpty
  | .named expected, cols => expected.length == cols.length && (expected.zip cols).all fun (dest,src) =>
      dest.type.base == src.type.base || dest.type.base == src.type.base.unmodified

/-- Visible attributes in a composite array element, in pg_attribute order. -/
structure ArrayAttribute where
  relationOid : Nat
  number : Nat
  name : Name
  typeOid : Nat
  typmod : Int
  collationOid : Nat
  deriving Repr, BEq, Inhabited

/-- Invocation-specific PostgreSQL type identities and the visible composite
    descriptor. A stand-alone CREATE TYPE need not name a selectable table. -/
structure ArrayInvocation where
  arrayOid : Nat
  arrayElementOid : Nat
  elementOid : Nat
  elementArrayOid : Nat
  elementKind : String
  schema : Name
  name : Name
  relationOid : Nat
  attributes : List ArrayAttribute
  deriving Repr, BEq, Inhabited

def ArrayInvocation.descriptor? (i : ArrayInvocation) : Option (List OutputColumn) := do
  let oid := fun (x : Nat) => 0 < x && x < 4294967296
  guard (oid i.arrayOid && oid i.elementOid && oid i.relationOid && i.arrayOid != i.elementOid &&
    i.arrayElementOid == i.elementOid && i.elementArrayOid == i.arrayOid && i.elementKind == "c" &&
    !i.name.isEmpty && !i.schema.isEmpty && (i.attributes.map (·.name)).Nodup &&
    (i.attributes.map (·.number)).Pairwise (· < ·))
  i.attributes.mapM fun a => do
    guard (a.relationOid == i.relationOid && 0 < a.number && a.number ≤ 1600 && !a.name.isEmpty &&
      a.typmod == -1 && a.collationOid == 0)
    let type : ScalarType ← match a.typeOid with
      | 16 => pure .bool | 20 => pure .int64 | 21 => pure .smallInt | 23 => pure .int32
      | 700 => pure .real | 701 => pure .doublePrecision | 1082 => pure .date | 2950 => pure .uuid | _ => none
    return ⟨a.name,⟨type,true⟩,none⟩

/-- The function's outer block retains its arguments through lexical shadowing. -/
structure HeapRelation where
  schema : Name
  name : Name
  oid : Nat
  kind : String
  accessMethod : String
  deriving Repr, BEq, Inhabited

structure Caller where
  privileges : Option PrivilegeContract.State := none
  registry : Option CallContract.Registry := none
  atomic : Bool := false
  catalogObjects : Option CatalogObjectContract.State := none
  settings : Option SessionGucContract.State := none
  materialization : Option MaterializationContract.State := none
  placement : Option PreparedMaterialization.Site := none
  indexes : Option IndexContract.State := none
  foreign : Option ForeignContract.State := none
  foreignTables : Option ForeignTableContract.State := none
  extensions : Option ExtensionContract.State := none
  callables : Option CallableDefinitionContract.State := none
  routineCreation : Option CallContract.CreationContext := none
  tableNamespace : Option TableNamespace.State := none
  views : Option ViewDefinitionContract.State := none
  heaps : List HeapRelation := []
  arrayInvocation : Option ArrayInvocation := none
  routineInvocationTypes : Option (List ScalarType) := none
  /-- Effective strict_multi_assignment error flag captured when this body was compiled. -/
  strictMultiAssignment : Bool := false
  /-- Visible standalone composite types. These descriptors are available only to type lookup. -/
  compositeTypes : Catalog := []
  /-- Expected row descriptor supplied by the caller of a RETURNS record routine. -/
  expectedRecord : Option (List OutputColumn) := none

structure Context where
  conflict : PLConflict := .error
  printStrictParams : Bool := false
  dumpTree : Bool := false
  registry : Option CallContract.Registry := none
  catalog : Catalog := []
  label : Option Name := none
  arguments : Locals := []
  result : Option ScalarType := none
  rangeBindings : List (Name × Local) := []
  blockLabels : List Name := []
  exposeBoundNames : Bool := false
  /-- While elaborating declarations, expose each newly introduced scalar under its block label. -/
  declaringLabel : Option Name := none
  inHandler : Bool := false
  /-- The invocation is non-atomic (top-level DO or an uninterrupted CALL chain)
      and the current block is outside an active subtransaction. -/
  nonAtomic : Bool := true
  setElement : Option ScalarType := none
  cursors : List (Name × BoundCursor) := []
  /-- Descriptors inferred by a preceding OPEN FOR in this lexical sequence. -/
  qualifiedBound : List ((Name × Name) × BoundCursor) := []
  qualifiedRefs : List ((Name × Name) × BoundCursor) := []
  refPortals : List (Name × BoundCursor) := []
  /-- Bound cursor loops own the portal they open for their body. -/
  loopPortals : List Name := []
  /-- Statically known nullness of a constant refcursor name. -/
  constantRows : List Name := []
  constantPortals : List (Name × Bool) := []
  records : List (Name × List OutputColumn) := []
  /-- A RECORD containing an unknown-typed field retains that OID on assignment and return. -/
  unknownFieldRows : List (Name × List (Option ScalarType)) := []
  mutableRows : List (Name × Bool) := [] -- true for RECORD, false for a fixed %ROWTYPE
  rowResult : Option RowResult := none
  rowSet : Bool := false
  outputVariables : Bool := false
  triggerImages : List Name := []
  isolatedAlter : Bool := false
  linearSchema : Bool := false
  activeTable : Option (Name × Name) := none
  viewsCurrent : Bool := true
  readViews : Catalog := []
  arrayFields : Option (List OutputColumn) := none
  transitionTables : Catalog := []
  catalogObjects : Option CatalogObjectContract.State := none
  settings : Option SessionGucContract.State := none
  materialization : Option MaterializationContract.State := none
  placement : Option PreparedMaterialization.Site := none
  indexes : Option IndexContract.State := none
  foreign : Option ForeignContract.State := none
  foreignTables : Option ForeignTableContract.State := none
  extensions : Option ExtensionContract.State := none
  callables : Option CallableDefinitionContract.State := none
  routineCreation : Option CallContract.CreationContext := none
  tableNamespace : Option TableNamespace.State := none
  views : Option ViewDefinitionContract.State := none
  heaps : List HeapRelation := []
  /-- Effective strict_multi_assignment error flag captured when this body was compiled. -/
  strictMultiAssignment : Bool := false
  /-- Visible standalone composite types. These descriptors are available only to type lookup. -/
  compositeTypes : Catalog := []

/-- A quoted local or a procedural loop variable can shadow the positional
parameter spelling. Row metadata belongs to the outer argument only. -/
def Context.arrayElement? (ctx : Context) (locals : Locals) : Option (List OutputColumn) :=
  if locals.any (·.name == "$1") || ctx.cursors.any (·.1 == "$1") || ctx.records.any (·.1 == "$1") then none
  else ctx.arrayFields

def Caller.anonymous (caller : Caller) (catalog : Catalog) : Context :=
  {catalog, nonAtomic := !caller.atomic, registry := caller.registry, catalogObjects := caller.catalogObjects, settings := caller.settings, materialization := caller.materialization, placement := caller.placement, indexes := caller.indexes, foreign := caller.foreign, foreignTables := caller.foreignTables, extensions := caller.extensions, callables := caller.callables, routineCreation := caller.routineCreation, tableNamespace := caller.tableNamespace, views := caller.views, heaps := caller.heaps, strictMultiAssignment := caller.strictMultiAssignment, compositeTypes := caller.compositeTypes}

def Context.compositeRow? (ctx : Context) (schema : Option Name) (name : Name) :=
  tableRow? (ctx.catalog ++ ctx.compositeTypes) schema name

def Context.forAnonymous (ctx : Context) : Context :=
  {catalog := ctx.catalog, transitionTables := ctx.transitionTables, registry := ctx.registry, nonAtomic := ctx.nonAtomic,
   catalogObjects := ctx.catalogObjects, settings := ctx.settings, materialization := ctx.materialization, placement := ctx.placement, indexes := ctx.indexes, foreign := ctx.foreign, foreignTables := ctx.foreignTables, extensions := ctx.extensions, callables := ctx.callables, routineCreation := ctx.routineCreation, tableNamespace := ctx.tableNamespace, views := ctx.views, viewsCurrent := ctx.viewsCurrent, readViews := ctx.readViews, activeTable := ctx.activeTable, heaps := ctx.heaps, strictMultiAssignment := ctx.strictMultiAssignment, compositeTypes := ctx.compositeTypes}

def Context.configure (ctx : Context) (opts : List PLDirective) : Context :=
  opts.foldl (fun c opt => match opt with
    | .variableConflict mode => {c with conflict := mode}
    | .invalidStrictParams _ => c
    | .printStrictParams value => {c with printStrictParams := value}
    | .dump => {c with dumpTree := true}) ctx

/-- A bound name can refer to a caller-selected portal. In this fragment,
cursor FOR creates its own portal from the declaration; generic FETCH and
external procedure/dynamic commands require additional portal-alias analysis. -/
def isolatedBoundNames : PLProgram → Bool
  | .done => true
  | .declared _ body next | .namedBlock _ _ body next | .block body next | .forCursor _ _ _ body next _
  | .forRange _ _ _ _ _ _ body next | .loopStmt _ _ body next => isolatedBoundNames body && isolatedBoundNames next
  | .branch _ yes no next => isolatedBoundNames yes && isolatedBoundNames no && isolatedBoundNames next
  | .cursorAction _ .openCursor next | .cursorAction _ (.openWith _) next | .cursorAction _ .closeCursor next
  | .cursorAction _ (.move _) next | .assign _ _ next | .returnValue _ next | .returnVoid next
  | .raiseMessage _ _ _ next | .raiseStructured _ _ _ next | .assertion _ _ next | .skip next
  | .returnNext _ next | .returnNextOutputs next | .transfer _ _ _ next => isolatedBoundNames next
  | _ => false

/-- Only a straight-line sequence may propagate changed relation definitions into its suffix.
Branches, exception subtransactions and loops require a join of possible catalog states. -/
def simpleLoopBody : PLProgram → Bool
  | .done => true
  | .raiseStructured _ _ _ next | .raiseMessage _ _ _ next | .assign _ _ next | .skip next => simpleLoopBody next
  | _ => false

def linearTableEffects : PLProgram → Bool
  | .done => true
  | .declared _ b .done => linearTableEffects b
  | .forRows _ _ _ body next | .forEachTargets _ _ _ _ body next | .forQuery _ _ _ body next => simpleLoopBody body && linearTableEffects next
  | .sqlStatement (.table _) next | .sqlStatement (.alterTable ..) next | .sqlStatement (.truncate _) next
  | .installRoutine _ _ next | .sqlStatement (.extension _) next | .sqlStatement (.callable _) next | .sqlStatement (.catalog _) next
  | .sqlStatement (.view _) next | .sqlStatement (.index _) next | .sqlStatement (.key _) next
  | .sqlStatement (.materialization _) next | .sqlStatement (.queryInto _) next
  | .sqlStatement (.maintenance _) next | .assign _ _ next | .assignQuery _ _ _ next | .mutation _ _ next
  | .intoRows _ _ _ next | .selectInto _ _ _ _ next | .skip next | .returnValue _ next | .returnSource _ next
  | .returnVoid next => linearTableEffects next
  | _ => false

def embeddedTableStatement : PLTableCommand → Advanced.Statement
  | .create c => .createTable c | .drop n guard cascade => .dropTable n guard cascade

def containsTableEffect : PLProgram → Bool
  | .done => false
  | .declared _ b .done => containsTableEffect b
  | .forRows _ _ _ body next | .forEachTargets _ _ _ _ body next | .forQuery _ _ _ body next => containsTableEffect body || containsTableEffect next
  | .installRoutine .. | .sqlStatement (.extension _) _ | .sqlStatement (.callable _) _ | .sqlStatement (.catalog _) _ => true
  | .sqlStatement (.view _) _ | .sqlStatement (.index _) _ | .sqlStatement (.key _) _
  | .sqlStatement (.materialization _) _ | .sqlStatement (.queryInto _) _
  | .sqlStatement (.table _) _ | .sqlStatement (.alterTable ..) _ => true
  | .sqlStatement _ next | .assign _ _ next | .assignQuery _ _ _ next | .mutation _ _ next
  | .intoRows _ _ _ next | .selectInto _ _ _ _ next | .skip next | .returnValue _ next | .returnSource _ next
  | .returnVoid next => containsTableEffect next
  | _ => false

def Context.forBody (ctx : Context) (body : PLProgram) : Context :=
  {ctx.configure body.options with exposeBoundNames := isolatedBoundNames body.core, linearSchema := linearTableEffects body.core}

def Context.boundValueLocals (ctx : Context) : Locals :=
  if ctx.exposeBoundNames then ctx.cursors.map (fun (name,_) => ⟨name, ⟨.catalogAtom .refcursor,true⟩,false,none⟩)
  else []

def Context.wholeValueUnsupported (ctx : Context) (name : Name) : Bool :=
  ctx.records.any (·.1 == name) || (!ctx.exposeBoundNames && ctx.cursors.any (·.1 == name))

def Context.readCatalog (ctx : Context) := ctx.transitionTables ++ ctx.readViews ++ ctx.catalog

def Context.afterPhysical (ctx : Context) (tables : Catalog) : Context :=
  {ctx with
    catalog := tables, materialization := none, indexes := none
    views := none, viewsCurrent := false, tableNamespace := none, readViews := []}

def indexTarget (ctx : Context) (schema : Option Name) (name : Name) :=
  ctx.catalog.filter (fun t => t.name == name && match schema with
    | some s => t.schema.getD "public" == s | none => t.exposeUnqualified)

def activeTarget (ctx : Context) (schema : Option Name) (name : Name) :=
  ctx.activeTable.any fun id => (indexTarget ctx schema name).any fun t => (t.schema.getD "public",t.name) == id

def Context.viewNamespace (ctx : Context) : TableNamespace.State :=
  let state := ctx.views.getD {}
  ctx.tableNamespace.getD (ViewDefinitionContract.defaultNamespace ctx.catalog
    (state.views.map fun v => ⟨v.schema,v.name⟩) state.temporarySchema)

def afterView (p : Profile) (ctx : Context) (d : ViewDefinition)
    (cert : ViewDefinitionContract.Certificate p ctx.catalog ctx.viewNamespace (ctx.views.getD {}) d) : Context :=
  let ns := ctx.viewNamespace
  let entry : ViewDefinitionContract.Entry := ⟨cert.id.1,cert.id.2,true,ViewContract.viewColumns d.aliases cert.output⟩
  let v := ctx.views.getD {}
  let state := {v with views := v.views.filter (fun e => (e.schema,e.name) != cert.id) ++ [entry]}
  let next := {ns with relations := (ns.relations ++ [cert.id]).eraseDups, types := (ns.types ++ [cert.id]).eraseDups}
  {ctx with
    views := some state, tableNamespace := some next, materialization := none, indexes := none
    readViews := state.views.map (ViewDefinitionContract.entryTable next)}

/-- An extension installation can execute SQL supplied by its package. Only a
catalog-independent suffix can be checked without a post-install inventory. -/
def localSchemaTail : PLProgram → Bool
  | .done => true
  | .skip n | .returnVoid n | .returnValue (.literal _) n | .returnValue .null n => localSchemaTail n
  | _ => false

def installNested (ctx : Context) (h : PLRoutineHeader) (b : PLProgram) :
    Except String (CallContract.Registry × Context) := do
  let some reg := ctx.registry | throw "registry"
  let some site := ctx.routineCreation | throw "namespace"
  unless site.namespaces.Nodup && site.namespaces.all localNameValid && site.writableSchemas.Nodup &&
      site.writableSchemas.all site.namespaces.contains && site.currentSchema.all site.namespaces.contains do throw "namespace"
  let some namespaceName := h.schema.orElse (fun _ => site.currentSchema) | throw "3F000"
  unless site.namespaces.contains namespaceName do throw "3F000"
  unless site.writableSchemas.contains namespaceName do throw "42501"
  unless h.properties.isEmpty && h.defaults.isEmpty && h.writtenTypes.isEmpty && h.typeColumns.isEmpty &&
      h.arguments.length ≤ 100 && h.arguments.all (fun arg => arg.mode == .input &&
        arg.name.all (fun n => localNameValid n && !n.startsWith "$") && (RoutineContract.routineType arg.type).isSome) do throw "signature"
  unless (h.arguments.filterMap RoutineArgument.name).Nodup do throw "42P13"
  let routine := {h.definition b with schema := some namespaceName}
  let previous := reg.definitions.filter fun old => old.name == h.name && old.schema == some namespaceName &&
    CallContract.signature old == CallContract.signature routine
  unless previous.isEmpty do throw (if h.replace then "replacement" else "42723")
  let arguments := h.arguments.zipIdx.flatMap fun (arg,i) =>
    let t := ((RoutineContract.routineType arg.type).getD .text).unmodified
    (("$" ++ toString (i+1)) :: arg.name.toList).map fun n => (⟨n,⟨t,true⟩,false,none⟩ : Local)
  let inner := {ctx.forAnonymous with label := some h.name, arguments, nonAtomic := false, activeTable := none}
  let inner ← match h.result with
    | .voidFunction | .procedure => pure inner
    | .scalar t | .setOf t =>
      let some ty := RoutineContract.routineType t | throw "result"
      pure (if h.result matches .setOf _ then {inner with setElement := some ty.unmodified} else {inner with result := some ty.unmodified})
    | _ => throw "result"
  return ({reg with definitions := reg.definitions ++ [routine]},inner)

def keyColumns (c : PLKeyConstraint) := match c.key with | .unique ns | .primaryKey ns => ns

def primaryKey (c : PLKeyConstraint) := match c.key with | .primaryKey _ => true | _ => false

def constraintIndex? (ctx : Context) (c : PLKeyConstraint) : Option CreateIndex := do
  let [t] := indexTarget ctx c.table.schema c.table.name | none
  let s ← ctx.indexes
  let known := IndexContract.objectNames ctx.catalog s
  let stem := if primaryKey c then t.name ++ "_pkey" else String.intercalate "_" (t.name :: keyColumns c) ++ "_key"
  let n ← match c.label with
    | some n => pure n
    | none =>
      let candidates := (List.range (known.length+1)).map (fun i => stem ++ (if i = 0 then "" else toString i))
      candidates.find? (fun n => !known.contains (IndexContract.object t n))
  guard (DDLContract.exactName n)
  return {
    name := some n, schema := c.table.schema, table := t.name, unique := true
    keys := (keyColumns c).map (fun col => {name := col}), concurrently := false
    ifNotExists := false, only := false, method := none, includes := [], nullsNotDistinct := none}

def afterConstraint (ctx : Context) (c : PLKeyConstraint) (n : Name) : Context :=
  let cols := keyColumns c
  let primary := primaryKey c
  let tables := ctx.catalog.map fun t =>
    if (indexTarget ctx c.table.schema c.table.name).contains t then
      {t with
       namedKeys := t.namedKeys ++ [(n,cols)], primaryKey := if primary then cols else t.primaryKey
       uniqueKeys := if primary || t.uniqueKeys.contains cols then t.uniqueKeys else t.uniqueKeys ++ [cols]
       columns := t.columns.map (fun col => if primary && cols.contains col.name then {col with nullable := some false} else col)}
    else t
  {ctx.afterPhysical tables with indexes := ctx.indexes}


def Context.special (ctx : Context) (name : Name) : Bool :=
  (name == "$1" && ctx.arrayFields.isSome) || ctx.cursors.any (·.1 == name) || ctx.records.any (·.1 == name)

def Context.hideSpecial (ctx : Context) (name : Name) : Context :=
  {ctx with constantRows := ctx.constantRows.erase name, unknownFieldRows := ctx.unknownFieldRows.filter (·.1 != name), loopPortals := ctx.loopPortals.erase name, refPortals := ctx.refPortals.filter (·.1 != name), constantPortals := ctx.constantPortals.filter (·.1 != name), triggerImages := ctx.triggerImages.erase name, cursors := ctx.cursors.filter (·.1 != name), records := ctx.records.filter (·.1 != name), mutableRows := ctx.mutableRows.filter (·.1 != name)}

def Context.withRefPortal (ctx : Context) (name : Name) (scroll : Option Bool) (cols : List OutputColumn)
    (origin : Option RelationIdentity := none) : Context :=
  {ctx with refPortals := (name, ⟨scroll,cols,[],origin,true⟩) :: ctx.refPortals.filter (·.1 != name)}

def Context.portal? (ctx : Context) (n : Name) := (ctx.cursors.lookup n).orElse fun _ => ctx.refPortals.lookup n

def Context.startNamed (ctx : Context) (label : Name) : Context :=
  {ctx with
    blockLabels := label :: ctx.blockLabels
    declaringLabel := some label
    qualifiedBound := ctx.qualifiedBound.filter (·.1.1 != label)
    qualifiedRefs := ctx.qualifiedRefs.filter (·.1.1 != label)}

def Context.endDecls (ctx : Context) : Context := {ctx with declaringLabel := none}

def Context.qualifyLocal (ctx : Context) (v : Local) : Context :=
  match ctx.declaringLabel with
  | none => ctx
  | some n => {ctx with rangeBindings := (n,v) :: ctx.rangeBindings}

def Context.blockNameFree (ctx : Context) (loops : List (Option Name)) (label : Name) : Bool :=
  !ctx.blockLabels.contains label && !loops.contains (some label) && ctx.label != some label &&
    !ctx.special label && !ctx.rangeBindings.any (·.1 == label)

def Context.blockTarget? (ctx : Context) (label field : Name) : Option Local := do
  guard (ctx.blockLabels.contains label && !ctx.special label)
  let (_,v) ← ctx.rangeBindings.find? (fun (q,v) => q == label && v.name == field)
  return v

def Context.afterScalar (ctx : Context) (d : PLLocalDecl) (collation : Option CollationEntry := none) : Context := Id.run do
  let hidden := ctx.hideSpecial d.name
  let next := match RoutineContract.routineType d.type with
    | none => hidden
    | some t => hidden.qualifyLocal ⟨d.name, ⟨t,!d.notNull⟩, d.constant,collation⟩
  if d.constant && RoutineContract.routineType d.type == some (.catalogAtom .refcursor) then
    let nonnull := match d.initializer with
      | none | some .null => some false | some (.literal (.text _)) => some true | _ => none
    if let some value := nonnull then return {next with constantPortals := (d.name,value) :: next.constantPortals}
  return next

def Context.withCursor (ctx : Context) (name : Name) (scroll : Option Bool) (cols : List OutputColumn) (formals : Locals := [])
    (origin : Option RelationIdentity := none) (cursorable : Bool := true) : Context :=
  let inner := ctx.hideSpecial name
  let cursor : BoundCursor := ⟨scroll,cols,formals,origin,cursorable⟩
  {inner with
    cursors := (name,cursor) :: inner.cursors
    qualifiedBound := (inner.declaringLabel.map fun l => ((l,name),cursor)).toList ++ inner.qualifiedBound}

def Context.withQualifiedRef (ctx : Context) (label name : Name) (scroll : Option Bool) (cols : List OutputColumn) :=
  {ctx with qualifiedRefs := ((label,name),⟨scroll,cols,[],none,true⟩) :: ctx.qualifiedRefs.filter (·.1 != (label,name))}

def Context.qualifiedPortal? (ctx : Context) (label name : Name) :=
  (ctx.qualifiedBound.lookup (label,name)).orElse fun _ => ctx.qualifiedRefs.lookup (label,name)

def unknownQualifier (ctx : Context) (locals : Locals) (n : Name) :=
  !ctx.special n && !ctx.blockLabels.contains n && ctx.label != some n && !locals.any (·.name == n) &&
  !ctx.arguments.any (·.name == n) && !ctx.rangeBindings.any (·.1 == n) && !(["old","new"] : List Name).contains n

private def physicalRelation? (ctx : Context) (name : Name) (schema : Option Name) : Option RelationIdentity := do
  let [tab] := ctx.catalog.filter (·.matchesReference name schema) | none
  return tab.identity

/-- A single ungrouped, unsorted scan of an ordinary relation has an identifiable
base relation. Planner/executor cursor position and child-table rows remain runtime facts. -/
def cursorOrigin? (ctx : Context) (q : Advanced.Query) : Option RelationIdentity := do
  let .select s := q.body | none
  let some (.table name _ _ schema) := s.source | none
  guard (q == {body := .select s} && s.items == [.all none none] && s.whereClause.isNone &&
    !s.distinct && s.distinctOn.isEmpty && s.groupBy.isEmpty && s.having.isNone &&
    !ctx.transitionTables.any (·.matchesReference name schema))
  physicalRelation? ctx name schema

def writeOrigin? (ctx : Context) : PLPositionedWrite → Option RelationIdentity
  | .update schema name .. | .delete schema name _ => physicalRelation? ctx name schema

/-- A positionable refcursor obtains its identity from its known OPEN or from
the bound FOR that opens it. The cursor datum may contain any portal name. -/
def positionedOrigin? (ctx : Context) (cursor : Name) : Option RelationIdentity := do
  let decl ← if ctx.loopPortals.contains cursor then ctx.cursors.lookup cursor else ctx.refPortals.lookup cursor
  decl.origin

def Context.withRecord (ctx : Context) (name : Name) (cols : List OutputColumn) : Context :=
  let inner := ctx.hideSpecial name
  {inner with records := (name, cols) :: inner.records}

def Context.withConstantRow (ctx : Context) (name : Name) (cols : List OutputColumn) : Context :=
  let inner := ctx.withRecord name cols
  {inner with constantRows := name :: inner.constantRows}

def Context.withMutableRow (ctx : Context) (name : Name) (dynamic : Bool) (cols : List OutputColumn) : Context :=
  let inner := ctx.withRecord name (nullableFields cols)
  {inner with mutableRows := (name,dynamic) :: inner.mutableRows}

def Context.needsReturn (ctx : Context) : Bool := !ctx.outputVariables && (ctx.result.isSome || (ctx.rowResult.isSome && !ctx.rowSet))

def rowVariable? : Advanced.Expr → Option Name
  | .column none n none => some n
  | .parameter (.numbered i) => some ("$" ++ toString i)
  | _ => none

def Context.returnedRow? (ctx : Context) (e : Advanced.Expr) : Option (List OutputColumn) := do
  let n ← rowVariable? e
  let cols ← ctx.records.lookup n
  guard (!cols.isEmpty)
  return cols

def Context.rowDestination? (ctx : Context) (targets : List Name) : Option Name := do
  let [n] := targets | none
  guard (ctx.mutableRows.lookup n).isSome
  return n

def Context.unknownRecord (ctx : Context) (name : Name) : Bool :=
  (ctx.mutableRows.lookup name == some true || ctx.triggerImages.contains name) && (ctx.records.lookup name).any List.isEmpty

def Context.forHandler (ctx : Context) : Context :=
  {(ctx.hideSpecial "sqlstate").hideSpecial "sqlerrm" with inHandler := true}

def withoutScalar (locals : Locals) (name : Name) := locals.filter (·.name != name)

def recordShape (ctx : Context) (name : Name) (cols : List OutputColumn) : Prop :=
  ctx.label ≠ some name ∧ ctx.blockLabels.contains name = false ∧ (ctx.rangeBindings.map Prod.fst).contains name = false ∧
  (cols.map (·.name)).Nodup ∧ cols.all (fun c => c.collation == c.type.base.defaultCollation) = true

instance (ctx : Context) (name : Name) (cols : List OutputColumn) : Decidable (recordShape ctx name cols) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- A dynamic descriptor can be established by an assignment. Once known,
keeping its shape invariant across nested branches and loops makes the field
facts used after a control-flow join sound. -/
def assignedRow? (ctx : Context) (name : Name) (cols : List OutputColumn) : Option Context := do
  guard ((ctx.unknownFieldRows.lookup name).isNone)
  let dynamic ← ctx.mutableRows.lookup name
  let before ← ctx.records.lookup name
  if dynamic then
    guard (!cols.isEmpty && decide (recordShape ctx name cols))
    guard (before.isEmpty || before == nullableFields cols)
    return ctx.withMutableRow name true cols
  guard (before.length == cols.length && (cols.zip before).all fun (src,dest) => implicitCast src.type.base dest.type.base)
  return ctx

def assignUnknownFields? (ctx : Context) (name : Name) (types : List (Option ScalarType)) : Option Context := do
  guard (types.any Option.isNone && ctx.mutableRows.lookup name == some true && ctx.records.lookup name == some [])
  guard ((ctx.unknownFieldRows.lookup name).all (· == types))
  return {ctx with unknownFieldRows := (name,types) :: ctx.unknownFieldRows.filter (·.1 != name)}

def localSelect (values : List Advanced.Expr) (predicate : Option Advanced.Expr) : Advanced.Query :=
  {body := .select {items := values.map (fun e => .expression e none), whereClause := predicate}}

/-- Anonymous ROW attributes have positional names. A SELECT target resolves a bare
unknown to text, so its output models a ROW field only after the field has a type. -/
def constructorQuery? (es : List Advanced.Expr) : Option Advanced.Query := do
  guard (!es.any (fun e => e matches .null | .literal (.text _)))
  let items := es.zipIdx.map fun (e,i) => Advanced.SelectItem.expression e (some ("f" ++ toString (i + 1)))
  return {body := .select {items}}

/-- SQLSTATE and SQLERRM are read-only text in the handler action; they
shadow same-named outer variables while the handler executes. -/
def handlerLocals (locals : Locals) : Locals :=
  [⟨"sqlstate", ⟨.text, false⟩, true,none⟩, ⟨"sqlerrm", ⟨.text, false⟩, true,none⟩] ++
    locals.filter (fun v => v.name != "sqlstate" && v.name != "sqlerrm")

def Context.entryLocals (ctx : Context) : Locals :=
  initialLocals ++ ctx.arguments.filter (fun v => v.name != "found")

def rangeIndex (name : Name) : Local := ⟨name, ⟨.int32, true⟩, false,none⟩

def rangeLocals (locals : Locals) (indexName : Name) : Locals :=
  rangeIndex indexName :: locals.filter (fun v => v.name != indexName)

def Context.enterRange (ctx : Context) (label : Option Name) (indexName : Name) : Context :=
  {ctx.hideSpecial indexName with rangeBindings := (label.map (fun n => (n, rangeIndex indexName))).toList ++ ctx.rangeBindings}

def expressionScope (ctx : Context) (locals : Locals) : Scope :=
  let bindings := ctx.rangeBindings ++ ctx.label.toList.flatMap fun label =>
    ctx.entryLocals.map (fun v => (label, v))
  let qualified := (bindings.map Prod.fst).eraseDups.flatMap fun label =>
    let entries := (bindings.filterMap (fun (n, v) => if n == label then some v else none)).eraseDupsBy
      (fun a b => a.name == b.name)
    (Scope.ofOutput label (localScope entries).output).relations
  {localScope (locals ++ ctx.boundValueLocals) with relations := qualified ++ ctx.records.flatMap (fun (n,cs) => (Scope.ofOutput n cs).relations)}

inductive BindIssue where | unsupported | ambiguous | missingParameter | missingField
  deriving BEq, Repr

/-- Leaf references are interpreted by the enclosing PL expression or
embedded SQL statement. Compound constructors share one traversal. -/
abbrev BindLeaf := Advanced.Expr → Except BindIssue Advanced.Expr

mutual
  def bindExpr (leaf : BindLeaf) (expr : Advanced.Expr) : Except BindIssue Advanced.Expr :=
    match expr with
    | .aggregate fn arg distinct => return .aggregate fn (← bindExpr leaf arg) distinct
    | .countAll => return .countAll
    | e@(.literal _) | e@(.null) | e@(.decimal _) | e@(.contextValue _) => pure e
    | e@(.column ..) | e@(.parameter _) => leaf e
    | .binary op l r => return .binary op (← bindExpr leaf l) (← bindExpr leaf r)
    | .concat l r => return .concat (← bindExpr leaf l) (← bindExpr leaf r)
    | .distinctFrom l r neg => return .distinctFrom (← bindExpr leaf l) (← bindExpr leaf r) neg
    | .pattern l r op => return .pattern (← bindExpr leaf l) (← bindExpr leaf r) op
    | .regex l r ci neg => return .regex (← bindExpr leaf l) (← bindExpr leaf r) ci neg
    | .unary op arg => return .unary op (← bindExpr leaf arg)
    | .cast arg t => return .cast (← bindExpr leaf arg) t
    | .collate arg name => return .collate (← bindExpr leaf arg) name
    | .isNull arg neg => return .isNull (← bindExpr leaf arg) neg
    | .nullIf l r => return .nullIf (← bindExpr leaf l) (← bindExpr leaf r)
    | .jsonAccess op l r => return .jsonAccess op (← bindExpr leaf l) (← bindExpr leaf r)
    | .jsonExistence op l r => return .jsonExistence op (← bindExpr leaf l) (← bindExpr leaf r)
    | .containment l r flip => return .containment (← bindExpr leaf l) (← bindExpr leaf r) flip
    | .overlap l r => return .overlap (← bindExpr leaf l) (← bindExpr leaf r)
    | .quantifiedComparison op quant l r =>
      return .quantifiedComparison op quant (← bindExpr leaf l) (← bindExpr leaf r)
    | .extract field arg => return .extract field (← bindExpr leaf arg)
    | .pgScalar form args => return .pgScalar form (← bindExprList leaf args)
    | .substring form args => return .substring form (← bindExprList leaf args)
    | .call name args => return .call name (← bindExprList leaf args)
    | .namedCall name args => return .namedCall name (← bindExprArgs leaf args)
    | .coalesce args => return .coalesce (← bindExprList leaf args)
    | .greatest args => return .greatest (← bindExprList leaf args)
    | .least args => return .least (← bindExprList leaf args)
    | .array args => return .array (← bindExprList leaf args)
    | .row args => return .row (← bindExprList leaf args)
    | .subscript base indices => return .subscript (← bindExpr leaf base) (← bindExprIndices leaf indices)
    | .caseExpr operand arms other =>
      return .caseExpr (← bindExprOption leaf operand) (← bindExprArms leaf arms) (← bindExprOption leaf other)
    | .inList arg vals => return .inList (← bindExpr leaf arg) (← bindExprList leaf vals)
    | .between arg lo hi neg => return .between (← bindExpr leaf arg) (← bindExpr leaf lo) (← bindExpr leaf hi) neg
    | _ => .error .unsupported
  termination_by sizeOf expr
  decreasing_by all_goals (simp_all <;> omega)

  def bindExprList (leaf : BindLeaf) (exprs : List Advanced.Expr) : Except BindIssue (List Advanced.Expr) :=
    match exprs with
    | [] => pure []
    | e :: es => return (← bindExpr leaf e) :: (← bindExprList leaf es)
  termination_by sizeOf exprs
  decreasing_by all_goals (simp_all <;> omega)

  def bindExprOption (leaf : BindLeaf) (expr : Option Advanced.Expr) : Except BindIssue (Option Advanced.Expr) :=
    match expr with
    | none => pure none
    | some e => return some (← bindExpr leaf e)
  termination_by sizeOf expr
  decreasing_by all_goals (simp_all <;> omega)

  def bindExprArgs (leaf : BindLeaf) (args : List CallArgument) : Except BindIssue (List CallArgument) :=
    match args with
    | [] => pure []
    | .positional e :: rest => return .positional (← bindExpr leaf e) :: (← bindExprArgs leaf rest)
    | .named n e spelling :: rest => return .named n (← bindExpr leaf e) spelling :: (← bindExprArgs leaf rest)
  termination_by sizeOf args
  decreasing_by all_goals (simp_all <;> omega)

  def bindExprArms (leaf : BindLeaf) (arms : List (Advanced.Expr × Advanced.Expr)) :
      Except BindIssue (List (Advanced.Expr × Advanced.Expr)) :=
    match arms with
    | [] => pure []
    | (test, val) :: rest => return ((← bindExpr leaf test), (← bindExpr leaf val)) :: (← bindExprArms leaf rest)
  termination_by sizeOf arms
  decreasing_by all_goals (simp_all <;> omega)

  def bindExprIndices (leaf : BindLeaf) (indices : List Subscript) : Except BindIssue (List Subscript) :=
    match indices with
    | [] => pure []
    | .index e :: rest => return .index (← bindExpr leaf e) :: (← bindExprIndices leaf rest)
    | .slice lo hi :: rest =>
      return .slice (← bindExprOption leaf lo) (← bindExprOption leaf hi) :: (← bindExprIndices leaf rest)
  termination_by sizeOf indices
  decreasing_by all_goals (simp_all <;> omega)
end

private def scalarLeaf (ctx : Context) : BindLeaf
  | e@(.column qualifier name none) => do
    if qualifier.isNone && ctx.wholeValueUnsupported name then throw .unsupported
    if let some n := qualifier then
      if ctx.unknownRecord n then throw .unsupported
      if let some cols := ctx.records.lookup n then
        if !cols.any (·.name == name) then
          if ctx.rangeBindings.any (·.1 == n) then throw .unsupported
          throw .missingField
    if qualifier.isNone || qualifier == ctx.label || ctx.rangeBindings.any (fun p => some p.1 == qualifier) ||
        ctx.records.any (fun p => some p.1 == qualifier) then return e
    throw .unsupported
  | .parameter (.numbered n) =>
    if ctx.label.isSome && n > 0 && !ctx.special ("$" ++ toString n) then pure (.column none ("$" ++ toString n)) else .error .unsupported
  | _ => .error .unsupported

def scalarBinding (ctx : Context) (expr : Advanced.Expr) := bindExpr (scalarLeaf ctx) expr

def scalarSQL (ctx : Context) (expr : Advanced.Expr) : Option Advanced.Expr :=
  (scalarBinding ctx expr).toOption

def scalarSQLList (ctx : Context) (exprs : List Advanced.Expr) :=
  (bindExprList (scalarLeaf ctx) exprs).toOption

def scalarSQLOption (ctx : Context) (expr : Option Advanced.Expr) :=
  (bindExprOption (scalarLeaf ctx) expr).toOption

def scalarSQLArgs (ctx : Context) (args : List CallArgument) :=
  (bindExprArgs (scalarLeaf ctx) args).toOption

def scalarSQLArms (ctx : Context) (arms : List (Advanced.Expr × Advanced.Expr)) :=
  (bindExprArms (scalarLeaf ctx) arms).toOption

def scalarSQLIndices (ctx : Context) (indices : List Subscript) :=
  (bindExprIndices (scalarLeaf ctx) indices).toOption

def blockScalar (expr : Advanced.Expr) := (scalarSQL {} expr).isSome

/-- PL lexical slots are separate from SQL relation namespaces. The first
matching slot is the nearest declaration; labeled arguments and shadowed
loop indexes retain their own qualified slots. -/
def slots (ctx : Context) (locals : Locals) : List (Option Name × Local) :=
  (locals ++ ctx.boundValueLocals).map (fun v => (none, v)) ++ ctx.records.flatMap (fun (n,cs) => cs.map fun c => (some n, ⟨c.name,c.type,false,none⟩)) ++ ctx.rangeBindings.map (fun (n, v) => (some n, v)) ++
    ctx.label.toList.flatMap (fun n => ctx.entryLocals.map (fun v => (some n, v)))

def queryParams (ctx : Context) (locals : Locals) : SelectContract.ParameterEnv :=
  (slots ctx locals).zipIdx.map fun ((_,v),i) => ⟨i+1,v.type.base.dataType,v.type.nullable⟩

/-- SPI exposes a PL variable's declared type modifier. SQL protocol parameters
carry just the type OID, so restore the modifier on the already-typed value. -/
private def slotExpression (index : Nat) (binding : Local) : Advanced.Expr :=
  let param := Advanced.Expr.parameter (.numbered (index+1))
  let value := if binding.type.base == binding.type.base.unmodified then param else .cast param binding.type.base.dataType
  match binding.collation with
  | none => value
  | some entry =>
    -- A scalar subquery exposes a stored result-column collation at implicit strength.
    .scalarQuery {body := .select {items := [.expression (.collate value [entry.schema,entry.name]) none]}}

private def queryLeaf (ctx : Context) (locals : Locals) (scope : Scope) : BindLeaf
  | e@(.column qual name schema) => do
    if schema.isSome then
      if qual.any (fun n => ctx.records.any (·.1 == n)) then throw .unsupported
      return e
    let column := (scope.columns qual).any (·.name == name)
    let whole := qual.isNone && !(scope.matchingRelations name).isEmpty
    if ctx.conflict == .useColumn && (column || whole) then return e
    if qual.any ctx.unknownRecord then throw .unsupported
    if (qual.isNone && ctx.wholeValueUnsupported name) || qual.any (fun n => ctx.cursors.any (·.1 == n)) then throw .unsupported
    if qual.any (fun n => ctx.records.any (·.1 == n)) && !(slots ctx locals).any (fun (q,v) => q == qual && v.name == name) then
      if qual.any (fun n => !(scope.matchingRelations n).isEmpty) then throw .unsupported
      throw .missingField
    let some ((_,binding),i) := (slots ctx locals).zipIdx.find? (fun ((q,v),_) => q == qual && v.name == name) | return e
    if ctx.conflict == .useVariable then return slotExpression i binding
    if column || whole then
      throw .ambiguous
    -- Qualified SQL field notation can also denote F(table_whole_row).
    if qual.any (fun n => !(scope.matchingRelations n).isEmpty) then throw .unsupported
    return slotExpression i binding
  | .parameter (.numbered n) => do
    let name := "$" ++ toString n
    if ctx.special name then throw .unsupported
    let some ((_,binding),i) := (slots ctx locals).zipIdx.find? (fun ((q,v),_) => q.isNone && v.name == name) | throw .missingParameter
    return slotExpression i binding
  | _ => .error .unsupported

def rowSelect? (q : Advanced.Query) : Option Advanced.Select := do
  let .select s := q.body | none
  guard (q.ctes.isEmpty && !q.recursive && q.locking.isEmpty && s.groupBy.isEmpty && s.having.isNone &&
    s.distinctOn.isEmpty && s.source.all (fun | .table .. | .rangeFunction .. | .functionTable .. | .join .. => true | _ => false))
  return s

/-- For a join tree the SQL namespace of each ON differs from the final
output. Leave SQL references intact only when the PL namespace cannot bind
them. The underlying SQL source derivation checks the actual join scope. -/
private def sqlJoinLeaf (ctx : Context) (locals : Locals) : BindLeaf
  | e@(.column qual name none) => do
    let head := qual.getD name
    if ctx.special head || ctx.label == some head || ctx.blockLabels.contains head ||
       ctx.rangeBindings.any (·.1 == head) || locals.any (·.name == head) then throw .unsupported
    return e
  | _ => .error .unsupported

/-- Inside a nested SQL query each CTE, set operand and join has its own
namespace. A SQL-only derivation applies when no expression can bind a PL
variable. Numbered parameters and unsupported expression forms fail this test. -/
private def closedRowExpr (ctx : Context) (locals : Locals) (e : Advanced.Expr) : Bool :=
  match e with
  | .countAll => true
  | .aggregate _ arg _ => (bindExpr (sqlJoinLeaf ctx locals) arg).isOk
  | .binary _ l r => closedRowExpr ctx locals l && closedRowExpr ctx locals r
  | _ => (bindExpr (sqlJoinLeaf ctx locals) e).isOk

mutual
  def closedRowQuery (ctx : Context) (locals : Locals) : Nat → Advanced.Query → Bool
    | 0, _ => false
    | fuel+1, q =>
      let expr := closedRowExpr ctx locals
      q.ctes.all (fun c => closedRowQuery ctx locals fuel c.query) && q.orderBy.all (fun o => expr o.expr) &&
        q.limit.all expr && q.offset.all expr && q.locking.isEmpty && match q.body with
        | .namedWindows s ds es => NamedWindow.inert ds && es.isEmpty && closedRowQuery ctx locals fuel {body := .select s}
        | .fetchWithTies child => closedRowQuery ctx locals fuel child
        | .values rows => rows.all (·.all expr)
        | .set _ _ l r => closedRowQuery ctx locals fuel l && closedRowQuery ctx locals fuel r
        | .select s =>
          s.items.all (fun
            | .all none none => true
            | .all (some n) none => (sqlJoinLeaf ctx locals (.column none n)).isOk
            | .all _ _ => false
            | .expression e _ => expr e) &&
          s.source.all (closedRowFrom ctx locals fuel) && s.whereClause.all expr &&
          s.groupBy.all expr && s.having.all expr && s.distinctOn.all expr

  def closedRowFrom (ctx : Context) (locals : Locals) : Nat → Advanced.From → Bool
    | 0, _ => false
    | fuel+1, .decorated base _ args => closedRowFrom ctx locals fuel base && args.all (closedRowExpr ctx locals)
    | _+1, .table .. => true
    | _+1, .functionTable _ es | _+1, .xmlTable _ es .. => es.all (closedRowExpr ctx locals)
    | _+1, .rangeFunction e .. => closedRowExpr ctx locals e
    | fuel+1, .derivedAnonymous q _ | fuel+1, .derived q .. => closedRowQuery ctx locals fuel q
    | fuel+1, .join _ l r condition => closedRowFrom ctx locals fuel l && closedRowFrom ctx locals fuel r &&
        match condition with | .on e => closedRowExpr ctx locals e | _ => true
end

def planColumn (opts : List ExplainOption) : OutputColumn :=
  let type := match ExplainContract.resultType opts with
    | .text => ScalarType.text | .xml => .catalogAtom .xml | .json => .json
  ⟨"QUERY PLAN",⟨type,false⟩,type.defaultCollation⟩

def materializationClosed (ctx : Context) (locals : Locals) (fuel : Nat) : MaterializationDDL → Bool
  | .create _ _ _ _ _ query _ => closedRowQuery ctx locals fuel query
  | .refresh .. => true

private def plainJoin (ctx : Context) (locals : Locals) : Advanced.From → Bool
  | .table .. => true
  | .join _ left right cond => plainJoin ctx locals left && plainJoin ctx locals right &&
      match cond with
      | .on e => (bindExpr (sqlJoinLeaf ctx locals) e).isOk
      | _ => true
  | _ => false

/-- In a sole function source, the function arguments are outside the
namespace of the rows it returns. PL lexical names become parameters there. -/
def boundRowSource (ctx : Context) (locals : Locals) : Option Advanced.From → Except BindIssue (Option Advanced.From)
  | some source@(.join ..) =>
    if plainJoin ctx locals source then pure (some source) else throw .unsupported
  | some (.functionTable spec calls) => do
    return some (.functionTable spec (← calls.mapM (bindExpr (queryLeaf ctx locals .empty))))
  | some (.rangeFunction call alias cols lateral ord) => do
    let bound ← bindExpr (queryLeaf ctx locals .empty) call
    return some (.rangeFunction bound alias cols lateral ord)
  | other => .ok other

private def boundItems (ctx : Context) (locals : Locals) (scope : Scope) (items : List Advanced.SelectItem) :
    Except BindIssue (List Advanced.SelectItem) := do
  let leaf := queryLeaf ctx locals scope
  items.mapM fun
    | i@(.all qualifier _) => do
      if qualifier.any (fun n => ctx.records.any (·.1 == n)) then throw .unsupported
      return i
    | .expression e alias => do return .expression (← bindExpr leaf e) (some (outputName e alias))

/-- Retain PostgreSQL's raw target labels when a PL variable becomes a typed
parameter. An ORDER BY bare output label takes precedence over input names. -/
def boundQuery (ctx : Context) (locals : Locals) (scope : Scope) (q : Advanced.Query) (s : Advanced.Select) :
    Except BindIssue Advanced.Query := do
  let leaf := queryLeaf ctx locals scope
  let items ← boundItems ctx locals scope s.items
  let names := s.items.flatMap fun
    | .all qualifier schema => (scope.starColumns qualifier schema).map (·.name)
    | .expression e alias => [outputName e alias]
  let orders ← q.orderBy.mapM fun o => do
    if let .column none n none := o.expr then
      if names.contains n then return o
    return {o with expr := ← bindExpr leaf o.expr}
  let predicate ← bindExprOption leaf s.whereClause
  let limit ← bindExprOption leaf q.limit
  let offset ← bindExprOption leaf q.offset
  return {q with body := .select {s with items, whereClause := predicate}, orderBy := orders, limit, offset}

def mutationTarget? : WithBody → Option Advanced.From
  | .insert i => some (.table i.table i.alias [] i.schema)
  | .update u => some (.table u.table u.alias [] u.schema)
  | .delete d => some (.table d.table d.alias [] d.schema)
  | .query _ => none

/-- SQL target names, written columns and stars retain their syntax.
INSERT values see lexical PL slots alone. UPDATE/DELETE reads and all
RETURNING expressions see the target relation and PL names together. -/
def boundMutation (ctx : Context) (locals : Locals) (scope : Scope) : WithBody → Except BindIssue WithBody
  | .query _ => throw .unsupported
  | .insert i => do
    if i.onConflict.isSome then throw .unsupported
    let value := queryLeaf ctx locals {}
    let input ← match i.source with
      | .defaultValues => pure InsertSource.defaultValues
      | .values rows => pure (.values (← rows.mapM (fun row => row.mapM (bindExpr value))))
      | .valuesWithDefaults rows => pure (.valuesWithDefaults (← rows.mapM (fun row => row.mapM (bindExprOption value))))
      | .query _ => throw .unsupported
    return .insert {i with source := input, returning := ← boundItems ctx locals scope i.returning}
  | .update u => do
    if u.fromSource.isSome then throw .unsupported
    let readValue := queryLeaf ctx locals scope
    let assignments ← u.assignments.mapM fun a => do return {a with value := ← bindExpr readValue a.value}
    let whereClause ← bindExprOption readValue u.whereClause
    let returning ← boundItems ctx locals scope u.returning
    return .update {u with assignments, whereClause, returning}
  | .delete d => do
    if d.usingSource.isSome then throw .unsupported
    let whereClause ← bindExprOption (queryLeaf ctx locals scope) d.whereClause
    let returning ← boundItems ctx locals scope d.returning
    return .delete {d with whereClause, returning}

/-- Only an ordinary physical heap target guarantees the built-in TID
system attribute. Its identity is independent of the writable user columns. -/
def returningTid? (ctx : Context) (locals : Locals) (i : Insert) : Option OutputColumn := do
  let [.expression (.column qualifier "ctid" none) alias] := i.returning | none
  guard (qualifier.all (· == i.alias.getD i.table) && closedRowExpr ctx locals (.column qualifier "ctid"))
  let [table] := ctx.catalog.filter (·.matchesReference i.table i.schema) | none
  let some schema := table.schema | none
  let [h] := ctx.heaps.filter (fun h => h.schema == schema && h.name == table.name) | none
  guard (0 < h.oid && h.oid < 4294967296 && h.kind == "r" && h.accessMethod == "heap" &&
    (ctx.heaps.filter (·.oid == h.oid)).length == 1 && !table.columns.any (·.name == "ctid"))
  return ⟨alias.getD "ctid",⟨.catalogAtom .tid,false⟩,none⟩

def closedMerge (ctx : Context) (locals : Locals) (fuel : Nat) (m : Merge) : Bool :=
  let closed := closedRowExpr ctx locals
  closedRowFrom ctx locals fuel m.source && closed m.on && m.clauses.all fun w =>
    w.condition.all closed && match w.action with
    | .update assignments => assignments.all (fun a => closed a.value)
    | .updateSets xs => (MutationContract.mergeAssignedValues xs).any (fun pairs => pairs.all (fun p => closed p.2))
    | .updateTargets writes => writes.all fun (t,e) => closed e && (t.indices.flatMap Subscript.expressions).all closed
    | .insertTargets ts values _ => values.all closed && ts.all fun t => (t.indices.flatMap Subscript.expressions).all closed
    | .insert _ values _ => values.all closed
    | _ => true

def ioSetting : GucCommand → Bool
  | .set _ n _ | .assign _ [n] _ => n.toLower == "effective_io_concurrency"
  | _ => false

inductive MutationValid (profile : Profile) (ctx : Context) (locals : Locals) :
    WithBody → List OutputColumn → Prop where
  | returningTid (system : returningTid? ctx locals i = some col)
      (write : MutationValid profile ctx locals (.insert {i with returning := []}) []) :
      MutationValid profile ctx locals (.insert i) [col]
  | checked (target : mutationTarget? cmd = some relation)
      (exactSlots : (slots ctx locals).all (fun (_,v) => concreteType v.type.base.dataType == some v.type.base) = true)
      (source : SourceValid profile ctx.catalog (queryParams ctx locals) [] (some relation) scope [])
      (binding : boundMutation ctx locals scope cmd = .ok sql)
      (analysis : WithContract.BodyValid profile ctx.catalog (queryParams ctx locals) [] sql output uses) :
      MutationValid profile ctx locals cmd output

inductive RowsValid (profile : Profile) (ctx : Context) (locals : Locals) (q : Advanced.Query) :
    List OutputColumn → Prop where
  | cte (closed : closedRowQuery ctx locals fuel q = true)
      (certificate : CTERowsContract.Certificate profile ctx.readCatalog [] none q) :
      RowsValid profile ctx locals q certificate.output
  | checked (shape : rowSelect? q = some s)
      (exactSlots : (slots ctx locals).all (fun (_,v) => concreteType v.type.base.dataType == some v.type.base) = true)
      (sourceBound : boundRowSource ctx locals s.source = .ok from_)
      (source : SourceValid profile ctx.readCatalog (queryParams ctx locals) [] from_ scope sourceUses)
      (bound : boundQuery ctx locals scope q {s with source := from_} = .ok sql)
      (analysis : QueryValid profile ctx.readCatalog (queryParams ctx locals) [] sql output uses) :
      RowsValid profile ctx locals q output
  | grouped (shape : rowSelect? q = some s)
      (exactSlots : (slots ctx locals).all (fun (_,v) => concreteType v.type.base.dataType == some v.type.base) = true)
      (sourceBound : boundRowSource ctx locals s.source = .ok from_)
      (source : SourceValid profile ctx.readCatalog (queryParams ctx locals) [] from_ scope sourceUses)
      (bound : boundQuery ctx locals scope q {s with source := from_} = .ok sql)
      (analysis : AggregateContract.Derivation profile ctx.readCatalog (queryParams ctx locals) sql output uses) :
      RowsValid profile ctx locals q output

/-- A plain aggregate without grouping computes exactly one count. For the
stock bigint/integer comparison, bind and check its complete source and
predicate using a constant projection with the same FROM and WHERE. -/
def countComparisonInput? (q : Advanced.Query) : Option Advanced.Query := do
  let .select s := q.body | none
  guard (q == {body := .select s} && !s.distinct && s.groupBy.isEmpty && s.distinctOn.isEmpty && s.having.isNone)
  let [.expression (.binary op .countAll (.literal (.int n))) none] := s.items | none
  guard ([BinOp.eq,.ne,.lt,.le,.gt,.ge].contains op && n ≤ 2147483647)
  return {body := .select {s with items := [.expression (.literal (.int 1)) none]}}

inductive QueryValue (profile : Profile) (ctx : Context) (locals : Locals) : Advanced.Query → ExactType → Prop where
  | single (rows : RowsValid profile ctx locals q [col]) :
      QueryValue profile ctx locals q {col.type with nullable := true}
  | countComparison (shape : countComparisonInput? q = some source) (rows : RowsValid profile ctx locals source cols) :
      QueryValue profile ctx locals q ⟨.bool,false⟩

inductive RowTargets (locals : Locals) (emptyNull : Bool) : List OutputColumn → List Name → Prop where
  | nil : RowTargets locals emptyNull [] []
  | cons (binding : locals.find? (·.name == name) = some target)
      (writable : target.constant = false)
      (cast : implicitCast col.type.base target.type.base = true)
      (nullable : (target.type.nullable || (!emptyNull && !col.type.nullable)) = true)
      (tail : RowTargets locals emptyNull cs ns) : RowTargets locals emptyNull (col :: cs) (name :: ns)

mutual
  inductive ScalarValid (profile : Profile) (ctx : Context) (locals : Locals) : Advanced.Expr → ExprType → Prop where
    | typed (lowered : scalarSQL ctx expr = some sql)
        (valid : ExprValidCore (QueryValid profile [] []) [] [] (expressionScope ctx locals) sql type [])
        (collation : ExprCollationValidCore (QueryValid profile [] []) profile [] [] (expressionScope ctx locals) sql type d) :
        ScalarValid profile ctx locals expr type

    /-- A source-free SELECT with one unaliased target and no clauses yields
    exactly one row. Its projected type resolves an unknown value to TEXT. -/
    | singletonSelect (child : ScalarValid profile ctx locals e type) :
        ScalarValid profile ctx locals (.scalarQuery {body := .select {items := [.expression e none]}}) (some (projectedType type))
    | queryValue (value : QueryValue profile ctx locals q t) :
        ScalarValid profile ctx locals (.scalarQuery q) (some t)
    | registered (supplied : ctx.registry = some reg) (operands : CallInputs profile ctx locals args inputs)
        (binding : CallContract.FunctionBinding reg name args inputs r)
        (result : r.result = .scalar declared) (oid : RoutineContract.routineType declared = some t) :
        ScalarValid profile ctx locals (.call name args) (some ⟨t.unmodified,true⟩)

  inductive CallInputs (profile : Profile) (ctx : Context) (locals : Locals) :
      List Advanced.Expr → List ScalarInput → Prop where
    | nil : CallInputs profile ctx locals [] []
    | cons (typed : ScalarValid profile ctx locals e t) (tail : CallInputs profile ctx locals es ts) :
        CallInputs profile ctx locals (e :: es) (scalarInput e t :: ts)
end

def diagnosticArea (stacked : Bool) : PLDiagnostic → Bool
  | .context => true
  | .rowCount | .routineOid => !stacked
  | _ => stacked

def diagnosticFits (d : PLDiagnostic) (target : ScalarType) : Bool :=
  match d with
  | .rowCount => implicitCast .int64 target || target.isString
  | .routineOid => target.isString
  | _ => target.isString

def diagnosticAssignment (locals : Locals) (stacked : Bool) (entry : Name × PLDiagnostic) : Bool :=
  diagnosticArea stacked entry.2 && (locals.find? (·.name == entry.1)).any
    (fun v => !v.constant && diagnosticFits entry.2 v.type.base)

/-- SLICE zero assigns a potentially NULL scalar element. A positive slice
assigns a subarray; actual dimensions and bounds are execution-dependent. -/
def foreachFits (slice : Nat) (element : ScalarType) (dest : Local) : Bool :=
  !dest.constant && slice ≤ 2147483647 &&
    (if slice == 0 then !dest.type.base.isArray && dest.type.nullable && implicitCast element dest.type.base
     else dest.type.base.isArray && implicitCast element.asArray dest.type.base)

inductive MessageValid (profile : Profile) (ctx : Context) (locals : Locals) : Option Advanced.Expr → Prop where
  | none : MessageValid profile ctx locals none
  | some (typed : ScalarValid profile ctx locals expr type) : MessageValid profile ctx locals (some expr)

/-- A scalar assignment with an admitted PostgreSQL conversion and a
statically non-null source when the target requires one. -/
def valueAssignable (expr : Advanced.Expr) (type : ExprType) (target : ScalarType) : Bool :=
  AssignmentContract.assignable expr type target ||
    ((target == .catalogAtom .refcursor || target == .array .text) && (expr matches .literal (.text _)))

inductive ValueFits (profile : Profile) (ctx : Context) (locals : Locals) (target : ExactType) : Advanced.Expr → Prop where
  | typed (expression : ScalarValid profile ctx locals expr type)
      (cast : valueAssignable expr type target.base = true)
      (nulls : (target.nullable || !ExprType.nullable type) = true) : ValueFits profile ctx locals target expr

/-- Array stores can address a scalar local, a qualified scalar in a named
block, or a known field of a writable composite record. -/
inductive ArrayTargetError where | constant | unknownVariable | unknownRecord | missingField | nonArray
  deriving BEq, Repr

def writableTarget (ctx : Context) (locals : Locals) (name : Name) (field : Option Name) :
    Except ArrayTargetError ExactType := do
  if ctx.constantRows.contains name then throw .constant
  let localType := fun (v : Local) => if v.constant then Except.error ArrayTargetError.constant else pure v.type
  match field with
    | none => do
      let some v := locals.find? (·.name == name) | throw .unknownVariable
      localType v
    | some f => do
      if let some v := ctx.blockTarget? name f then localType v else
        let some fields := ctx.records.lookup name | throw .unknownRecord
        if fields.isEmpty || (ctx.mutableRows.lookup name).isNone then throw .unknownRecord
        let some col := fields.find? (·.name == f) | throw .missingField
        pure col.type

def diagnosticFieldAssignment (ctx : Context) (locals : Locals) (stacked : Bool)
    (entry : (Name × Option Name) × PLDiagnostic) : Bool :=
  diagnosticArea stacked entry.2 &&
    (writableTarget ctx locals entry.1.1 entry.1.2).toOption.any (fun t => diagnosticFits entry.2 t.base)

inductive FieldDestinations (ctx : Context) (locals : Locals) (strict : Bool) :
    List (Name × Option Name) → List OutputColumn → Prop where
  | nil : FieldDestinations ctx locals strict [] []
  | cons (binding : writableTarget ctx locals name field = .ok dest) (coerce : implicitCast c.type.base dest.base)
      (nulls : dest.nullable || (strict && !c.type.nullable))
      (tail : FieldDestinations ctx locals strict ts cs) :
      FieldDestinations ctx locals strict ((name,field) :: ts) (c :: cs)

def arrayTarget (ctx : Context) (locals : Locals) (name : Name) (field : Option Name) : Except ArrayTargetError ScalarType := do
  let ty ← writableTarget ctx locals name field
  if ty.base.isArray then return ty.base
  throw .nonArray

def boundExpressions (indices : List Subscript) : List Advanced.Expr :=
  indices.flatMap fun | .index e => [e] | .slice lo hi => lo.toList ++ hi.toList

inductive ArrayBounds (profile : Profile) (ctx : Context) (locals : Locals) : List Advanced.Expr → Prop where
  | nil : ArrayBounds profile ctx locals []
  | cons (expr : ScalarValid profile ctx locals e type) (coerce : subscriptBoundSignature (scalarInput e type) = true)
      (tail : ArrayBounds profile ctx locals rest) : ArrayBounds profile ctx locals (e :: rest)

def storeTargetType (array : ScalarType) (indices : List Subscript) : ExactType :=
  ⟨if indices.any (fun | .slice .. => true | _ => false) then array else array.arrayElement, true⟩

inductive FieldValues (profile : Profile) (ctx : Context) (locals : Locals) : List OutputColumn → List Advanced.Expr → Prop where
  | nil : FieldValues profile ctx locals [] []
  | cons (fits : ValueFits profile ctx locals col.type e) (rest : FieldValues profile ctx locals cs es) :
      FieldValues profile ctx locals (col :: cs) (e :: es)

/-- A native anonymous row constructor retains the expression OIDs and typmods.
A bare string or NULL has unknown OID until given an explicit cast. -/
def constructorType (e : Advanced.Expr) (actual : ExprType) : Option ScalarType :=
  if e matches .literal (.text _) | .null then none else actual.map (·.base)

def RowResult.acceptsConstructor (r : RowResult) (types : List (Option ScalarType)) : Bool :=
  match r with
  | .record => true
  | .triggerUnknown => false
  | .named cols | .triggerRow cols =>
    types.length == cols.length && (types.zip cols).all fun (t,c) =>
      t.any fun b => b == c.type.base || b.unmodified == c.type.base

inductive ConstructorFields (p : Profile) (ctx : Context) (locals : Locals) :
    List Advanced.Expr → List (Option ScalarType) → Prop where
  | nil : ConstructorFields p ctx locals [] []
  | cons (scalar : ScalarValid p ctx locals e t) (tail : ConstructorFields p ctx locals es types) :
      ConstructorFields p ctx locals (e :: es) (constructorType e t :: types)

inductive CompositeValue (profile : Profile) (ctx : Context) (locals : Locals) (shape : RowResult) : Advanced.Expr → Prop where
  | null : CompositeValue profile ctx locals shape .null
  | constructor (fields : ConstructorFields profile ctx locals es types) (fits : shape.acceptsConstructor types = true) :
      CompositeValue profile ctx locals shape (.row es)
  | unknownFields (record : (rowVariable? e).bind (fun n => ctx.unknownFieldRows.lookup n) = some types)
      (fits : shape.acceptsConstructor types = true) : CompositeValue profile ctx locals shape e
  | typedNull (source : ctx.compositeRow? schema table = some cols) (fits : rowResultAccepts shape cols = true) :
      CompositeValue profile ctx locals shape (.cast .null ⟨.named schema table,[]⟩)
  | image (undetermined : shape.unboundTrigger = true) (original : ctx.triggerImages.contains name = true) :
      CompositeValue profile ctx locals shape (.column none name none)
  | bound (record : ctx.returnedRow? e = some cols) (fits : rowResultAccepts shape cols = true) :
      CompositeValue profile ctx locals shape e
  | rowCast (source : ctx.compositeRow? schema table = some cols) (values : FieldValues profile ctx locals cols es)
      (fits : rowResultAccepts shape cols = true) :
      CompositeValue profile ctx locals shape (.cast (.row es) ⟨.named schema table,[]⟩)

inductive Initializer (profile : Profile) (ctx : Context) (locals : Locals) (target : ExactType) : Option Advanced.Expr → Prop where
  | omitted (nullable : target.nullable = true) : Initializer profile ctx locals target none
  | value (fits : ValueFits profile ctx locals target expr) : Initializer profile ctx locals target (some expr)

/-- A declaration initializer sees earlier declarations and outer variables.
Only the remainder of the list and the block body see the new variable. -/
inductive Declarations (profile : Profile) (ctx : Context) : Locals → List Name → List PLLocalDecl → Locals → Prop where
  | nil : Declarations profile ctx locals seen [] locals
  | cons (name : localNameValid d.name = true) (fresh : d.name ∉ seen)
      (wf : DataTypeWellFormed d.type) (concrete : RoutineContract.routineType d.type = some type)
      (init : Initializer profile ctx locals ⟨type, !d.notNull⟩ d.initializer)
      (tail : Declarations profile ctx (bindLocal locals d type) (d.name :: seen) ds final) :
      Declarations profile ctx locals seen (d :: ds) final

def cursorFormals? (formals : List (Name × DataType)) : Option Locals := do
  guard (formals.map Prod.fst).Nodup
  formals.mapM fun (name,t) => do
    guard (localNameValid name && decide (DataTypeWellFormed t))
    let base ← RoutineContract.routineType t
    guard (base == base.unmodified)
    return ⟨name, ⟨base,true⟩, false,none⟩

def Context.forCursorQuery (ctx : Context) (cursor : Name) (args : Locals) : Context :=
  let hidden := args.foldl (fun c v => c.hideSpecial v.name) ctx
  {hidden with rangeBindings := args.map (fun v => (cursor,v)) ++ hidden.rangeBindings}

def cursorQueryLocals (locals args : Locals) : Locals :=
  args ++ locals.filter (fun v => !args.any (·.name == v.name))

/-- Named arguments occupy their declared slot. A positional argument uses
its source position, including earlier named arguments in the count. Every
slot must be assigned exactly once. -/
def cursorActuals? (formals : Locals) (args : List CallArgument) : Option (List (Advanced.Expr × Local)) := do
  guard (formals.length == args.length)
  let slots ← args.zipIdx.mapM fun (arg, i) => do
    let p ← match arg with
      | .positional _ => formals[i]?
      | .named n _ .assignment => formals.find? (·.name == n)
      | .named _ _ .arrow => none
    return (arg.expression,p)
  guard (slots.map (fun (_,v) => v.name)).Nodup
  return slots

inductive ActualValues (profile : Profile) (ctx : Context) (locals : Locals) : List (Advanced.Expr × Local) → Prop where
  | nil : ActualValues profile ctx locals []
  | cons (fits : ValueFits profile ctx locals slot.type e) (rest : ActualValues profile ctx locals xs) :
      ActualValues profile ctx locals ((e,slot) :: xs)

inductive CursorArguments (profile : Profile) (ctx : Context) (locals formals : Locals) (args : List CallArgument) : Prop where
  | assigned (resolution : cursorActuals? formals args = some assignedValues) (values : ActualValues profile ctx locals assignedValues) :
      CursorArguments profile ctx locals formals args

/-- Cursor SQL captures the lexical namespace at its declaration. Opening it in
a nested scope changes the argument values available at runtime, while the
declared bindings and result descriptor remain fixed. -/
inductive AliasIssue where | missing | unsupported

/-- A scalar alias retains its source declaration's type, nullability and write permission.
Fixed row aliases preserve their descriptor. A mutable RECORD may acquire a new
descriptor through either name, which needs shared descriptor state. -/
def aliasBinding (ctx : Context) (locals : Locals) (name : Name) (parts : List Name) :
    Except AliasIssue (Context × Locals) := do
  let introduced := ctx.hideSpecial name
  let scalar (v : Local) := (introduced.qualifyLocal {v with name}, {v with name} :: withoutScalar locals name)
  match parts with
  | [source] =>
    if let some v := locals.find? (·.name == source) then return scalar v
    if let some cols := ctx.records.lookup source then
      if ctx.mutableRows.lookup source == some true || !(decide (recordShape ctx name cols)) then throw .unsupported
      let bound := match ctx.mutableRows.lookup source with
        | some _ => introduced.withMutableRow name false cols
        | none => if ctx.constantRows.contains source then introduced.withConstantRow name cols else introduced.withRecord name cols
      let bound := if ctx.triggerImages.contains source then {bound with triggerImages := name :: bound.triggerImages} else bound
      return (bound, withoutScalar locals name)
    if ctx.special source || ctx.rangeBindings.any (·.1 == source) || ctx.label == some source then throw .unsupported
    throw .missing
  | [label,source] =>
    if ctx.special label || !(ctx.label == some label || ctx.rangeBindings.any (·.1 == label)) then throw .unsupported
    let some (_,v) := (slots ctx locals).find? (fun (q,v) => q == some label && v.name == source) | throw .unsupported
    return scalar v
  | _ => throw .unsupported

inductive TypeRefError where
  | unknown | missingColumn | collation
  deriving BEq

private def columnTypeRef (catalog : Catalog) (schema : Option Name) (table col : Name) : Except TypeRefError ScalarType := do
  let [row] := catalog.filter (·.matchesReference table schema) | throw .unknown
  let some c := row.columns.find? (·.name == col) | throw .missingColumn
  let some t := concreteType c.type | throw .unknown
  if tableColumnCollation row c t != t.defaultCollation then throw .collation
  return t

/-- Unqualified lexical scalars take priority. A qualified block variable or
function input may also supply its type. A table-column reference copies
the column type and typmod; relation constraints are separate. -/
def localTypeRef (ctx : Context) (locals : Locals) : List Name → Except TypeRefError ScalarType
  | [n] =>
    if let some v := locals.find? (·.name == n) then pure v.type.base
    else if ctx.special n then throw .unknown else
      match n with
      | "int2" => pure .smallInt | "int4" => pure .int32 | "int8" => pure .int64
      | "text" => pure .text | "bool" => pure .bool | _ => throw .unknown
  | [q,n] => do
    if let some v := ctx.blockTarget? q n then return v.type.base
    if ctx.label == some q then
      if let some v := ctx.entryLocals.find? (·.name == n) then return v.type.base
    if ctx.special q || ctx.blockLabels.contains q || ctx.label == some q then throw .unknown
    columnTypeRef ctx.catalog none q n
  | [ns,r,n] => columnTypeRef ctx.catalog (some ns) r n
  | _ => throw .unknown

def typeRefDecl (name : Name) (base : ScalarType) (constant notNull : Bool) (init : Option Advanced.Expr) : PLLocalDecl :=
  ⟨name,base.dataType,constant,notNull,init⟩

def specifiedDecl (n : Name) (t : ObjectTypeName) (constant notNull : Bool) (v : Option (Advanced.Expr ⊕ Advanced.Query)) : PLLocalDecl :=
  ⟨n, t.lookupType, constant, notNull, v.map (fun | .inl e => e | .inr q => .scalarQuery q)⟩

def localCollation (profile : Profile) (type : DataType) : Option (List Name) → Except String (Option CollationEntry)
  | none => pure none
  | some names => do
    let some t := RoutineContract.routineType type | throw "plpgsql_type"
    let some entry := profile.collations.lookup names | throw "postgresql.42704"
    unless t.collatable do throw "postgresql.42804"
    return some entry

def typeRefInherited (ctx : Context) (locals : Locals) : List Name → Option CollationEntry
  | [name] => (locals.find? (·.name == name)).bind (·.collation)
  | [label,name] => ((ctx.blockTarget? label name).orElse (fun _ =>
      if ctx.label == some label then ctx.entryLocals.find? (·.name == name) else none)).bind (·.collation)
  | _ => none

def withLocalCollation (locals : Locals) (name : Name) (collation : Option CollationEntry) : Locals :=
  locals.map (fun v => if v.name == name then {v with collation} else v)

/-- Dynamic USING values are evaluated in caller scope. SPI supplies their
type OIDs and values; an unknown string or NULL receives type text. -/
inductive UsingValues (profile : Profile) (ctx : Context) (locals : Locals) :
    List Advanced.Expr → List ExactType → Prop where
  | nil : UsingValues profile ctx locals [] []
  | cons (head : ScalarValid profile ctx locals e t) (tail : UsingValues profile ctx locals es ts) :
      UsingValues profile ctx locals (e :: es) (projectedType t :: ts)

def usingParameters (types : List ExactType) : SelectContract.ParameterEnv :=
  types.zipIdx.map fun (t,i) => ⟨i+1,t.base.unmodified.dataType,t.nullable⟩

/-- A positive derivation is indexed by the parsed statement itself.
Runtime-computed SQL has no constructor. A template receives only USING
positions, with no implicit substitution of PL names into the SQL. -/
inductive DynamicValid (profile : Profile) (ctx : Context) (locals : Locals) :
    PLCommand → List Advanced.Expr → Bool → List OutputColumn → Prop where
  | template (values : UsingValues profile ctx locals args types)
      (body : WithContract.BodyValid profile ctx.catalog (usingParameters types) [] cmd cols uses)
      (numbered : ∀ p ∈ uses, NumberedPositive p) :
      DynamicValid profile ctx locals (.template cmd) args (WithContract.readable cmd) cols

def closedWithBody (ctx : Context) (locals : Locals) (depth : Nat) : WithBody → Bool
  | .query q => closedRowQuery ctx locals depth q
  | .insert cmd =>
    cmd.onConflict.isNone && closedRowQuery ctx locals depth {body := .select {items := cmd.returning}} &&
      match cmd.source with
      | .defaultValues => true
      | .query q => closedRowQuery ctx locals depth q
      | .values rows => rows.all (·.all (closedRowExpr ctx locals))
      | .valuesWithDefaults rows => rows.all (·.all (·.all (closedRowExpr ctx locals)))
  | .update cmd =>
    cmd.assignments.all (fun a => closedRowExpr ctx locals a.value) &&
      closedRowQuery ctx locals depth {body := .select {items := cmd.returning, source := cmd.fromSource, whereClause := cmd.whereClause}}
  | .delete cmd =>
    closedRowQuery ctx locals depth {body := .select {items := cmd.returning, source := cmd.usingSource, whereClause := cmd.whereClause}}

def plShow : GucCommand → Bool
  | .show _ | .showAll | .readPath true _ => true
  | _ => false

def settingColumns (output : SessionGucContract.Output) : List OutputColumn :=
  output.columns.map fun (n,nullable) => ⟨n,⟨.text,nullable⟩,some .databaseDefault⟩

inductive IterationRows (profile : Profile) (ctx : Context) (locals : Locals) : PLRowSource → List OutputColumn → Prop where
  | cte (closed : cmd.bindings.all (fun b => closedWithBody ctx locals depth b.body) && closedWithBody ctx locals depth cmd.body)
      (cert : WithContract.Certificate profile ctx.readCatalog [] cmd) (rows : WithContract.readable cmd.body) :
      IterationRows profile ctx locals (.withCommand cmd) cert.output
  | setting (showCmd : plShow cmd) (input : ctx.settings = some state) (cert : SessionGucContract.Certificate state cmd) :
      IterationRows profile ctx locals (.setting cmd) (settingColumns cert.output)
  | query (typed : RowsValid profile ctx locals q cols) : IterationRows profile ctx locals (.statement (.query q)) cols
  | write (typed : MutationValid profile ctx locals cmd cols) (returning : cols ≠ []) :
      IterationRows profile ctx locals (.statement cmd) cols
  | dynamic (typed : DynamicValid profile ctx locals cmd args true cols) : IterationRows profile ctx locals (.dynamic cmd args) cols
  | plan (closed : closedRowQuery ctx locals depth q) (options : ExplainContract.OptionsValid opts)
      (query : ExplainContract.Certificate profile ctx.readCatalog [] (.explain opts q)) :
      IterationRows profile ctx locals (.plan opts q) [planColumn opts]

def staticCursorSource : PLRowSource → Bool
  | .dynamic .. => false
  | _ => true

inductive DeclaredCursorSource (profile : Profile) (ctx : Context) (locals : Locals) :
    PLRowSource → Bool → List OutputColumn → Prop where
  | row (static : staticCursorSource source) (typed : IterationRows profile ctx locals source cols) : DeclaredCursorSource profile ctx locals source true cols
  | command (typed : MutationValid profile ctx locals cmd []) (unreadable : WithContract.readable cmd = false) :
      DeclaredCursorSource profile ctx locals (.statement cmd) false []

inductive BlockDeclarations (profile : Profile) : Context → Locals → List Name → List PLDeclaration → Context → Locals → Prop where
  | nil : BlockDeclarations profile ctx locals seen [] ctx locals
  | specified (ordinary : t.setOf = false) (resolved : localCollation profile t.lookupType coll = .ok entry) (head : Declarations profile ctx locals seen [specifiedDecl n t c nn v] inner)
      (tail : BlockDeclarations profile (ctx.afterScalar (specifiedDecl n t c nn v) entry) (withLocalCollation inner n entry) (n :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen (.specified n t coll c nn v :: ds) final remaining
  | aliasVar (fresh : name ∉ seen) (legal : localNameValid name = true)
      (bound : aliasBinding ctx locals name parts = .ok (nextCtx,nextLocals))
      (tail : BlockDeclarations profile nextCtx nextLocals (name :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen (.aliasVar name parts :: ds) final remaining
  | rowType (fresh : n ∉ seen) (source : ctx.compositeRow? schema table = some cols)
      (shape : recordShape ctx n cols)
      (tail : BlockDeclarations profile (ctx.withMutableRow n false cols) (withoutScalar locals n) (n :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen (.rowType n schema table :: ds) final remaining
  | constantRecord (decl : d.type.name = .named none "record" ∧ d.type.modifiers = [] ∧ d.constant = true ∧ d.notNull = false ∧ d.initializer = none)
      (fresh : d.name ∉ seen) (shape : recordShape ctx d.name [])
      (tail : BlockDeclarations profile (ctx.withConstantRow d.name []) (withoutScalar locals d.name) (d.name :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen (.scalar d :: ds) final remaining
  | recordVar (fresh : n ∉ seen) (shape : recordShape ctx n [])
      (tail : BlockDeclarations profile (ctx.withMutableRow n true []) (withoutScalar locals n) (n :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen (.recordVar n :: ds) final remaining
  | composite (type : d.type = ⟨.named schema table,[]⟩) (nominal : RoutineContract.routineType d.type = none)
      (plain : !d.constant && !d.notNull && d.initializer.isNone) (fresh : d.name ∉ seen)
      (source : ctx.compositeRow? schema table = some cols) (shape : recordShape ctx d.name cols)
      (tail : BlockDeclarations profile (ctx.withMutableRow d.name false cols) (withoutScalar locals d.name) (d.name :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen (.scalar d :: ds) final remaining
  | typeRef (binding : localTypeRef ctx locals parts = .ok base)
      (resolution : localCollation profile base.dataType override = .ok explicit)
      (effective : entry = explicit.orElse (fun _ => typeRefInherited ctx locals parts))
      (decl : Declarations profile ctx locals seen [typeRefDecl n base constant notNull init] inner)
      (tail : BlockDeclarations profile (ctx.afterScalar (typeRefDecl n base constant notNull init) entry) (withLocalCollation inner n entry) (n :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen (.typeRef n parts constant notNull init override :: ds) final remaining
  | scalar (head : Declarations profile ctx locals seen [d] inner)
      (tail : BlockDeclarations profile (ctx.afterScalar d) inner (d.name :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen (.scalar d :: ds) final remaining
  | cursorStatement (nameValid : localNameValid n = true) (fresh : n ∉ seen)
      (formalTypes : cursorFormals? formals = some args) (qualifier : args.isEmpty || !ctx.special n)
      (descriptor : DeclaredCursorSource profile (ctx.forCursorQuery n args) (cursorQueryLocals locals args) source ready cols)
      (tail : BlockDeclarations profile (ctx.withCursor n scroll cols args none ready) (withoutScalar locals n) (n :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen (.cursorStatement n scroll source formals :: ds) final remaining
  | cursor (nameValid : localNameValid n = true) (fresh : n ∉ seen)
      (formalTypes : cursorFormals? formals = some args) (qualifier : args.isEmpty || !ctx.special n)
      (descriptor : RowsValid profile (ctx.forCursorQuery n args) (cursorQueryLocals locals args) q cols)
      (tail : BlockDeclarations profile (ctx.withCursor n scroll cols args (cursorOrigin? ctx q)) (withoutScalar locals n) (n :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen (.cursor n scroll q formals :: ds) final remaining

inductive MotionValid (profile : Profile) (ctx : Context) (locals : Locals) : PLCursorMotion → Prop where
  | next : MotionValid profile ctx locals .next
  | prior : MotionValid profile ctx locals .prior
  | first : MotionValid profile ctx locals .first
  | last : MotionValid profile ctx locals .last
  | absolute (n : ValueFits profile ctx locals ⟨.int32,true⟩ e) : MotionValid profile ctx locals (.absolute e)
  | relative (n : ValueFits profile ctx locals ⟨.int32,true⟩ e) : MotionValid profile ctx locals (.relative e)
  | all : MotionValid profile ctx locals (.many dir none)
  | many (n : ValueFits profile ctx locals ⟨.int32,true⟩ e) : MotionValid profile ctx locals (.many dir (some e))

def PLCursorMotion.single : PLCursorMotion → Bool
  | .many .. => false | _ => true

inductive CursorActionValid (profile : Profile) (ctx : Context) (locals : Locals) (cols : List OutputColumn) (formals : Locals := []) : PLCursorAction → Prop where
  | openCursor (empty : formals = []) : CursorActionValid profile ctx locals cols formals .openCursor
  | openWith (binding : CursorArguments profile ctx locals formals actuals) (present : actuals ≠ []) :
      CursorActionValid profile ctx locals cols formals (.openWith actuals)
  | closeCursor : CursorActionValid profile ctx locals cols formals .closeCursor
  | move (motion : MotionValid profile ctx locals m) : CursorActionValid profile ctx locals cols formals (.move m)
  | fetchFields (single : PLCursorMotion.single m = true) (motion : MotionValid profile ctx locals m)
      (writes : FieldDestinations ctx locals false targets cols) : CursorActionValid profile ctx locals cols formals (.fetchFields m targets)
  | fetch (single : PLCursorMotion.single m = true) (motion : MotionValid profile ctx locals m)
      (writes : RowTargets locals true cols targets) : CursorActionValid profile ctx locals cols formals (.fetch m targets)

inductive GuardValid (profile : Profile) (ctx : Context) (locals : Locals) : Option Advanced.Expr → Prop where
  | none : GuardValid profile ctx locals none
  | some (typed : ScalarValid profile ctx locals expr type) (boolean : acceptsBase .bool type = true) :
      GuardValid profile ctx locals (some expr)

/-- Offset zero denotes the nearest enclosing loop. -/
def loopTarget? (loops : List (Option Name)) : Option Name → Option Nat
  | none => if loops.isEmpty then none else some 0
  | some name => loops.findIdx? (· == some name)

/-- In a RAISE format string, %% emits a literal percent; every other
percent consumes exactly one argument (including a trailing percent). -/
def formatSlots : List Char → Nat
  | [] => 0
  | '%' :: '%' :: tail => formatSlots tail
  | '%' :: tail => 1 + formatSlots tail
  | _ :: tail => formatSlots tail

/-- A SQLSTATE of zero leaves PostgreSQL's ERRCODE slot available. -/
def initialCodeOptions (code : String) : List PLRaiseOption :=
  if code == "00000" then [] else [.errcode]

def optionCodeText? : Advanced.Expr → Option String
  | .literal (.text s) => some s
  | .literal (.int i) => some (toString i)
  | _ => none

def optionCode? (expr : Advanced.Expr) : Option String := do
  let s ← optionCodeText? expr
  if validState s then return s else conditionCodes.lookup s

def nextRaiseOptions (seen : List PLRaiseOption) (key : PLRaiseOption) (expr : Advanced.Expr) :=
  if key == .errcode && optionCode? expr == some "00000" then seen else key :: seen

inductive FormatArguments (profile : Profile) (ctx : Context) (locals : Locals) : List Advanced.Expr → Prop where
  | nil : FormatArguments profile ctx locals []
  | cons (head : ScalarValid profile ctx locals e t) (tail : FormatArguments profile ctx locals es) :
      FormatArguments profile ctx locals (e :: es)

/-- The header determines which diagnostic fields have already been supplied.
A PL variable that shadows a condition name is a datum token in this position. -/
inductive RaiseHeader (profile : Profile) (ctx : Context) (locals : Locals) (options : List (PLRaiseOption × Advanced.Expr)) :
    PLRaiseForm → List PLRaiseOption → Prop where
  | named (known : conditionCodes.lookup name = some code)
      (unbound : (locals.any (·.name == name) || ctx.special name) = false) :
      RaiseHeader profile ctx locals options (.named name) (initialCodeOptions code)
  | sqlstate (valid : validState code = true) :
      RaiseHeader profile ctx locals options (.sqlstate code) (initialCodeOptions code)
  | format (present : options.isEmpty = false) (arity : formatSlots message.toList = args.length)
      (values : FormatArguments profile ctx locals args) :
      RaiseHeader profile ctx locals options (.format message args) [.message]
  | optionsOnly (present : options.isEmpty = false) : RaiseHeader profile ctx locals options .optionsOnly []

/-- Every USING expression has a non-null scalar type. ERRCODE uses a
recognized condition name or five SQLSTATE characters after textual output. -/
inductive RaiseOptions (profile : Profile) (ctx : Context) (locals : Locals) :
    List PLRaiseOption → List (PLRaiseOption × Advanced.Expr) → Prop where
  | nil : RaiseOptions profile ctx locals seen []
  | cons (value : ScalarValid profile ctx locals expr type) (nonnull : ExprType.nullable type = false)
      (fresh : seen.contains key = false) (code : key = .errcode → (optionCode? expr).isSome = true)
      (rest : RaiseOptions profile ctx locals (nextRaiseOptions seen key expr) tail) :
      RaiseOptions profile ctx locals seen ((key,expr) :: tail)

/-- SELECT INTO evaluates all projections against the initial locals. When
the query returns no rows, a non-STRICT command assigns NULL to every target.
An exact-width assignment is independent of strict_multi_assignment settings. -/
inductive IntoAssignments (profile : Profile) (ctx : Context) (locals : Locals) (mayMiss : Bool) :
    List Advanced.Expr → List Name → Prop where
  | nil : IntoAssignments profile ctx locals mayMiss [] []
  | cons (dest : locals.find? (fun v => v.name == name) = some target)
      (writable : target.constant = false) (missing : mayMiss = true → target.type.nullable = true)
      (value : ValueFits profile ctx locals target.type e)
      (tail : IntoAssignments profile ctx locals mayMiss es ns) :
      IntoAssignments profile ctx locals mayMiss (e :: es) (name :: ns)

  | discard (permitted : ctx.strictMultiAssignment = false) (source : ScalarValid profile ctx locals e ty)
      (tail : IntoAssignments profile ctx locals mayMiss es []) :
      IntoAssignments profile ctx locals mayMiss (e :: es) []
  | padNull (permitted : ctx.strictMultiAssignment = false) (dest : locals.find? (·.name == name) = some target)
      (writable : target.constant = false) (nullable : target.type.nullable = true)
      (tail : IntoAssignments profile ctx locals mayMiss [] ns) :
      IntoAssignments profile ctx locals mayMiss [] (name :: ns)

/-- Bounds and BY are evaluated once in the enclosing lexical scope. NULL
and a nonpositive step raise execution-time errors in PostgreSQL. -/
inductive RangeStep (profile : Profile) (ctx : Context) (locals : Locals) : Option Advanced.Expr → Prop where
  | omitted : RangeStep profile ctx locals none
  | explicit (value : ValueFits profile ctx locals ⟨.int32, true⟩ e) : RangeStep profile ctx locals (some e)

inductive DynamicTargets (ctx : Context) (locals : Locals) (emptyNull : Bool)
    (cols : List OutputColumn) (targets : List Name) : Context → Prop where
  | scalars (ordinary : targets.any ctx.special = false) (writes : RowTargets locals emptyNull cols targets) :
      DynamicTargets ctx locals emptyNull cols targets ctx
  | record (dest : ctx.rowDestination? targets = some n) (assigned : assignedRow? ctx n cols = some after) :
      DynamicTargets ctx locals emptyNull cols targets after

/-- Static SQL with RETURNING requires a destination. A non-STRICT empty
result writes NULL. PostgreSQL rejects multiple rows even without STRICT. -/
inductive MutationDestination (ctx : Context) (locals : Locals) (cols : List OutputColumn) :
    Bool → Option (Bool × List Name) → Context → Prop where
  | command : MutationDestination ctx locals cols false none ctx
  | into (writes : DynamicTargets ctx locals (!strict) cols targets after) :
      MutationDestination ctx locals cols true (some (strict,targets)) after

def Context.acceptsDynamicSet (ctx : Context) (cols : List OutputColumn) : Bool :=
  match ctx.rowResult, ctx.setElement, cols with
  | some shape, _, _ => ctx.rowSet && rowResultAccepts shape cols
  | none, some base, [col] => col.type.base.unmodified == base
  | _, _, _ => false

inductive DynamicDestination (ctx : Context) (locals : Locals) :
    PLDestination → Bool → List OutputColumn → Context → Prop where
  | discard : DynamicDestination ctx locals .discard producesRows cols ctx
  | into (writes : DynamicTargets ctx locals (!strict) cols targets after) :
      DynamicDestination ctx locals (.into strict targets) true cols after
  | intoFields (writes : FieldDestinations ctx locals strict targets cols) :
      DynamicDestination ctx locals (.intoFields strict targets) true cols ctx
  | returnRows (compatible : ctx.acceptsDynamicSet cols = true) :
      DynamicDestination ctx locals .returnRows true cols ctx


abbrev callTarget? := rowVariable?

def callWrites (locals : Locals) (args : List RoutineArgument) (actuals : List Advanced.Expr) : Bool :=
  (args.any (·.mode == .variadic) && args.all RoutineContract.inputOnly) || (actuals.length ≤ args.length && (args.drop actuals.length).all RoutineContract.inputOnly && (args.zip actuals).all fun (a,e) =>
    RoutineContract.inputOnly a || ((rowVariable? e).bind (fun n => locals.find? (·.name == n))).any fun v =>
      !v.constant && v.type.nullable && (RoutineContract.routineType a.type).any (fun t => implicitCast t.unmodified v.type.base))

/-- PL/pgSQL writes OUT values through the actual argument matched to each
formal. Named notation may permute or skip positions that have defaults. -/
def procedureWrites (locals : Locals) (r : Routine) (cmd : ProcedureCall) : Bool :=
  if cmd.namedArguments.isEmpty then callWrites locals (RoutineContract.allArgs r) cmd.arguments else
    (CallContract.namedPositions? r cmd).any fun ps =>
      let formals := RoutineContract.allArgs r
      let supplied := ps.filterMap (fun i => formals[i]?)
      supplied.length == cmd.arguments.length && callWrites locals supplied cmd.arguments

def requiresBoundOpen : PLCursorAction → Bool
  | .openCursor | .openWith _ => true
  | _ => false

inductive OpenTarget (ctx : Context) (locals : Locals) (n : Name) : Prop where
  | variable (binding : locals.find? (·.name == n) = some v) (type : v.type.base = .catalogAtom .refcursor)
      (notBound : ctx.cursors.lookup n = none) (writable : v.constant = false ∨ ctx.constantPortals.lookup n = some true) :
      OpenTarget ctx locals n

/-- Restrict descriptor propagation to a suffix that cannot retarget a cursor
through a scalar alias, an OUT argument or a different OPEN. The dynamic name
and existence of the actual portal are independent execution conditions. -/
def stablePortalSuffix (locals : Locals) : PLProgram → Bool
  | .done => true
  | .qualifiedCursor _ _ (.action (.fetchFields _ dest)) next | .cursorAction _ (.fetchFields _ dest) next => dest.all (fun (n,field) =>
      (locals.find? (·.name == field.getD n)).all (fun v => v.type.base != .catalogAtom .refcursor)) && stablePortalSuffix locals next
  | .qualifiedCursor _ _ (.action (.fetch _ dest)) next | .cursorAction _ (.fetch _ dest) next => dest.all (fun n =>
      (locals.find? (·.name == n)).all (fun v => v.type.base != .catalogAtom .refcursor)) && stablePortalSuffix locals next
  | .qualifiedCursor _ _ (.action .closeCursor) next | .qualifiedCursor _ _ (.action (.move _)) next
  | .positioned _ _ next | .cursorAction _ .closeCursor next | .cursorAction _ (.move _) next | .skip next
  | .returnValue _ next | .returnVoid next | .returnNext _ next | .returnNextOutputs next
  | .raiseMessage _ _ _ next | .raiseStructured _ _ _ next | .assertion _ _ next | .perform _ next
  | .transfer _ _ _ next => stablePortalSuffix locals next
  | .assign n _ next => (locals.find? (·.name == n)).any (fun v => v.type.base != .catalogAtom .refcursor) && stablePortalSuffix locals next
  | .loopStmt _ _ body next | .block body next => stablePortalSuffix locals body && stablePortalSuffix locals next
  | .branch _ yes no next => stablePortalSuffix locals yes && stablePortalSuffix locals no && stablePortalSuffix locals next
  | _ => false

/-- PostgreSQL evaluates the simple CASE subject once into a variable of its
actual result type. The cast retains this type during IN-list resolution. -/
inductive CaseSubject (p : Profile) (ctx : Context) (locals : Locals) : Option Advanced.Expr → Option Advanced.Expr → Prop where
  | searched : CaseSubject p ctx locals none none
  | simple (known : ScalarValid p ctx locals e (some type)) :
      CaseSubject p ctx locals (some e) (some (.cast e type.base.dataType))

def caseWhen? (subject : Option Advanced.Expr) (terms : List Advanced.Expr) : Option Advanced.Expr :=
  match subject, terms with
  | _, [] => none
  | none, [e] => some e
  | none, _ => none
  | some e, xs => some (.inList e xs)

inductive CaseConditions (p : Profile) (ctx : Context) (locals : Locals) (subject : Option Advanced.Expr) :
    PLCaseArms → Prop where
  | missing : CaseConditions p ctx locals subject .missing
  | otherwise : CaseConditions p ctx locals subject (.elseArm b)
  | arm (comparison : caseWhen? subject terms = some test) (typed : ScalarValid p ctx locals test type)
      (boolean : acceptsBase .bool type = true) (tail : CaseConditions p ctx locals subject rest) :
      CaseConditions p ctx locals subject (.whenArm terms b rest)

set_option inductive.autoPromoteIndices false in
inductive ValidProgram (profile : Profile) : Context → List (Option Name) → Locals → PLProgram → Prop where
  | done : ValidProgram profile ctx loops locals .done
  | merge (closed : closedMerge ctx locals depth m = true)
      (analysis : MutationContract.BodyValidIn profile ctx.catalog [] [] (.merge m) [] uses)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.sqlStatement (.merge m) next)
  | setting (bound : ctx.settings = some state) (known : ioSetting cmd = true)
      (operation : SessionGucContract.Certificate state cmd)
      (rest : ValidProgram profile {ctx with settings := some operation.output.state} loops locals next) :
      ValidProgram profile ctx loops locals (.sqlStatement (.setting cmd) next)
  | materialization (linear : ctx.linearSchema = true) (bound : materializationClosed ctx locals depth cmd = true)
      (operation : MaterializationContract.Certificate profile ctx.materialization cmd)
      (coherent : (ctx.catalog == MaterializationContract.catalog operation.before) = true)
      (rest : ValidProgram profile {ctx.afterPhysical (MaterializationContract.catalog operation.after) with materialization := some operation.after} loops locals next) :
      ValidProgram profile ctx loops locals (.sqlStatement (.materialization cmd) next)
  | queryInto (linear : ctx.linearSchema = true) (bound : closedRowQuery ctx locals depth cmd.query)
      (operation : QueryMaterialization.Certificate profile ctx.materialization ctx.placement cmd .create)
      (coherent : (ctx.catalog == MaterializationContract.catalog operation.before) = true)
      (rest : ValidProgram profile {ctx.afterPhysical ((operation.after.map MaterializationContract.catalog).getD ctx.catalog) with materialization := operation.after} loops locals next) :
      ValidProgram profile ctx loops locals (.sqlStatement (.queryInto cmd) next)
  | installRoutine (linear : ctx.linearSchema = true) (step : installNested ctx h b = .ok (reg,inner))
      (compiled : ValidProgram profile (inner.forBody b) [] inner.entryLocals b.core)
      (returns : !inner.needsReturn || alwaysReturns b.core) (rest : ValidProgram profile
        {ctx with registry := some reg, callables := none, catalogObjects := none, extensions := none} loops locals next) :
      ValidProgram profile ctx loops locals (.installRoutine h b next)
  | foreignTable (operation : ForeignTableContract.Certificate ctx.foreign ctx.foreignTables cmd) :
      ValidProgram profile ctx loops locals (.sqlStatement (.foreignTable cmd) .done)
  | extension (linear : ctx.linearSchema = true) (suffix : localSchemaTail next = true)
      (supplied : ctx.extensions = some before) (operation : ExtensionContract.Certificate before cmd)
      (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.sqlStatement (.extension cmd) next)
  | callable (linear : ctx.linearSchema = true) (suffix : localSchemaTail next = true)
      (operation : CallableDefinitionContract.Certificate ctx.callables cmd) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.sqlStatement (.callable cmd) next)
  | catalog (linear : ctx.linearSchema = true) (suffix : localSchemaTail next = true)
      (operation : CatalogObjectContract.Certificate ctx.catalogObjects cmd) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.sqlStatement (.catalog cmd) next)
  | index (linear : ctx.linearSchema = true) (callSite : ctx.triggerImages.isEmpty || ctx.activeTable.isSome)
      (active : activeTarget ctx cmd.schema cmd.table = false) (blocking : cmd.concurrently = false)
      (operation : IndexContract.Certificate profile ctx.catalog ctx.indexes cmd)
      (rest : ValidProgram profile {ctx.afterPhysical operation.afterTables with indexes := some operation.after} loops locals next) :
      ValidProgram profile ctx loops locals (.sqlStatement (.index cmd) next)
  | key (linear : ctx.linearSchema = true) (callSite : ctx.triggerImages.isEmpty || ctx.activeTable.isSome)
      (active : activeTarget ctx c.table.schema c.table.name = false) (written : constraintIndex? ctx c = some cmd)
      (primary : (indexTarget ctx c.table.schema c.table.name).all fun t =>
        !primaryKey c || (t.primaryKey.isEmpty && !t.columns.any (·.primaryKey)))
      (distinct : (keyColumns c).Nodup) (operation : IndexContract.Certificate profile ctx.catalog ctx.indexes cmd)
      (inventory : IndexContract.inventory profile (afterConstraint ctx c operation.requested.name).catalog operation.before = true)
      (rest : ValidProgram profile (afterConstraint ctx c operation.requested.name) loops locals next) :
      ValidProgram profile ctx loops locals (.sqlStatement (.key c) next)
  | view (linear : ctx.linearSchema = true) (current : ctx.viewsCurrent = true)
      (bound : closedRowQuery ctx locals depth d.query)
      (distinct : !(ctx.catalog.any (·.name == d.name)) &&
        (ctx.views.getD {}).views.all (fun v => !ctx.catalog.any (·.name == v.name)))
      (operation : ViewDefinitionContract.Certificate profile ctx.catalog ctx.viewNamespace (ctx.views.getD {}) d)
      (rest : ValidProgram profile (afterView profile ctx d operation) loops locals next) :
      ValidProgram profile ctx loops locals (.sqlStatement (.view d) next)
  | tableCommand (linear : ctx.linearSchema = true) (unshadowed : ctx.readViews.isEmpty = true) (operation : DDLContract.Certificate profile ctx.catalog [] (embeddedTableStatement cmd))
      (rest : ValidProgram profile (ctx.afterPhysical operation.outputCatalog) loops locals next) :
      ValidProgram profile ctx loops locals (.sqlStatement (.table cmd) next)
  | truncate (operation : TruncateContract.Certificate profile ctx.catalog [] cmd)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.sqlStatement (.truncate cmd) next)
  | analyze (analyze : cmd.vacuum = false) (opts : MaintenanceContract.interpret cmd = .ok settings)
      (bound : ∀ t ∈ cmd.targets, (ctx.catalog.filter (·.matchesReference t.relation.name t.relation.schema)).any
        (fun table => t.relation.database.isNone && t.columns.Nodup && t.columns.all (fun n => table.columns.any (·.name == n))))
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.sqlStatement (.maintenance cmd) next)
  | alterTable {n : Name} {actions : List AlterAction} (isolated : ctx.isolatedAlter = true)
      (operation : DDLContract.Certificate profile ctx.catalog [] (.alterTable n actions)) :
      ValidProgram profile ctx loops locals (.sqlStatement (.alterTable n actions) .done)
  | routineComment (operation : CatalogObjectContract.Certificate ctx.catalogObjects c.command)
      (rest : ValidProgram profile {ctx with catalogObjects := some {operation.before with
        descriptions := operation.after.descriptions, membership := operation.after.membership}} loops locals next) :
      ValidProgram profile ctx loops locals (.routineComment c next)
  | forExplain (closed : closedRowQuery ctx locals depth q) (options : ExplainContract.OptionsValid opts)
      (query : ExplainContract.Certificate profile ctx.readCatalog [] (.explain opts q))
      (targets : RowTargets locals true [planColumn opts] names)
      (bodyValid : ValidProgram profile ctx (label :: loops) locals body) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.forExplain label names opts q body next)
  | selectFields (typed : RowsValid profile ctx locals q cols)
      (assign : FieldDestinations ctx locals strict targets cols)
      (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.fieldInto (.query q) strict targets next)
  | mutationFields (typed : MutationValid profile ctx locals cmd cols) (returning : cols ≠ [])
      (assign : FieldDestinations ctx locals strict targets cols)
      (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.fieldInto cmd strict targets next)
  | positioned (cursor : positionedOrigin? ctx n = some origin) (target : writeOrigin? ctx write = some origin)
      (command : MutationValid profile ctx locals write.command []) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.positioned write n next)
  | mutation (command : MutationValid profile ctx locals cmd cols)
      (dest : MutationDestination ctx locals cols (WithContract.readable cmd) into after)
      (rest : ValidProgram profile after loops locals next) : ValidProgram profile ctx loops locals (.mutation cmd into next)
  | executeSQL (command : DynamicValid profile ctx locals cmd args tuples cols)
      (dest : DynamicDestination ctx locals mode tuples cols after)
      (rest : ValidProgram profile after loops locals next) : ValidProgram profile ctx loops locals (.executeSQL cmd args mode next)
  | forExecute (command : DynamicValid profile ctx locals cmd args true cols)
      (dest : DynamicTargets ctx locals true cols targets after)
      (inside : ValidProgram profile after (label :: loops) locals body)
      (rest : ValidProgram profile after loops locals next) :
      ValidProgram profile ctx loops locals (.forExecute label targets cmd args body next)
  | rethrow (active : ctx.inHandler = true) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.rethrow next)
  | handled (declared : BlockDeclarations profile ctx locals [] ds innerCtx innerLocals)
      (inside : ValidProgram profile {innerCtx with nonAtomic := false} loops innerLocals body)
      (conditions : knownHandlers handlers = true)
      (arms : ∀ a ∈ actions handlers, ValidProgram profile innerCtx.forHandler loops (handlerLocals innerLocals) a)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.handled ds body handlers next)
  | skip (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.skip next)
  | rowConstructor (fixed : ctx.mutableRows.lookup n = some false) (known : ctx.records.lookup n = some fields)
      (values : FieldValues profile ctx locals fields es) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.assign n (.row es) next)
  | assignUnknownConstructor (fields : ConstructorFields profile ctx locals es types)
      (descriptor : assignUnknownFields? ctx n types = some after) (rest : ValidProgram profile after loops locals next) :
      ValidProgram profile ctx loops locals (.assign n (.row es) next)
  | assignConstructor (dynamic : ctx.mutableRows.lookup n = some true)
      (source : constructorQuery? es = some q) (fields : RowsValid profile ctx locals q cols)
      (descriptor : assignedRow? ctx n cols = some after) (rest : ValidProgram profile after loops locals next) :
      ValidProgram profile ctx loops locals (.assign n (.row es) next)
  | assignRowCast (dynamic : ctx.mutableRows.lookup n = some true)
      (source : ctx.compositeRow? schema table = some cols) (values : FieldValues profile ctx locals cols es)
      (descriptor : assignedRow? ctx n cols = some after) (rest : ValidProgram profile after loops locals next) :
      ValidProgram profile ctx loops locals (.assign n (.cast (.row es) ⟨.named schema table,[]⟩) next)
  | clearRow (fixed : ctx.mutableRows.lookup n = some false) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.assign n .null next)
  | assignBoundName (visible : ctx.exposeBoundNames = true) (bound : ctx.cursors.lookup n = some decl)
      (value : ValueFits profile ctx locals ⟨.catalogAtom .refcursor,true⟩ e)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.assign n e next)
  | subscriptAssignment (target : arrayTarget ctx locals name field = .ok array)
      (dimensions : indices.length > 0 ∧ indices.length ≤ 6)
      (indicesTyped : ArrayBounds profile ctx locals (boundExpressions indices))
      (value : ValueFits profile ctx locals (storeTargetType array indices) e)
      (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.assignSubscript name field indices e next)
  | blockAssignment (dest : ctx.blockTarget? n f = some v) (writable : v.constant = false)
      (fits : ValueFits profile ctx locals v.type e) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.assignField n f e next)
  | field (mutableField : (ctx.mutableRows.lookup n).isSome = true) (known : ctx.records.lookup n = some fields)
      (field : fields.find? (·.name == f) = some col) (value : ValueFits profile ctx locals col.type e)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.assignField n f e next)
  | selectRecord (query : RowsValid profile ctx locals (localSelect values pred) cols)
      (dest : ctx.rowDestination? targets = some n) (assigned : assignedRow? ctx n cols = some after)
      (rest : ValidProgram profile after loops locals next) : ValidProgram profile ctx loops locals (.selectInto values strict targets pred next)
  | intoRecord (query : RowsValid profile ctx locals q cols)
      (dest : ctx.rowDestination? targets = some n) (assigned : assignedRow? ctx n cols = some after)
      (rest : ValidProgram profile after loops locals next) : ValidProgram profile ctx loops locals (.intoRows q strict targets next)
  | forRows (source : IterationRows profile ctx locals cmd cols) (writes : FieldDestinations ctx locals true targets cols)
      (inside : ValidProgram profile ctx (label :: loops) locals body) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.forRows label targets cmd body next)
  | forRowRecord (source : IterationRows profile ctx locals cmd cols)
      (dest : ctx.rowDestination? [name] = some n) (assigned : assignedRow? ctx n cols = some after)
      (inside : ValidProgram profile after (label :: loops) locals body) (rest : ValidProgram profile after loops locals next) :
      ValidProgram profile ctx loops locals (.forRows label [(name,none)] cmd body next)
  | forRecord (query : RowsValid profile ctx locals q cols) (dest : ctx.rowDestination? targets = some n)
      (assigned : assignedRow? ctx n cols = some after) (inside : ValidProgram profile after (label :: loops) locals body)
      (rest : ValidProgram profile after loops locals next) : ValidProgram profile ctx loops locals (.forQuery label targets q body next)
  | fetchRecord (cursor : ctx.portal? n = some decl) (single : PLCursorMotion.single m = true)
      (motion : MotionValid profile ctx locals m) (dest : ctx.rowDestination? targets = some r)
      (assigned : assignedRow? ctx r decl.columns = some after) (rest : ValidProgram profile after loops locals next) :
      ValidProgram profile ctx loops locals (.cursorAction n (.fetch m targets) next)
  | returnRecord (expected : ctx.rowResult = some shape) (single : ctx.rowSet = false)
      (value : CompositeValue profile ctx locals shape e)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.returnValue e next)
  | nextRecord (ordinary : ctx.outputVariables = false) (expected : ctx.rowResult = some shape) (set : ctx.rowSet = true)
      (value : CompositeValue profile ctx locals shape e)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.returnNext e next)
  | recordQuery (expected : ctx.rowResult = some shape) (set : ctx.rowSet = true)
      (query : RowsValid profile ctx locals q cols) (fits : rowResultAccepts shape cols = true)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.returnRows q next)
  | recordPlainQuery (expected : ctx.rowResult = some shape) (set : ctx.rowSet = true)
      (query : RowsValid profile ctx locals (localSelect [e] pred) cols) (fits : rowResultAccepts shape cols = true)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.returnQuery e pred next)
  | nextOutputs (outputs : ctx.outputVariables = true) (set : ctx.rowSet = true) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.returnNextOutputs next)
  | returnNext (ordinary : ctx.outputVariables = false) (element : ctx.setElement = some base) (value : ValueFits profile ctx locals ⟨base, true⟩ expr)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.returnNext expr next)
  | returnRows (element : ctx.setElement = some base) (query : RowsValid profile ctx locals q [column])
      (matchesType : column.type.base.unmodified = base) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.returnRows q next)
  | intoRows (query : RowsValid profile ctx locals q cols) (writes : RowTargets locals (!strict) cols targets)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.intoRows q strict targets next)
  | openQuery (target : OpenTarget ctx locals n) (descriptor : RowsValid profile ctx locals q cols)
      (stable : stablePortalSuffix locals next = true) (rest : ValidProgram profile (ctx.withRefPortal n scroll cols (cursorOrigin? ctx q)) loops locals next) :
      ValidProgram profile ctx loops locals (.openQuery n scroll q next)
  | qualifiedOpen (binding : ctx.blockTarget? l n = some v) (type : v.type.base = .catalogAtom .refcursor) (writable : v.constant = false)
      (source : IterationRows profile ctx locals cmd cols) (stable : stablePortalSuffix locals next)
      (rest : ValidProgram profile (ctx.withQualifiedRef l n scroll cols) loops locals next) :
      ValidProgram profile ctx loops locals (.qualifiedCursor l n (.openFor scroll cmd) next)
  | qualifiedAction (binding : ctx.qualifiedPortal? l n = some decl)
      (opened : requiresBoundOpen a = true → (ctx.qualifiedBound.lookup (l,n)).isSome = true ∧ decl.cursorable = true)
      (action : CursorActionValid profile ctx locals decl.columns decl.formals a) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.qualifiedCursor l n (.action a) next)
  | openRows (target : OpenTarget ctx locals n) (source : IterationRows profile ctx locals cmd cols)
      (stable : stablePortalSuffix locals next = true) (rest : ValidProgram profile (ctx.withRefPortal n scroll cols) loops locals next) :
      ValidProgram profile ctx loops locals (.openRows n scroll cmd next)
  | openExecute (target : OpenTarget ctx locals n) (query : DynamicValid profile ctx locals cmd args true cols)
      (stable : stablePortalSuffix locals next = true) (rest : ValidProgram profile (ctx.withRefPortal n scroll cols) loops locals next) :
      ValidProgram profile ctx loops locals (.openExecute n scroll cmd args next)
  | closeRef (binding : locals.find? (·.name == n) = some v) (type : v.type.base = .catalogAtom .refcursor)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.cursorAction n .closeCursor next)
  | moveRef (binding : locals.find? (·.name == n) = some v) (type : v.type.base = .catalogAtom .refcursor)
      (motion : MotionValid profile ctx locals m) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.cursorAction n (.move m) next)
  | cursorAction (cursor : ctx.portal? n = some decl) (ready : requiresBoundOpen a = true → decl.cursorable = true) (boundOpen : requiresBoundOpen a = true → (ctx.cursors.lookup n).isSome = true) (action : CursorActionValid profile ctx locals decl.columns decl.formals a)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.cursorAction n a next)
  | forCursor (cursor : ctx.cursors.lookup n = some decl) (ready : decl.cursorable = true) (binding : CursorArguments profile ctx locals decl.formals actuals) (descriptor : recordShape ctx r decl.columns)
      (inside : ValidProgram profile ({ctx with loopPortals := n :: ctx.loopPortals}.withRecord r decl.columns) (label :: loops) (withoutScalar locals r) body)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.forCursor label r n body next actuals)
  | forQuery (query : RowsValid profile ctx locals q cols) (writes : RowTargets locals true cols targets)
      (bodyValid : ValidProgram profile ctx (label :: loops) locals body) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.forQuery label targets q body next)
  | returnQuery (element : ctx.setElement = some base) (value : ScalarValid profile ctx locals expr t)
      (matchesType : (projectedType t).base.unmodified = base)
      (guard : GuardValid profile ctx locals condition)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.returnQuery expr condition next)
  | returnVoid (void : ctx.needsReturn = false) (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.returnVoid next)
  | returnSource (result : ctx.result = some base) (value : QueryValue profile ctx locals q t)
      (coerce : implicitCast t.base base = true) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.returnSource q next)
  | returnValue (result : ctx.result = some base) (value : ValueFits profile ctx locals ⟨base, true⟩ expr)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.returnValue expr next)
  | selectInto (nonempty : values ≠ []) (guard : GuardValid profile ctx locals predicate)
      (assignments : IntoAssignments profile ctx locals (predicate.isSome && !strict) values targets)
      (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.selectInto values strict targets predicate next)
  | performRows (rows : RowsValid profile ctx locals q output)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.performRows q next)
  | performVoid (supplied : ctx.registry = some reg) (arguments : CallInputs profile ctx locals args inputs)
      (binding : CallContract.FunctionBinding reg name args inputs r) (result : r.result = .voidFunction)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.perform (.call name args) next)
  | perform (expression : ScalarValid profile ctx locals expr type) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.perform expr next)
  | raiseStructured (header : RaiseHeader profile ctx locals options form seen)
      (values : RaiseOptions profile ctx locals seen options) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.raiseStructured level form options next)
  | raiseMessage (arity : formatSlots message.toList = args.length) (values : FormatArguments profile ctx locals args)
      (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.raiseMessage level message args next)
  | assertion (expression : ScalarValid profile ctx locals expr type) (boolean : acceptsBase .bool type = true)
      (message : MessageValid profile ctx locals detail) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.assertion expr detail next)
  | procedureCall (supplied : ctx.registry = some reg) (concrete : reg.concrete = true) (arity : cmd.arguments.length ≤ 100)
      (arguments : CallInputs profile ctx locals cmd.arguments inputs) (resolved : CallContract.Resolved reg cmd inputs r)
      (procedure : r.result = .procedure) (outputs : procedureWrites locals r cmd = true)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.procedureCall cmd next)
  | anonymous (stable : containsTableEffect body.core = false) (nested : ValidProgram profile (ctx.forAnonymous.forBody body) [] initialLocals body.core)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.anonymous body next)
  | caseStmt (nonempty : (arms matches .whenArm ..) = true) (test : CaseSubject profile ctx locals subject operand)
      (conditions : CaseConditions profile ctx locals operand arms)
      (actions : ∀ a ∈ caseActions arms, ValidProgram profile ctx loops locals a)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.caseStmt subject arms next)
  | transaction (allowed : ctx.nonAtomic = true) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.transaction commit chain next)
  | assignQuery (binding : writableTarget ctx locals n f = .ok target)
      (value : QueryValue profile ctx locals q type) (cast : implicitCast type.base target.base = true)
      (nulls : (target.nullable || !type.nullable) = true) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.assignQuery n f q next)
  | branchQuery (value : QueryValue profile ctx locals q type) (condition : type.base = .bool)
      (yesArm : ValidProgram profile ctx loops locals yes) (noArm : ValidProgram profile ctx loops locals no)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.branchQuery q yes no next)
  | branch (expression : ScalarValid profile ctx locals expr type) (boolean : acceptsBase .bool type = true)
      (onTrue : ValidProgram profile ctx loops locals yes) (onFalse : ValidProgram profile ctx loops locals no) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.branch expr yes no next)
  | block (inner : ValidProgram profile ctx loops locals body) (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.block body next)

  | assign (dest : locals.find? (fun v => v.name == name) = some targetVar)
      (writable : targetVar.constant = false) (value : ValueFits profile ctx locals targetVar.type expr)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.assign name expr next)
  | declared (declarations : BlockDeclarations profile ctx locals [] ds innerCtx innerLocals)
      (inner : ValidProgram profile innerCtx loops innerLocals body) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.declared ds body next)

  | diagnosticFields (nonempty : entries ≠ []) (active : stacked = true → ctx.inHandler = true)
      (entriesValid : entries.all (diagnosticFieldAssignment ctx locals stacked) = true)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.diagnosticFields stacked entries next)
  | forEachTarget (target : writableTarget ctx locals name field = .ok dest)
      (input : ScalarValid profile ctx locals array (some ⟨.array elem, nullable⟩))
      (assign : foreachFits slice elem ⟨name,dest,false,none⟩ = true)
      (inside : ValidProgram profile ctx (label :: loops) locals body) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.forEachTargets label [(name,field)] slice array body next)
  | forEachTargetList (descriptor : ctx.arrayElement? locals = some cols)
      (targets : FieldDestinations ctx locals true names cols)
      (inside : ValidProgram profile ctx (label :: loops) locals body) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.forEachTargets label names 0 (.parameter (.numbered 1)) body next)
  | diagnostics (nonempty : entries ≠ []) (active : stacked = true → ctx.inHandler = true)
      (entriesValid : entries.all (diagnosticAssignment locals stacked) = true)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.diagnostics stacked entries next)
  | forEach (target : locals.find? (·.name == name) = some dest)
      (input : ScalarValid profile ctx locals array (some ⟨.array element, nullable⟩))
      (assign : foreachFits slice element dest = true)
      (inside : ValidProgram profile ctx (label :: loops) locals body) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.forEach label name slice array body next)
  | forEachFields (descriptor : ctx.arrayElement? locals = some cols)
      (targets : RowTargets locals true cols (first :: second :: others))
      (inside : ValidProgram profile ctx (label :: loops) locals body) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.forEach label first 0 (.parameter (.numbered 1)) body next (second :: others))
  | forRange (name : localNameValid indexName = true)
      (firstBound : ValueFits profile ctx locals ⟨.int32, true⟩ first)
      (lastBound : ValueFits profile ctx locals ⟨.int32, true⟩ last)
      (stride : RangeStep profile ctx locals step)
      (inside : ValidProgram profile (ctx.enterRange label indexName) (label :: loops) (rangeLocals locals indexName) body)
      (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.forRange label indexName reverse first last step body next)
  | loopStmt (guard : GuardValid profile ctx locals condition)
      (inside : ValidProgram profile ctx (label :: loops) locals body) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.loopStmt label condition body next)
  | namedBlock (free : ctx.blockNameFree loops name = true)
      (decls : BlockDeclarations profile (ctx.startNamed name) locals [] ds inner vars)
      (inside : ValidProgram profile inner.endDecls loops vars body) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.namedBlock name ds body next)
  | exitBlock (existsLabel : ctx.blockLabels.contains label = true) (guard : GuardValid profile ctx locals condition)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.transfer false (some label) condition next)
  | transfer (binding : loopTarget? loops target = some depth) (guard : GuardValid profile ctx locals condition)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.transfer kind target condition next)

/-- SPI rejects table-creating SELECTs as RETURN QUERY sources because they
do not deliver tuples to the routine's result receiver. -/
theorem returnIntoRelation_has_no_derivation :
    ¬ ValidProgram profile ctx loops locals (.returnIntoRelation target q next) := by
  intro h
  cases h

theorem excludedStatement_has_no_derivation :
    ¬ ValidProgram profile ctx loops locals (.sqlStatement (.rejectedSQL source) next) := by
  intro h
  cases h

theorem excludedLoop_has_no_derivation :
    ¬ ValidProgram profile ctx loops locals (.rejectedForQuery label targets source body next) := by
  intro h
  cases h

def Context.entryContext (ctx : Context) (body : PLProgram) : Context :=
  {ctx.forBody body with isolatedAlter := body.core matches .sqlStatement (.alterTable ..) .done}

abbrev Compiled (profile : Profile) (ctx : Context) (locals : Locals) (body : PLProgram) :=
  ValidProgram profile (ctx.entryContext body) [] locals body.core

abbrev ValidIn (profile : Profile) (locals : Locals) (body : PLProgram) := ValidProgram profile {} [] locals body

abbrev Valid (profile : Profile) (body : PLProgram) := ValidIn profile initialLocals body

structure Certificate (profile : Profile) (body : PLProgram) (catalog : Catalog := []) (caller : Caller := {}) : Prop where
  environment : WellFormedEnvironment catalog []
  collations : CollationEnvironment profile catalog
  supported : SupportedEnvironment catalog []
  valid : Compiled profile (caller.anonymous catalog) initialLocals body

end SQLean.PLpgSQL
