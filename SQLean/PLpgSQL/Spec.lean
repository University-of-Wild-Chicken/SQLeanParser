import SQLean.PgCatalogContract.StockFields
import SQLean.ForeignTableContract.Spec
import SQLean.NominalContract.Spec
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
import SQLean.MutationTreeContract.Spec
import SQLean.CTERowsContract.Spec
import SQLean.AssignmentContract
import SQLean.PLpgSQL.Flow
import SQLean.CursorContract.Spec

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

/-- A cursor captures its formal row descriptors at declaration time.
At OPEN, actuals are evaluated in the caller's lexical scope. -/
inductive CursorSlot where
  | scalar (localVar : Local)
  | row (name : Name) (columns : List OutputColumn)

def CursorSlot.name : CursorSlot → Name
  | .scalar v => v.name
  | .row n _ => n

/-- The bound projection descriptor is captured in declaration scope. -/
structure BoundCursor where
  scroll : Option Bool
  columns : List OutputColumn
  formals : List CursorSlot := []
  origin : Option RelationIdentity := none
  cursorable : Bool := true
  rowLocked : Option Bool := some false

/-- PostgreSQL checks SCROLL against the row marks when a portal opens.
An unused declaration still captures its descriptor and can remain in scope. -/
def scrollAllowed (scroll : Option Bool) (locked : Option Bool) : Bool :=
  scroll != some true || locked == some false

def BoundCursor.canOpen (decl : BoundCursor) : Bool :=
  decl.cursorable && scrollAllowed decl.scroll decl.rowLocked

def commandRowLocks : WithBody → Option Bool
  | .query q => CursorContract.topRowLock? q
  | _ => some false

def dynamicRowLocks : PLCommand → Option Bool
  | .template body => commandRowLocks body
  | .batch _ _ last => commandRowLocks last
  | .runtime _ => none

def sourceRowLocks : PLRowSource → Option Bool
  | .mutationRows _ => none
  | .statement body => commandRowLocks body
  | .withCommand stmt => commandRowLocks stmt.body
  | .dynamic cmd _ => dynamicRowLocks cmd
  | .setting _ | .plan .. => some false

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
  enumInvocation : Option (NominalContract.Snapshot × Advanced.DataType) := none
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
  /-- Named and positional spellings established together by input binding.
  Drop the pair as soon as either spelling is shadowed. -/
  argumentAliases : List (Name × Name) := []
  /-- Direct scalar aliases for SQL grouping. Losing a spelling after
  shadowing is not evidence that the remaining datums are distinct. -/
  scalarAliases : List (Name × Name) := []
  scalarAliasSeen : Bool := false
  result : Option ScalarType := none
  rangeBindings : List (Name × Local) := []
  blockLabels : List Name := []
  exposeBoundNames : Bool := false
  /-- While elaborating declarations, expose each newly introduced scalar under its block label. -/
  declaringLabel : Option Name := none
  inHandler : Bool := false
  /-- A missing error slot is caught locally or lies on a dead branch.
  This permission never binds SQLSTATE or SQLERRM. -/
  guardedDiagnostics : Bool := false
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
  constantRows : List Name := []
  /-- NOT NULL applies to the composite datum, independently of field nullability. -/
  requiredRows : List Name := []
  /-- Local arrays of a named composite. The element descriptor belongs
  to an array slot, never to a directly field-selectable record variable. -/
  rowArrays : List (Name × Bool × List OutputColumn) := []
  /-- Statically known nullness of a constant refcursor name. -/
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
  /-- No join of control-flow paths can intervene between record writes and reads. -/
  linearRecords : Bool := false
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
  if ctx.rowArrays.any (·.1 == "$1") || locals.any (·.name == "$1") || ctx.cursors.any (·.1 == "$1") || ctx.records.any (·.1 == "$1") then none
  else ctx.arrayFields

def Caller.anonymous (caller : Caller) (catalog : Catalog) : Context :=
  {catalog, nonAtomic := !caller.atomic, registry := caller.registry, catalogObjects := caller.catalogObjects, settings := caller.settings, materialization := caller.materialization, placement := caller.placement, indexes := caller.indexes, foreign := caller.foreign, foreignTables := caller.foreignTables, extensions := caller.extensions, callables := caller.callables, routineCreation := caller.routineCreation, tableNamespace := caller.tableNamespace, views := caller.views, heaps := caller.heaps, strictMultiAssignment := caller.strictMultiAssignment, compositeTypes := caller.compositeTypes}

def Context.compositeRow? (ctx : Context) (schema : Option Name) (name : Name) :=
  tableRow? (ctx.catalog ++ ctx.compositeTypes) schema name

/-- Resolve a written %ROWTYPE against represented relations and
standalone composites first. A matching but unusable entry never falls
through to the stock inventory. Unqualified stock names require the
ordinary unshadowed pg_catalog search path. -/
def Context.stockFields? (ctx : Context) (schema : Option Name) (name : Name) :
    Option (List PgCatalogContract.Field) := do
  guard (schema.all (· == "pg_catalog"))
  guard (!(ctx.catalog ++ ctx.compositeTypes).any (·.matchesReference name schema))
  if let some rel := PgCatalogContract.relations.find? (·.name == name) then return rel.fields
  return (← InitialCatalog.SystemRelations.descriptors.find? (·.name == name)).fields

def Context.anchorRow? (ctx : Context) (schema : Option Name) (name : Name) :
    Option (List OutputColumn) :=
  (ctx.compositeRow? schema name).orElse fun _ =>
    (ctx.stockFields? schema name).map fun fs =>
      fs.map fun f => ⟨f.name,⟨f.base,true⟩,f.collation⟩

theorem Context.anchorRow_supplied (ctx : Context) (h : ctx.compositeRow? ns t = some cols) :
    ctx.anchorRow? ns t = some cols := by
  simp [anchorRow?, h]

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
  | .forQualifiedCursor _ _ _ _ body next _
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
  | .forQualifiedRows _ _ _ body next | .forQualifiedEach _ _ _ _ body next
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
  | .forQualifiedRows _ _ _ body next | .forQualifiedEach _ _ _ _ body next
  | .forRows _ _ _ body next | .forEachTargets _ _ _ _ body next | .forQuery _ _ _ body next => containsTableEffect body || containsTableEffect next
  | .sqlStatement (.privileges _) _ | .sqlStatement (.tablespace _) _ => true
  | .sqlStatement (.sqlRoutine ..) _ | .sqlStatement (.linkRoutine ..) _ | .sqlStatement (.conversion _) _ => true
  | .installRoutine .. | .sqlStatement (.extension _) _ | .sqlStatement (.callable _) _ | .sqlStatement (.catalog _) _ => true
  | .sqlStatement (.dropView ..) _ | .sqlStatement (.deallocate _) _ => true
  | .sqlStatement (.view _) _ | .sqlStatement (.index _) _ | .sqlStatement (.key _) _
  | .sqlStatement (.materialization _) _ | .sqlStatement (.queryInto _) _
  | .sqlStatement (.table _) _ | .sqlStatement (.alterTable ..) _ => true
  | .sqlStatement _ next | .assign _ _ next | .assignQuery _ _ _ next | .mutation _ _ next
  | .intoRows _ _ _ next | .selectInto _ _ _ _ next | .skip next | .returnValue _ next | .returnSource _ next
  | .returnVoid next => containsTableEffect next
  | _ => false

/-- Descriptor replacement is confined to a single forward path. In
particular, nested scopes cannot discard the changed descriptor, loops
cannot feed it back into earlier statements, and there is no exception
handler which could observe a partially assigned record. -/
def linearRecordFlow : PLProgram → Bool
  | .done | .returnVoid .done | .returnValue _ .done | .returnSource _ .done => true
  | .declared _ body .done | .namedBlock _ _ body .done => linearRecordFlow body
  | .skip next | .assign _ _ next | .assignField _ _ _ next | .assignQuery _ _ _ next
  | .intoRows _ _ _ next | .selectInto _ _ _ _ next | .perform _ next | .performRows _ next
  | .returnNext _ next => linearRecordFlow next
  | _ => false

def Context.forBody (ctx : Context) (body : PLProgram) : Context :=
  {ctx.configure body.options with
    exposeBoundNames := isolatedBoundNames body.core
    linearSchema := linearTableEffects body.core
    linearRecords := linearRecordFlow body.core}

def Context.boundValueLocals (ctx : Context) : Locals :=
  if ctx.exposeBoundNames then ctx.cursors.map (fun (name,_) => ⟨name, ⟨.catalogAtom .refcursor,true⟩,false,none⟩)
  else []

def Context.wholeValueUnsupported (ctx : Context) (name : Name) : Bool :=
  ctx.rowArrays.any (·.1 == name) || ctx.records.any (·.1 == name) || (!ctx.exposeBoundNames && ctx.cursors.any (·.1 == name))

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
  ctx.rowArrays.any (·.1 == name) || (name == "$1" && ctx.arrayFields.isSome) || ctx.cursors.any (·.1 == name) || ctx.records.any (·.1 == name)

def Context.hideSpecial (ctx : Context) (name : Name) : Context :=
  {ctx with
    scalarAliases := ctx.scalarAliases.filter (fun pair => pair.1 != name && pair.2 != name)
    argumentAliases := ctx.argumentAliases.filter (fun pair => pair.1 != name && pair.2 != name)
    rowArrays := ctx.rowArrays.filter (·.1 != name)
    requiredRows := ctx.requiredRows.erase name
    constantRows := ctx.constantRows.erase name, unknownFieldRows := ctx.unknownFieldRows.filter (·.1 != name), loopPortals := ctx.loopPortals.erase name, refPortals := ctx.refPortals.filter (·.1 != name), constantPortals := ctx.constantPortals.filter (·.1 != name), triggerImages := ctx.triggerImages.erase name, cursors := ctx.cursors.filter (·.1 != name), records := ctx.records.filter (·.1 != name), mutableRows := ctx.mutableRows.filter (·.1 != name)}

def Context.withRefPortal (ctx : Context) (name : Name) (scroll : Option Bool) (cols : List OutputColumn)
    (origin : Option RelationIdentity := none) : Context :=
  {ctx with refPortals := (name, {scroll,columns := cols,origin}) :: ctx.refPortals.filter (·.1 != name)}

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

/-- A local OID is the native destination of PG_ROUTINE_OID. Keep explicit
user-schema spellings and type modifiers on the nominal resolution path. -/
def localScalarType (type : DataType) : Option ScalarType :=
  match type with
  | ⟨.named none "oid", []⟩ => some (.catalogAtom .oid)
  | _ => RoutineContract.routineType type

def Context.afterScalar (ctx : Context) (d : PLLocalDecl) (collation : Option CollationEntry := none) : Context := Id.run do
  let hidden := ctx.hideSpecial d.name
  let next := match localScalarType d.type with
    | none => hidden
    | some t => hidden.qualifyLocal ⟨d.name, ⟨t,!d.notNull⟩, d.constant,collation⟩
  if d.constant && RoutineContract.routineType d.type == some (.catalogAtom .refcursor) then
    let nonnull := match d.initializer with
      | none | some .null => some false | some (.literal (.text _)) => some true | _ => none
    if let some value := nonnull then return {next with constantPortals := (d.name,value) :: next.constantPortals}
  return next

def Context.withCursorSlots (ctx : Context) (name : Name) (scroll : Option Bool) (cols : List OutputColumn) (formals : List CursorSlot)
    (origin : Option RelationIdentity := none) (cursorable : Bool := true) (rowLocked : Option Bool := some false) : Context :=
  let inner := ctx.hideSpecial name
  let cursor : BoundCursor := {scroll,columns := cols,formals,origin,cursorable,rowLocked}
  {inner with
    cursors := (name,cursor) :: inner.cursors
    qualifiedBound := (inner.declaringLabel.map fun l => ((l,name),cursor)).toList ++ inner.qualifiedBound}

def Context.withCursor (ctx : Context) (name : Name) (scroll : Option Bool) (cols : List OutputColumn) (formals : Locals := [])
    (origin : Option RelationIdentity := none) (cursorable : Bool := true) (rowLocked : Option Bool := some false) : Context :=
  ctx.withCursorSlots name scroll cols (formals.map CursorSlot.scalar) origin cursorable rowLocked

def Context.withQualifiedRef (ctx : Context) (label name : Name) (scroll : Option Bool) (cols : List OutputColumn) :=
  {ctx with qualifiedRefs := ((label,name),{scroll,columns := cols}) :: ctx.qualifiedRefs.filter (·.1 != (label,name))}

def Context.qualifiedPortal? (ctx : Context) (label name : Name) :=
  (ctx.qualifiedBound.lookup (label,name)).orElse fun _ => ctx.qualifiedRefs.lookup (label,name)

def unknownQualifier (ctx : Context) (locals : Locals) (n : Name) :=
  !ctx.special n && !ctx.blockLabels.contains n && ctx.label != some n && !locals.any (·.name == n) &&
  !ctx.arguments.any (·.name == n) && !ctx.rangeBindings.any (·.1 == n) && !(["old","new"] : List Name).contains n

private def physicalRelation? (ctx : Context) (name : Name) (schema : Option Name) : Option RelationIdentity := do
  let [tab] := ctx.catalog.filter (·.matchesReference name schema) | none
  return tab.identity

/-- A projection of base columns and stars does not introduce a grouping
or a set-returning function. Row locks are checked by the SQL derivation. -/
private def cursorColumns (s : Advanced.Select) : Bool :=
  !s.items.isEmpty && s.items.all fun
    | .all .. | .expression (.column ..) _ => true
    | _ => false

/-- A single ungrouped, unsorted scan of an ordinary relation has an identifiable
base relation. Planner/executor cursor position and child-table rows remain runtime facts. -/
def cursorOrigin? (ctx : Context) (q : Advanced.Query) : Option RelationIdentity := do
  let .select s := q.body | none
  let some (.table name _ _ schema) := s.source | none
  guard (q == {body := .select s, locking := q.locking} && cursorColumns s && s.whereClause.isNone &&
    !s.distinct && s.distinctOn.isEmpty && s.groupBy.isEmpty && s.having.isNone &&
    !ctx.transitionTables.any (·.matchesReference name schema))
  physicalRelation? ctx name schema

def writeOrigin? (ctx : Context) : PLPositionedWrite → Option RelationIdentity
  | .update schema name .. | .delete schema name _
  | .updateRows schema name .. | .deleteRows schema name .. => physicalRelation? ctx name schema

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

/-- A fresh local RECORD is distinct from a trigger image or an assigned
anonymous ROW whose unknown-typed fields are tracked separately. -/
def Context.unassignedRecord (ctx : Context) (name : Name) : Bool :=
  ctx.linearRecords && !ctx.triggerImages.contains name && (ctx.unknownFieldRows.lookup name).isNone &&
    ctx.unknownRecord name

/-- The first scalar operand is transformed before the enclosing
operator. Do not search for unassigned records in later operands. -/
def startsWithUnassigned (ctx : Context) : Advanced.Expr → Bool
  | .column (some n) _ none => ctx.unassignedRecord n
  | .unary _ e | .binary _ e _ | .isNull e _ | .concat e _ | .cast e _ => startsWithUnassigned ctx e
  | _ => false

def Context.canReadDiagnostics (ctx : Context) : Bool :=
  ctx.inHandler || ctx.guardedDiagnostics

/-- Preserve the outer handler when entering a protected subtransaction.
A handler for 0Z002 discharges the active-error precondition of its body
only. The exception arm and the suffix use their own contexts. -/
def Context.protectedBody (ctx : Context) (handlers : PLHandlers) : Context :=
  {ctx with nonAtomic := false, guardedDiagnostics :=
    ctx.guardedDiagnostics || (Initial.choose "0Z002" handlers).isSome}

/-- Both arms remain typed. Only a literal predicate can establish that an
arm never observes the lack of an active exception. NULL selects ELSE. -/
def Context.branchArm (ctx : Context) (e : Advanced.Expr) (yes : Bool) : Context :=
  let dead := match e with
    | .literal (.bool b) => b != yes
    | .null => yes
    | _ => false
  {ctx with guardedDiagnostics := ctx.guardedDiagnostics || dead}

theorem Context.protectedBody_selected {ctx : Context} {hs : PLHandlers}
    (outside : ctx.guardedDiagnostics = false)
    (inside : (ctx.protectedBody hs).guardedDiagnostics = true) :
    ∃ arm, Selects "0Z002" hs arm := by
  cases h : Initial.choose "0Z002" hs with
  | none => simp [protectedBody, outside, h] at inside
  | some picked => exact ⟨_, picked.selected⟩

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
    guard (ctx.linearRecords || before.isEmpty || before == nullableFields cols)
    return ctx.withMutableRow name true cols
  guard (before.length == cols.length && (cols.zip before).all fun (src,dest) => implicitCast src.type.base dest.type.base)
  return ctx

/-- A terminal return consumes the whole tuple by position. Duplicate
target labels are harmless here. No individual field is ever looked up. -/
def positionalTail (name : Name) (set : Bool) : PLProgram → Bool
  | .returnValue value .done => !set && rowVariable? value == some name
  | .returnNext value next => set && rowVariable? value == some name &&
      match next with
      | .done | .returnVoid .done => true
      | _ => positionalTail name set next
  | _ => false

/-- For SELECT INTO a fresh RECORD, a supplied result descriptor and a
terminal whole-row return suffice even when the projected labels repeat.
The ordinary checker still proves each RETURN or RETURN NEXT under the
actual descriptor. No descriptor is exported across the branch boundary. -/
inductive RowAssignment (ctx : Context) (n : Name) (cols : List OutputColumn) (next : PLProgram) :
    Context → Prop where
  | ordinary (bound : assignedRow? ctx n cols = some after) : RowAssignment ctx n cols next after
  | positional (dynamic : ctx.mutableRows.lookup n = some true)
      (fresh : ctx.records.lookup n = some []) (typed : ctx.unknownFieldRows.lookup n = none)
      (result : ctx.rowResult = some (.named dest)) (present : cols ≠ [])
      (compatible : rowResultAccepts (.named dest) cols = true)
      (onlyResult : positionalTail n ctx.rowSet next = true) :
      RowAssignment ctx n cols next (ctx.withMutableRow n true cols)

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

def Context.withRowArray (ctx : Context) (n : Name) (constant : Bool) (cols : List OutputColumn) : Context :=
  let inner := ctx.hideSpecial n
  {inner with rowArrays := (n,constant,nullableFields cols) :: inner.rowArrays}

theorem Context.withRowArray_lookup (ctx : Context) (n : Name) (constant : Bool) (cols : List OutputColumn) :
    (ctx.withRowArray n constant cols).rowArrays.lookup n = some (constant,nullableFields cols) := by
  simp [withRowArray]

/-- For scalar type checking, project a field of an indexed composite
to the corresponding indexed scalar field. Only scalar fields are lifted.
The index expressions are preserved, and missing elements can yield NULL.
The projection is internal to the scalar checker, never a SQL rewrite. -/
def rowArrayProjections (cols : List OutputColumn) : List OutputColumn :=
  cols.filterMap fun field =>
    if field.type.base.isArray then none
    else some ⟨field.name,⟨.array field.type.base,true⟩,field.collation⟩

def pointIndices (indices : List Subscript) : Bool :=
  !indices.isEmpty && indices.all (fun | .index _ => true | .slice .. => false)

def expressionScope (ctx : Context) (locals : Locals) : Scope :=
  let bindings := ctx.rangeBindings ++ ctx.label.toList.flatMap fun label =>
    ctx.entryLocals.map (fun v => (label, v))
  let qualified := (bindings.map Prod.fst).eraseDups.flatMap fun label =>
    let entries := (bindings.filterMap (fun (n, v) => if n == label then some v else none)).eraseDupsBy
      (fun a b => a.name == b.name)
    (Scope.ofOutput label (localScope entries).output).relations
  let records := ctx.records.flatMap (fun (n,cs) => (Scope.ofOutput n cs).relations)
  let arrays := ctx.rowArrays.flatMap (fun (n,_,cs) => (Scope.ofOutput n (rowArrayProjections cs)).relations)
  {localScope (locals ++ ctx.boundValueLocals) with relations := qualified ++ records ++ arrays}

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
    | e@(.column ..) | e@(.parameter _) | e@(.fieldSelect (.parameter _) _) => leaf e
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
    | .fieldSelect (.subscript (.column none n none) indices) field => do
      let xs ← bindExprIndices leaf indices
      leaf (.fieldSelect (.subscript (.column none n none) xs) field)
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
  | .fieldSelect (.subscript (.column none n none) indices) field => do
    let some (_,cols) := ctx.rowArrays.lookup n | throw .unsupported
    unless pointIndices indices && indices.length ≤ 6 && (rowArrayProjections cols).any (·.name == field) do
      throw .unsupported
    return .subscript (.column (some n) field) indices
  | .fieldSelect (.parameter (.numbered i)) field => do
    let name := "$" ++ toString i
    let some fields := ctx.records.lookup name | throw .unsupported
    if i == 0 || ctx.label.isNone || fields.isEmpty then throw .unsupported
    unless fields.any (·.name == field) do throw .missingField
    return .column (some name) field
  | e@(.column qualifier name none) => do
    if qualifier.isNone && ctx.wholeValueUnsupported name then throw .unsupported
    if let some n := qualifier then
      -- A raw a.f cannot see a projected array column.
      if (ctx.rowArrays.lookup n).isSome || ctx.unknownRecord n then throw .unsupported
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

/- Expanded references in a row constructor use descriptor order.
A cast of NEW.* refers to one composite datum. Require
the ordinary firing context and exclude lexical shadows in both cases. -/
private def imageFields? (ctx : Context) (locals : Locals) (name : Name) : Option (List OutputColumn) := do
  guard (ctx.activeTable.isSome && ["new","old"].contains name && !locals.any (·.name == name) &&
    !ctx.rangeBindings.any (·.1 == name) && ctx.mutableRows.lookup name == some false)
  let .triggerRow cols ← ctx.rowResult | none
  guard (!cols.isEmpty && ctx.records.lookup name == some cols)
  return cols

private def expandedImage? (ctx : Context) (locals : Locals) (e : Advanced.Expr) : Option Advanced.Expr := do
  let .row [.pgScalar (.recordStar [name]) []] := e | none
  let cols ← imageFields? ctx locals name
  return .row (cols.map fun c => .column (some name) c.name none)

def imageComparison (ctx : Context) (locals : Locals) (expr : Advanced.Expr) : Advanced.Expr :=
  let row := fun e => (expandedImage? ctx locals e).getD e
  match expr with
  | .binary op l r => .binary op (row l) (row r)
  | .distinctFrom l r neg => .distinctFrom (row l) (row r) neg
  | _ => expr

@[simp] theorem imageComparison_column (ctx : Context) (locals : Locals) (q n s) :
    imageComparison ctx locals (.column q n s) = .column q n s := rfl

/-- DO has no argument slots. PL/pgSQL first looks up the printed
parameter name in its namespace, including quoted locals such as "$1".
Routine arguments and composite references use the ordinary lookup. -/
def scalarBinding (ctx : Context) (expr : Advanced.Expr) (locals : Locals := []) :=
  bindExpr (fun leaf => do
    if let .parameter (.numbered n) := leaf then
      if ctx.label.isNone && ctx.arguments.isEmpty && n ≤ 2147483647 then
        let name := "$" ++ toString n
        if ctx.special name then throw .unsupported
        unless locals.any (·.name == name) do throw .missingParameter
        return .column none name
    scalarLeaf ctx leaf) (imageComparison ctx locals expr)

def scalarSQL (ctx : Context) (expr : Advanced.Expr) (locals : Locals := []) : Option Advanced.Expr :=
  (scalarBinding ctx expr locals).toOption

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

/-- A PL datum carries the OID plus its actual typmod. Unmodified bpchar
and bit must use their pg_catalog identities, including under an array.
The corresponding SQL declarations CHAR and BIT default to length one. -/
def slotDataType (t : ScalarType) : DataType :=
  if t == t.unmodified then RoutineContract.storedOidType t else t.dataType

def exactSlots (ctx : Context) (locals : Locals) : Bool :=
  -- Scalar expression scope retains every field collation. The SQL
  -- parameter encoding currently preserves only default field collations.
  ctx.records.all (fun (_,cs) => cs.all fun c => c.collation == c.type.base.defaultCollation) &&
  (slots ctx locals).all (fun (_,v) => concreteType (slotDataType v.type.base) == some v.type.base)

def queryParams (ctx : Context) (locals : Locals) : SelectContract.ParameterEnv :=
  (slots ctx locals).zipIdx.map fun ((_,v),i) => ⟨i+1,slotDataType v.type.base,v.type.nullable⟩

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
  guard (q.locking.isEmpty || ((s.source matches some (.table ..)) && cursorColumns s) ||
    (s.source.isNone && s.items.all fun | .expression (.literal _) _ => true | _ => false))
  guard (q.ctes.isEmpty && !q.recursive && s.groupBy.isEmpty && s.having.isNone &&
    s.distinctOn.isEmpty && s.source.all (fun
      | .table .. | .rangeFunction .. | .functionTable .. | .join .. => true
      | .derived q .. | .derivedAnonymous q _ => (q.body matches .values _)
      | _ => false))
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

/-- VALUES cells have no input relation, including when the row list is
the only FROM source. Bind PL variables before SQL resolves the common
type of each column. Ordinals and unambiguous
generated column labels are resolved by the existing VALUES contract. -/
def boundValues (ctx : Context) (locals : Locals) (q : Advanced.Query) : Except BindIssue Advanced.Query := do
  let .values rows := q.body | throw .unsupported
  unless q.ctes.isEmpty && !q.recursive && q.locking.isEmpty do throw .unsupported
  let leaf := queryLeaf ctx locals .empty
  let mut retained := []
  for item in q.orderBy do
    match item.expr with
    | .column none n none =>
      if (List.range (rows.headD []).length).any (fun i => n == "column" ++ toString (i+1)) then
        retained := item :: retained
      else
        -- The generated SQL labels have priority. An unambiguous int4
        -- PL input, fixed for this SPI execution, cannot order two rows.
        -- First check that its btree ordering is defined.
        let .parameter (.numbered i) ← leaf item.expr | throw .unsupported
        let some (_,v) := (slots ctx locals)[i-1]? | throw .unsupported
        unless item.direction.stock && v.type.base == .int32 do throw .unsupported
    | e =>
      if sortSyntax e matches .expression then throw .unsupported
      retained := item :: retained
  let cells ← rows.mapM (fun row => row.mapM (bindExpr leaf))
  let limit ← bindExprOption leaf q.limit
  let offset ← bindExprOption leaf q.offset
  return {q with body := .values cells, orderBy := retained.reverse, limit, offset}

/-- In a sole function source, the function arguments are outside the
namespace of the rows it returns. PL lexical names become parameters there. -/
def boundRowSource (ctx : Context) (locals : Locals) : Option Advanced.From → Except BindIssue (Option Advanced.From)
  | some source@(.join ..) =>
    if plainJoin ctx locals source then pure (some source) else throw .unsupported
  | some (.derived q alias cols lateral) => do
    return some (.derived (← boundValues ctx locals q) alias cols lateral)
  | some (.derivedAnonymous q lateral) => do
    return some (.derivedAnonymous (← boundValues ctx locals q) lateral)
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

/-- Only scalar keys are eligible. In particular an aggregate, a set-returning
function or a grouping set needs the full SQL grouping rules. Positive
integer ordinals refer to target positions before PL parameter rewriting. -/
private def keyTerm : Advanced.Expr → Bool
  | .column .. | .parameter (.numbered _) | .literal (.int _) => true
  | .binary _ l r => keyTerm l && keyTerm r
  | .unary _ e | .cast e _ | .isNull e _ => keyTerm e
  | _ => false

def projectedGroups? (q : Advanced.Query) : Option Advanced.Select := do
  let .select s := q.body | none
  guard (q.ctes.isEmpty && !q.recursive && q.locking.isEmpty && q.orderBy.isEmpty &&
    q.limit.isNone && q.offset.isNone && !s.distinct && s.distinctOn.isEmpty && s.having.isNone &&
    (s.source matches some (.table ..) | some (.join ..)) && !s.items.isEmpty && !s.groupBy.isEmpty)
  guard (s.items.all fun | .expression e _ => keyTerm e | _ => false)
  guard (s.groupBy.all fun e => keyTerm e &&
    (sortSyntax e matches .expression | .integer _))
  return s

/-- Two unshadowed names of the same PL input generate the same Param
in PostgreSQL's grouping comparison. First do ordinary variable/column
resolution. Only then canonicalize a registered input, never two locals
that happen to have the same type. -/
private def groupingLeaf (ctx : Context) (locals : Locals) (scope : Scope) : BindLeaf := fun e => do
  let bound ← queryLeaf ctx locals scope e
  let .parameter (.numbered i) := bound | return bound
  let some (q,v) := (slots ctx locals)[i-1]? | throw .unsupported
  if q.isSome && (q != ctx.label || ctx.rangeBindings.any (fun (n,_) => some n == q)) then return bound
  let name := if q.isNone then (ctx.scalarAliases.lookup v.name).getD v.name else v.name
  let positional := (ctx.argumentAliases.lookup name).getD name
  if positional == v.name then return bound
  let some ((_,arg),idx) := (slots ctx locals).zipIdx.find? (fun ((qual,b),_) =>
    qual.isNone && b.name == positional) | throw .unsupported
  unless v.type == arg.type && v.collation == arg.collation do throw .unsupported
  return slotExpression idx arg

/-- Bind SQL92 GROUP BY references after resolving target expressions.
Input columns take precedence over output names. If no SQL input column
matches, a unique target alias identifies that already-bound expression.
Do not reinterpret a missing or ambiguous alias as a row-independent
PL variable. -/
private def projectedKey (ctx : Context) (scope : Scope) (leaf : BindLeaf)
    (columns : List (Advanced.Expr × Name)) (e : Advanced.Expr) :
    Except BindIssue Advanced.Expr := do
  match sortSyntax e with
  | .integer i =>
    unless i > 0 do throw .unsupported
    let some (value,_) := columns[i.toNat-1]? | throw .unsupported
    return value
  | .expression =>
    if let .column none name none := e then
      unless (scope.columns none).any (·.name == name) do
        let [(value,_)] := columns.filter (fun (_,n) => name == n) | throw .unsupported
        return value
      if ctx.conflict == .useVariable then throw .unsupported
    bindExpr leaf e
  | _ => throw .unsupported

def groupSource (ctx : Context) (locals : Locals) (s : Advanced.Select) : Bool :=
  s.source.any (plainJoin ctx locals)

/-- The SQL row projection with independently bound target and grouping
terms. SQL validity of projection alone does not imply a legal grouping. -/
structure GroupProjection where
  terms : List Advanced.Expr
  keys : List Advanced.Expr
  projection : Advanced.Query

def groupProjection (ctx : Context) (locals : Locals) (scope : Scope) (q : Advanced.Query)
    (s : Advanced.Select) : Except BindIssue GroupProjection := do
  unless groupSource ctx locals s do throw .unsupported
  let leaf := groupingLeaf ctx locals scope
  let columns ← s.items.mapM fun item => do
    let .expression e alias := item | throw .unsupported
    unless keyTerm e do throw .unsupported
    return (← bindExpr leaf e, outputName e alias)
  let predicate ← bindExprOption leaf s.whereClause
  let keys ← s.groupBy.mapM (projectedKey ctx scope leaf columns)
  let items := columns.map fun (e,n) => Advanced.SelectItem.expression e (some n)
  let select_ := {s with items, groupBy := [], distinct := true, whereClause := predicate}
  return ⟨columns.map Prod.fst,keys,{q with body := .select select_}⟩

/-- All and only the grouping terms are projected. DISTINCT therefore
uses the same expressions, equality operators and collations, with the
same positions, labels and independently resolved WHERE. -/
def boundProjectedGroups (ctx : Context) (locals : Locals) (scope : Scope) (q : Advanced.Query)
    (s : Advanced.Select) : Except BindIssue Advanced.Query := do
  let plan ← groupProjection ctx locals scope q s
  unless plan.terms.all plan.keys.contains && plan.keys.all plan.terms.contains do throw .unsupported
  return plan.projection

/-- An int4 table column combined with *distinct* PL datums does not
give identical grouping expressions. The column itself is not a key,
so no plain-column functional dependency can apply. Exclude qualified
PL slots, which can be additional names of an outer datum. -/
def distinctGroupSlots (ctx : Context) (locals : Locals) (scope : Scope) (plan : GroupProjection) :
    Bool := Id.run do
  if ctx.scalarAliasSeen then return false
  let [key] := plan.keys | return false
  let [x,y] := plan.terms | return false
  let other := if key == x then y else x
  unless key == x || key == y do return false
  let .binary op c@(.column owner n none) (.parameter (.numbered i)) := key | return false
  let .binary op' col (.parameter (.numbered j)) := other | return false
  let [field] := (scope.columns owner).filter (·.name == n) | return false
  let some (none,left) := (slots ctx locals)[i-1]? | return false
  let some (none,right) := (slots ctx locals)[j-1]? | return false
  return i > 0 && j > 0 && i != j && left.name != right.name && op == op' &&
    [BinOp.add,.sub,.mul].contains op && c == col && field.type.base == .int32 &&
    left.type.base == .int32 && right.type.base == .int32

structure UnmatchedGroup (profile : Profile) (ctx : Context) (locals : Locals) (q : Advanced.Query) where
  selection : Advanced.Select
  shape : projectedGroups? q = some selection
  ordinary : (selection.source matches some (.table ..)) = true
  exact : exactSlots ctx locals = true
  scope : Scope
  sourceUses : List Parameter
  source : SourceValid profile ctx.readCatalog (queryParams ctx locals) [] selection.source scope sourceUses
  plan : GroupProjection
  binding : groupProjection ctx locals scope q selection = .ok plan
  unmatched : distinctGroupSlots ctx locals scope plan = true
  output : List OutputColumn
  uses : List Parameter
  typed : QueryValid profile ctx.readCatalog (queryParams ctx locals) [] plan.projection output uses

def UnmatchedGroup.issue {profile ctx locals q} (_ : UnmatchedGroup profile ctx locals q) : Diagnostic :=
  ⟨"postgresql.42803", "The grouped and projected expressions refer to different PL/pgSQL datums and the column is not grouped separately"⟩

/-- The SQL assignment derivation works on the declared columns of the
named table. Inheritance changes row selection at execution. A cursor
filter stays separate so its origin must be proved before the mutation. -/
def writeProjection? (tree : MutationTree) : Option (WithBody × Option Name) := do
  let (target,sets,source,filter,returning) ← match tree with
    | .update t xs src f ret => some (t,some xs,src,f,ret)
    | .delete t src f ret => some (t,none,src,f,ret)
    | _ => none
  let (table,schema) ← MutationTreeContract.relationName target.path
  let (whereClause,cursor) := match filter with
    | some (.predicate e) => (some e,none)
    | some (.currentOf c) => (none,some c)
    | none => (none,none)
  let alias := target.alias
  match sets with
  | some xs =>
    guard (!xs.isEmpty)
    let assignments ← MutationTreeContract.assignments xs
    return (.update {schema,table,alias,assignments,whereClause,returning,fromSource := source},cursor)
  | none => return (.delete {schema,table,alias,whereClause,returning,usingSource := source},cursor)

def writeWidthError : MutationTree → Bool
  | .update _ sets .. => sets.any MutationTreeContract.wrongWidth
  | _ => false

theorem wrongWidth_no_projection (tree : MutationTree) (h : writeWidthError tree = true) :
    writeProjection? tree = none := by
  cases tree with
  | update target sets source filter returning =>
    have rejected := MutationTreeContract.assignments_wrongWidth (xs := sets) h
    simp [writeProjection?, rejected]
  | _ => contradiction

def writeRelation? (ctx : Context) : WithBody → Option RelationIdentity
  | .update u => physicalRelation? ctx u.table u.schema
  | .delete d => physicalRelation? ctx d.table d.schema
  | _ => none

inductive WritePortal (ctx : Context) (cmd : WithBody) : Option Name → Prop where
  | ordinary : WritePortal ctx cmd none
  | current (portal : positionedOrigin? ctx n = some origin) (target : writeRelation? ctx cmd = some origin) :
      WritePortal ctx cmd (some n)

def mutationTarget? : WithBody → Option Advanced.From
  | .insert i => some (.table i.table i.alias [] i.schema)
  | .update u => some (.table u.table u.alias [] u.schema)
  | .delete d => some (.table d.table d.alias [] d.schema)
  | .query _ => none

/-- FROM and USING add a separate read scope. A base table has no
expressions that could capture PL variables before the scopes are joined. -/
def mutationSource : WithBody → Option Advanced.From
  | .update u => u.fromSource
  | .delete d => d.usingSource
  | _ => none

/-- SQL target names and written columns retain their syntax. INSERT
values see lexical PL slots alone. UPDATE/DELETE reads and RETURNING
expressions see all participating relations and the PL slots. Bare
RETURNING * must expand only the target, so keep it out of the joint scope. -/
private def boundUserMutation (ctx : Context) (locals : Locals) (scope : Scope) : WithBody → Except BindIssue WithBody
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
    if u.fromSource.isSome && u.returning.any (· matches .all none _) then throw .unsupported
    let readValue := queryLeaf ctx locals scope
    -- DEFAULT is a write slot, never a PL variable or a read expression.
    let assignments ← u.assignments.mapM fun a => do
      if a.value matches .setToDefault then return a
      return {a with value := ← bindExpr readValue a.value}
    let whereClause ← bindExprOption readValue u.whereClause
    let returning ← boundItems ctx locals scope u.returning
    return .update {u with assignments, whereClause, returning}
  | .delete d => do
    if d.usingSource.isSome && d.returning.any (· matches .all none _) then throw .unsupported
    let whereClause ← bindExprOption (queryLeaf ctx locals scope) d.whereClause
    let returning ← boundItems ctx locals scope d.returning
    return .delete {d with whereClause, returning}

/-- Ordinary expressions refer to lexical slots and the logical table.
Only the separate system-column rule consumes physical heap metadata. -/
def boundMutation (ctx : Context) (locals : Locals) (scope : Scope) :=
  boundUserMutation {ctx with heaps := []} locals scope

/-- A table descriptor binds the schema and name. A separate catalog
witness supplies the physical relation identity and access method. -/
structure HeapTarget where
  schema : Name
  name : Name
  label : Name

def HeapTarget.column (t : HeapTarget) : OutputColumn :=
  ⟨t.label,⟨.catalogAtom .tid,false⟩,none⟩

def HeapTarget.supports (t : HeapTarget) (heaps : List HeapRelation) : Bool := Id.run do
  let [h] := heaps.filter (fun h => h.schema == t.schema && h.name == t.name) | return false
  return 0 < h.oid && h.oid < 4294967296 && h.kind == "r" && h.accessMethod == "heap" &&
    (heaps.filter (·.oid == h.oid)).length == 1

def heapTarget? (ctx : Context) (locals : Locals) (i : Insert) : Option HeapTarget := do
  let [.expression (.column qualifier "ctid" none) alias] := i.returning | none
  guard (qualifier.all (· == i.alias.getD i.table) && closedRowExpr ctx locals (.column qualifier "ctid"))
  let [table] := ctx.catalog.filter (·.matchesReference i.table i.schema) | none
  let some schema := table.schema | none
  guard (!table.columns.any (·.name == "ctid"))
  return ⟨schema,table.name,alias.getD "ctid"⟩

def returningTid? (ctx : Context) (locals : Locals) (i : Insert) : Option OutputColumn := do
  let target ← heapTarget? {ctx with heaps := []} locals i
  guard (target.supports ctx.heaps)
  return target.column

theorem returningTid_iff {ctx : Context} {locals : Locals} {i : Insert} {target : HeapTarget}
    (selected : heapTarget? {ctx with heaps := []} locals i = some target) (facts : List HeapRelation) :
    returningTid? {ctx with heaps := facts} locals i = some target.column ↔ target.supports facts = true := by
  unfold returningTid?
  change (do let t ← heapTarget? {ctx with heaps := []} locals i
             guard (t.supports facts)
             pure t.column) = _ ↔ _
  rw [selected]
  cases h : target.supports facts <;> simp [guard,h]
  exact fun h => nomatch h


def closedMerge (ctx : Context) (locals : Locals) (fuel : Nat) (m : Merge) : Bool :=
  let closed := closedRowExpr ctx locals
  closedRowFrom ctx locals fuel m.source && closed m.on && m.clauses.all fun w =>
    w.condition.all closed && match w.action with
    | .update assignments => assignments.all (fun a => closed a.value)
    | .updateSets xs => (MutationContract.mergeAssignedValues xs).any (fun pairs => pairs.all (fun p => closed p.2))
    | .updateTargets writes => writes.all fun (t,e) => closed e && (t.indices.flatMap Subscript.expressions).all closed
    | .insertFields ts values _ => values.all closed && ts.all fun t => t.steps.all fun step =>
      match step with
      | .subscripts xs => (xs.flatMap Subscript.expressions).all closed
      | _ => true
    | .insertTargets ts values _ => values.all closed && ts.all fun t => (t.indices.flatMap Subscript.expressions).all closed
    | .insert _ values _ => values.all closed
    | _ => true

/-- When all projected values are fixed PL slots, one row is produced
per group even if the resulting values are duplicates. Use a DISTINCT
subquery over the actual grouping key instead of deduplicating the
projected constants. No PL name enters the generated subquery scope. -/
def boundGroupedSlots (ctx : Context) (locals : Locals) (inner : Scope) (q : Advanced.Query)
    (s : Advanced.Select) : Except BindIssue Advanced.Query := do
  unless s.source matches some (.table ..) do throw .unsupported
  let [key@(.column ..)] := s.groupBy | throw .unsupported
  let leaf := groupingLeaf ctx locals inner
  let columns ← s.items.mapM fun item => do
    let .expression e alias := item | throw .unsupported
    let slot@(.parameter (.numbered _)) ← bindExpr leaf e | throw .unsupported
    return (slot,outputName e alias)
  let bound@(.column ..) ← projectedKey ctx inner leaf columns key | throw .unsupported
  let predicate ← bindExprOption leaf s.whereClause
  let keys := {s with items := [.expression bound (some "key")], whereClause := predicate, groupBy := [], distinct := true}
  let input := Advanced.From.derived {body := .select keys} "groups"
  let items := columns.map fun (e,n) => Advanced.SelectItem.expression e (some n)
  return {q with body := .select {items, source := some input}}

/-- One ordinary table may supply an inner scope for a non-lateral
USING query. The MERGE target is invisible inside this query. -/
def mergeInnerSource : Advanced.From → Option Advanced.From
  | .derived q _ _ false => do
    let s ← (rowSelect? q).orElse fun _ => projectedGroups? q
    let some t@(.table ..) := s.source | none
    return t
  | _ => none

/-- Preserve raw target labels when turning a PL variable into an SPI slot. -/
def boundMergeSource (ctx : Context) (locals : Locals) (inner : Scope) :
    Advanced.From → Except BindIssue Advanced.From
  | t@(.table ..) => pure t
  | .derived q alias cols false => do
    let sql ← match q.body with
      | .values _ => boundValues ctx locals q
      | _ => do
        if let some s := projectedGroups? q then
          boundGroupedSlots ctx locals inner q s
        else
          let some s := rowSelect? q | throw .unsupported
          unless s.source.all (fun t => t matches .table ..) do throw .unsupported
          boundQuery ctx locals inner q s
    return .derived sql alias cols false
  | _ => throw .unsupported

private def boundWriteTarget (leaf : BindLeaf) (t : ArrayWriteTarget) : Except BindIssue ArrayWriteTarget := do
  return {t with indices := ← bindExprIndices leaf t.indices}

/-- Mutation target names are not reads. Only expressions on the right of
SET and the subscript expressions on its left participate in PL lookup. -/
private def boundMergeAction (leaf : BindLeaf) : MergeAction → Except BindIssue MergeAction
  | .update xs => do
    return .update (← xs.mapM fun x => do return {x with value := ← bindExpr leaf x.value})
  | .updateTargets xs => do
    return .updateTargets (← xs.mapM fun (t, e) => do return (← boundWriteTarget leaf t, ← bindExpr leaf e))
  | .updateSets _ => throw .unsupported
  | .insert names es mode => do return .insert names (← bindExprList leaf es) mode
  | .insertFields ts es mode => do
    let fields ← ts.mapM fun t => do
      let steps ← t.steps.mapM fun step => match step with
        | .subscripts xs => do return RoutineNameStep.subscripts (← bindExprIndices leaf xs)
        | other => pure other
      return {t with steps}
    return .insertFields fields (← bindExprList leaf es) mode
  | .insertTargets ts es mode => do
    return .insertTargets (← ts.mapM (boundWriteTarget leaf)) (← bindExprList leaf es) mode
  | a@(.delete) | a@(.insertDefaults) | a@(.nothing _) => pure a

/-- PostgreSQL 16 exposes both input namespaces to ON and MATCHED, but
only the USING namespace to NOT MATCHED predicates and insertions. -/
def boundMergeOn (ctx : Context) (locals : Locals) (target source : Scope) (m : Merge) :=
  bindExpr (queryLeaf ctx locals (target ++ source)) m.on

/-- Preserve analysis order on a failed PL binding. Before reporting it,
recheck the successfully bound prefix and any condition on the failed arm.
DO NOTHING has no reads of its own and preserves the match category. -/
structure MergeBindFailure where
  issue : BindIssue
  prior : List MergeWhen

def boundMerge (ctx : Context) (locals : Locals) (target source : Scope) (m : Merge)
    (usingSource : Advanced.From) (join : Advanced.Expr) : Except MergeBindFailure Merge := do
  let both := queryLeaf ctx locals (target ++ source)
  let mut earlier : List MergeWhen := []
  for w in m.clauses do
    let leaf := if w.action.matched then both else queryLeaf ctx locals source
    let stopped := fun test issue => MergeBindFailure.mk issue
      (MergeWhen.mk test (.nothing w.action.matched) :: earlier).reverse
    let test ← (bindExprOption leaf w.condition).mapError (stopped none)
    let action ← (boundMergeAction leaf w.action).mapError (stopped test)
    earlier := ⟨test,action⟩ :: earlier
  return {m with source := usingSource, on := join, clauses := earlier.reverse}

/-- Each analyzed MERGE carries the exact parameter environment used to
lower it, with a separate parameter-free path for closed SQL. -/
inductive MergeBinding (profile : Profile) (ctx : Context) (locals : Locals) (m : Merge) :
    SelectContract.ParameterEnv → Merge → Prop where
  | closed (proof : closedMerge ctx locals depth m = true) : MergeBinding profile ctx locals m [] m
  | checked (catalog : ctx.transitionTables.isEmpty && ctx.readViews.isEmpty)
      (exact : exactSlots ctx locals = true)
      (target : SourceValid profile ctx.catalog (queryParams ctx locals) []
        (some (.table m.table m.alias [] m.schema)) targetScope [])
      (inner : SourceValid profile ctx.catalog (queryParams ctx locals) [] (mergeInnerSource m.source) innerScope innerUses)
      (sourceBound : boundMergeSource ctx locals innerScope m.source = .ok usingSource)
      (source : SourceValid profile ctx.catalog (queryParams ctx locals) [] (some usingSource) sourceScope sourceUses)
      (predicate : boundMergeOn ctx locals targetScope sourceScope m = .ok join)
      (binding : boundMerge ctx locals targetScope sourceScope m usingSource join = .ok sql) :
      MergeBinding profile ctx locals m (queryParams ctx locals) sql

def ioSetting : GucCommand → Bool
  | .set _ n _ | .assign _ [n] _ => n.toLower == "effective_io_concurrency"
  | _ => false

inductive MutationValid (profile : Profile) (ctx : Context) (locals : Locals) :
    WithBody → List OutputColumn → Prop where
  | returningTid (system : returningTid? ctx locals i = some col)
      (write : MutationValid profile ctx locals (.insert {i with returning := []}) []) :
      MutationValid profile ctx locals (.insert i) [col]
  | checked (target : mutationTarget? cmd = some relation)
      (exact : exactSlots ctx locals = true)
      (source : SourceValid profile ctx.catalog (queryParams ctx locals) [] (some relation) scope [])
      (plain : (mutationSource cmd).all (· matches .table ..) = true)
      (other : SourceValid profile ctx.catalog (queryParams ctx locals) [] (mutationSource cmd) extra [])
      (binding : boundMutation ctx locals (scope ++ extra) cmd = .ok sql)
      (analysis : WithContract.BodyValid profile ctx.catalog (queryParams ctx locals) [] sql output uses) :
      MutationValid profile ctx locals cmd output

def boundScopedTerm (ctx : Context) (locals : Locals) (scope : Scope) :=
  bindExpr (queryLeaf ctx locals scope)

/-- A JOIN predicate sees the child scopes *before* this join's NULL
extension. USING and NATURAL use SQL column names directly. -/
def bindJoinCondition (ctx : Context) (locals : Locals) (scope : Scope) :
    Advanced.JoinCondition → Except BindIssue Advanced.JoinCondition
  | .on e => return .on (← boundScopedTerm ctx locals scope e)
  | cond => pure cond

/-- Independent base relations and ordinary WITH names. Every internal node
checks its own SQL descriptor, including USING key merging, so no ON clause
sees a relation introduced later in the enclosing FROM. -/
inductive ScopedJoin (profile : Profile) (ctx : Context) (locals : Locals) (env : CTEEnv) :
    Advanced.From → Advanced.From → Scope → Prop where
  | table (source : SourceValid profile ctx.readCatalog (queryParams ctx locals) env
      (some (.table name alias aliases schema)) scope uses) :
      ScopedJoin profile ctx locals env (.table name alias aliases schema) (.table name alias aliases schema) scope
  | join (left : ScopedJoin profile ctx locals env l leftSQL ls)
      (right : ScopedJoin profile ctx locals env r rightSQL rs)
      (condition : bindJoinCondition ctx locals (ls ++ rs) rawCondition = .ok bound)
      (source : SourceValid profile ctx.readCatalog (queryParams ctx locals) env
        (some (.join kind leftSQL rightSQL bound)) scope uses) :
      ScopedJoin profile ctx locals env (.join kind l r rawCondition) (.join kind leftSQL rightSQL bound) scope

/-- Lowering a WITH member (or its consumer) binds SQL and PL names in
the visible namespace. Preserve target labels even when replacing a lexical
reference by a numbered parameter. -/
inductive ScopedBody (profile : Profile) (ctx : Context) (locals : Locals) (env : CTEEnv) :
    Advanced.Query → List OutputColumn → Prop where
  | values (binding : boundValues ctx locals q = .ok sql)
      (checked : QueryValid profile ctx.readCatalog (queryParams ctx locals) env sql output uses) :
      ScopedBody profile ctx locals env q output
  | simple (shape : rowSelect? q = some s) (binding : boundRowSource ctx locals s.source = .ok src)
      (source : SourceValid profile ctx.readCatalog (queryParams ctx locals) env src scope sourceUses)
      (bound : boundQuery ctx locals scope q {s with source := src} = .ok sql)
      (checked : QueryValid profile ctx.readCatalog (queryParams ctx locals) env sql output uses) :
      ScopedBody profile ctx locals env q output
  | joined (shape : rowSelect? q = some s) (from_ : s.source = some tree)
      (source : ScopedJoin profile ctx locals env tree src scope)
      (bound : boundQuery ctx locals scope q {s with source := some src} = .ok sql)
      (checked : QueryValid profile ctx.readCatalog (queryParams ctx locals) env sql output uses) :
      ScopedBody profile ctx locals env q output

/-- A nonrecursive WITH item contributes its renamed descriptor only to
subsequent members and the main statement. A visible CTE shadows the
unqualified catalog relation of the same name. -/
inductive ScopedBindings (profile : Profile) (ctx : Context) (locals : Locals) :
    CTEEnv → List Advanced.CTE → CTEEnv → Prop where
  | nil : ScopedBindings profile ctx locals env [] env
  | cons {opts : CTEOptions} (ordinary : opts.traversal = false)
      (body : ScopedBody profile ctx locals env q cols) (labels : ColumnAliasesValid aliases cols)
      (tail : ScopedBindings profile ctx locals (⟨n,renameOutput aliases cols,.ordinary⟩ :: env) cs final) :
      ScopedBindings profile ctx locals env (⟨n,q,aliases,opts⟩ :: cs) final

/-- SQL resolves ORDER BY against the set output. LIMIT and OFFSET can
use PL variables in a scope with no operand columns. -/
def bindSetTail (ctx : Context) (locals : Locals) (q : Advanced.Query) :
    Except BindIssue (Option Advanced.Expr × Option Advanced.Expr) := do
  unless q.ctes.isEmpty && !q.recursive do throw .unsupported
  let leaf := queryLeaf ctx locals .empty
  return (← bindExprOption leaf q.limit, ← bindExprOption leaf q.offset)

/-- When the only range item is a subquery, its input namespace is empty.
The surrounding SELECT binds its columns only after deriving their types. -/
def derivedInput? (q : Advanced.Query) : Option (Advanced.Select × Advanced.Query) := do
  let .select s := q.body | none
  guard (q.ctes.isEmpty && !q.recursive && q.locking.isEmpty && s.groupBy.isEmpty &&
    s.having.isNone && s.distinctOn.isEmpty)
  match s.source with
  | some (.derived child ..) | some (.derivedAnonymous child _) => return (s,child)
  | _ => none

def replaceInput (s : Advanced.Select) (input : Advanced.Query) : Option Advanced.From :=
  match s.source with
  | some (.derived _ a cs lateral) => some (.derived input a cs lateral)
  | some (.derivedAnonymous _ lateral) => some (.derivedAnonymous input lateral)
  | _ => none

/-- Preserve a compound query until SQL type resolution. In particular, an
unknown string literal must not be coerced independently at a SELECT leaf.
PL parameters are resolved against each operand's own source scope. -/
inductive CompoundBinding (profile : Profile) (ctx : Context) (locals : Locals) :
    Advanced.Query → Advanced.Query → Prop where
  | closed (independent : closedRowQuery ctx locals fuel q = true) :
      CompoundBinding profile ctx locals q q
  | ties (shape : q.body = .fetchWithTies child)
      (nested : CompoundBinding profile ctx locals child input) :
      CompoundBinding profile ctx locals q {q with body := .fetchWithTies input}
  | setOp (shape : q.body = .set op all l r)
      (left : CompoundBinding profile ctx locals l l')
      (right : CompoundBinding profile ctx locals r r')
      (bound : bindSetTail ctx locals q = .ok page) :
      CompoundBinding profile ctx locals q
        {q with body := .set op all l' r', limit := page.1, offset := page.2}
  | values (bound : boundValues ctx locals q = .ok sql) :
      CompoundBinding profile ctx locals q sql
  | simple (shape : rowSelect? q = some s)
      (binding : boundRowSource ctx locals s.source = .ok src)
      (source : SourceValid profile ctx.readCatalog (queryParams ctx locals) [] src scope uses)
      (bound : boundQuery ctx locals scope q {s with source := src} = .ok sql) :
      CompoundBinding profile ctx locals q sql
  | derived (shape : derivedInput? q = some (s,child))
      (nested : CompoundBinding profile ctx locals child child')
      (source : SourceValid profile ctx.readCatalog (queryParams ctx locals) []
        (replaceInput s child') scope uses)
      (bound : boundQuery ctx locals scope q {s with source := replaceInput s child'} = .ok sql) :
      CompoundBinding profile ctx locals q sql

/-- Binding cannot regroup EXCEPT, exchange the operands, change ALL
or move the final sort into an operand. -/
theorem CompoundBinding.set_shape (binding : CompoundBinding profile ctx locals q sql)
    (shape : q.body = .set op all l r) :
    ∃ l' r', sql.body = .set op all l' r' ∧ sql.orderBy = q.orderBy ∧
      CompoundBinding profile ctx locals l l' ∧ CompoundBinding profile ctx locals r r' := by
  cases binding with
  | @closed fuel _ h =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [closedRowQuery, shape, Bool.and_eq_true] at h
      exact ⟨l,r,shape,rfl,.closed h.2.1,.closed h.2.2⟩
  | ties body _ => rw [shape] at body; contradiction
  | setOp body left right _ =>
    rw [shape] at body
    cases body
    exact ⟨_,_,rfl,rfl,left,right⟩
  | values h => simp [boundValues, shape] at h
  | simple h _ _ _ => simp [rowSelect?, shape] at h
  | derived h _ _ _ => simp [derivedInput?, shape] at h

/-- Only these outer forms need the compound binder. Direct VALUES and
ordinary SELECTs retain their existing descriptor and grouping rules. -/
def compoundRows (q : Advanced.Query) : Bool :=
  match q.body with
  | .set .. | .fetchWithTies _ | .namedWindows .. => true
  | _ => (rowSelect? q).isNone && (derivedInput? q).isSome

/-- A named window has additional input expressions outside the SELECT
target list. Leave the references untouched only when both the SELECT and
all window operands are independent of the procedural namespace. -/
def independentWindows (ctx : Context) (locals : Locals) (fuel : Nat) (q : Advanced.Query) : Bool :=
  match q.body with
  | .namedWindows s _ es =>
    s.items.all (fun
      | .expression (.pgScalar (.appliedWindow _) _) _ => true
      | _ => false) &&
    closedRowQuery ctx locals fuel {q with body := .select s} &&
    es.all (closedRowExpr ctx locals)
  | _ => false

inductive RowsValid (profile : Profile) (ctx : Context) (locals : Locals) (q : Advanced.Query) :
    List OutputColumn → Prop where
  | windows (independent : independentWindows ctx locals fuel q = true)
      (analysis : WindowContract.Valid profile ctx.readCatalog [] q output) :
      RowsValid profile ctx locals q output
  | compound (exact : exactSlots ctx locals = true)
      (binding : CompoundBinding profile ctx locals q sql)
      (analysis : QueryValid profile ctx.readCatalog (queryParams ctx locals) [] sql output uses) :
      RowsValid profile ctx locals q output
  | scoped (exact : exactSlots ctx locals = true) (ordinary : q.recursive = false)
      (names : CTENamesValid q.ctes) (bindings : ScopedBindings profile ctx locals [] q.ctes env)
      (body : ScopedBody profile ctx locals env (withoutWith q) output) :
      RowsValid profile ctx locals q output
  | cte (closed : closedRowQuery ctx locals fuel q = true)
      (certificate : CTERowsContract.Certificate profile ctx.readCatalog [] none q) :
      RowsValid profile ctx locals q certificate.output
  | values (exact : exactSlots ctx locals = true)
      (binding : boundValues ctx locals q = .ok sql)
      (analysis : QueryValid profile ctx.readCatalog (queryParams ctx locals) [] sql output uses) :
      RowsValid profile ctx locals q output
  | projected (shape : projectedGroups? q = some s)
      (exact : exactSlots ctx locals = true)
      (source : SourceValid profile ctx.readCatalog (queryParams ctx locals) [] s.source scope sourceUses)
      (bound : boundProjectedGroups ctx locals scope q s = .ok sql)
      (analysis : QueryValid profile ctx.readCatalog (queryParams ctx locals) [] sql output uses) :
      RowsValid profile ctx locals q output
  | checked (shape : rowSelect? q = some s)
      (exact : exactSlots ctx locals = true)
      (sourceBound : boundRowSource ctx locals s.source = .ok from_)
      (source : SourceValid profile ctx.readCatalog (queryParams ctx locals) [] from_ scope sourceUses)
      (bound : boundQuery ctx locals scope q {s with source := from_} = .ok sql)
      (analysis : QueryValid profile ctx.readCatalog (queryParams ctx locals) [] sql output uses) :
      RowsValid profile ctx locals q output
  | grouped (shape : rowSelect? q = some s)
      (exact : exactSlots ctx locals = true)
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

theorem RowTargets.width {locals emptyNull cols targets} (h : RowTargets locals emptyNull cols targets) :
    cols.length = targets.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp [ih]

theorem rowResultAccepts_arity {expected actual}
    (h : rowResultAccepts (.named expected) actual = true) : expected.length = actual.length := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

/-- PostgreSQL moves fields by position. In ordinary mode an excess
field is discarded only after the complete query was typed. A missing
field writes a SQL NULL to a writable nullable destination. A strict
assignment retains the exact arity rule. -/
inductive ProjectedTargets (ctx : Context) (locals : Locals) (emptyNull : Bool)
    (cols : List OutputColumn) (targets : List Name) : Prop where
  | exact (bound : RowTargets locals emptyNull cols targets)
  | truncate (policy : ctx.strictMultiAssignment = false) (excess : targets.length < cols.length)
      (bound : RowTargets locals emptyNull (cols.take targets.length) targets)
  | pad (policy : ctx.strictMultiAssignment = false) (missing : cols.length < targets.length)
      (bound : RowTargets locals emptyNull cols (targets.take cols.length))
      (writable : (targets.drop cols.length).all (fun n =>
        (locals.find? (·.name == n)).any fun v => !v.constant && v.type.nullable) = true)

theorem ProjectedTargets.strict {ctx locals emptyNull cols targets}
    (writes : ProjectedTargets ctx locals emptyNull cols targets)
    (enabled : ctx.strictMultiAssignment = true) : RowTargets locals emptyNull cols targets := by
  cases writes with
  | exact bound => exact bound
  | truncate policy _ _ | pad policy _ _ _ => simp [enabled] at policy

theorem ProjectedTargets.arity {ctx locals emptyNull cols targets}
    (writes : ProjectedTargets ctx locals emptyNull cols targets)
    (enabled : ctx.strictMultiAssignment = true) : cols.length = targets.length :=
  (writes.strict enabled).width

theorem ProjectedTargets.missing_nullable {ctx locals emptyNull cols targets}
    (writes : ProjectedTargets ctx locals emptyNull cols targets) {n : Name}
    (absent : n ∈ targets.drop cols.length) :
    (locals.find? (·.name == n)).any (fun v => !v.constant && v.type.nullable) = true := by
  cases writes with
  | exact bound => simp [bound.width] at absent
  | truncate _ excess _ =>
    rw [List.drop_eq_nil_of_le (Nat.le_of_lt excess)] at absent
    contradiction
  | pad _ _ _ writable => exact List.all_eq_true.mp writable n absent

/-- Exact noncollatable element matches for the anycompatiblearray overload.
The result is nullable even for non-null operands (item absent). The optional
start index is int4. Array dimensions are checked during evaluation. -/
def localBuiltin? (name : List Name) (inputs : List ScalarInput) : Option ExactType := do
  let n ← match name with
    | [n] | ["pg_catalog",n] => some n
    | _ => none
  match n, inputs with
  | "array_position", .known ⟨.array element,_⟩ :: item :: tail =>
    guard ([ScalarType.int32,.int64,.smallInt,.bool,.date,.uuid].contains element)
    guard (item.base == some element || item == .unknown true)
    guard (tail.isEmpty || tail.map ScalarInput.base == [some .int32])
    return ⟨.int32,true⟩
  | "parse_ident", text :: tail =>
    guard (text.base.isNone || text.base == some .text)
    guard (tail.isEmpty || tail.map ScalarInput.base == [some .bool])
    return ⟨.array .text,inputs.any ScalarInput.nullable⟩
  | _, _ => none

private def imageDatum (ctx : Context) (locals : Locals) : Advanced.Expr → Bool
  | .column none n none | .pgScalar (.recordStar [n]) [] => (imageFields? ctx locals n).isSome
  | _ => false

private def renderLocal (ctx : Context) (locals : Locals) (n : Name) (t : ScalarType) : Bool :=
  ctx.activeTable.isSome && !ctx.special n && (locals.find? (·.name == n)).any
    (fun v => v.type.base == t && v.collation.isNone)

private def imagePredicate (ctx : Context) (locals : Locals) : Advanced.Expr → Bool
  | .binary .and l r => imagePredicate ctx locals l && imagePredicate ctx locals r
  | .binary .eq (.column none n none) (.literal (.text _)) =>
    ["tg_op","tg_when","tg_level"].contains n && renderLocal ctx locals n .text
  | _ => false

private def stringSlots : List Char → Option Nat
  | [] => some 0
  | '%' :: '%' :: cs => stringSlots cs
  | '%' :: 's' :: cs => Nat.succ <$> stringSlots cs
  | '%' :: _ => none
  | _ :: cs => stringSlots cs

/-- A searched CASE over trigger text comparisons can supply one formatted
argument. Missing ELSE is typed SQL NULL. Only %s and %% are admitted,
including the null-composite behavior of %s. -/
private def imageFormat (ctx : Context) (locals : Locals) : Nat → Advanced.Expr → Bool
  | 0, _ => false
  | fuel+1, .call names (.literal (.text fmt) :: values) =>
    builtinName names == some "format" && values.length < 100 && stringSlots fmt.toList == some values.length &&
    values.all fun arg =>
      ((arg matches .column ..) && imageDatum ctx locals arg) || match arg with
      | .column none n none => renderLocal ctx locals n .text
      | _ => imageFormat ctx locals fuel arg
  | fuel+1, .caseExpr none arms none =>
    !arms.isEmpty && arms.all fun (test,value) =>
      imagePredicate ctx locals test && imageFormat ctx locals fuel value
  | _, _ => false

def triggerCall? (ctx : Context) (locals : Locals) (names : List Name) (args : List Advanced.Expr) :
    Option ExactType := do
  guard (ctx.activeTable.isSome && ctx.registry.isNone)
  if imageFormat ctx locals 12 (.call names args) then return ⟨.text,false⟩
  let [.column none n none, value] := args | none
  guard (builtinName names == some "array_append" && renderLocal ctx locals n (.array .text) &&
    imageFormat ctx locals 12 value)
  return ⟨.array .text,false⟩

def triggerCast? (ctx : Context) (locals : Locals) (arg : Advanced.Expr) (target : DataType) :
    Option ExactType := do
  guard (ctx.activeTable.isSome && ctx.registry.isNone)
  if isRegclassTarget target && arg == .column none "tg_relid" none &&
      renderLocal ctx locals "tg_relid" (.catalogAtom .oid) then return ⟨.catalogAtom .regclass,true⟩
  guard (target == ⟨.text,[]⟩)
  if imageDatum ctx locals arg then return ⟨.text,true⟩
  match arg with
  | .call names [value] =>
    guard ((builtinName names).any (["to_json","to_jsonb","row_to_json"].contains ·) &&
      (value matches .column ..) && imageDatum ctx locals value)
  | .cast (.column none "tg_relid" none) t =>
    guard (isRegclassTarget t && renderLocal ctx locals "tg_relid" (.catalogAtom .oid))
  | _ => none
  return ⟨.text,true⟩

mutual
  inductive ScalarValid (profile : Profile) (ctx : Context) (locals : Locals) : Advanced.Expr → ExprType → Prop where
    | typed (lowered : scalarSQL ctx expr locals = some sql)
        (valid : ExprValidCore (QueryValid profile [] []) [] [] (expressionScope ctx locals) sql type [])
        (collation : ExprCollationValidCore (QueryValid profile [] []) profile [] [] (expressionScope ctx locals) sql type d) :
        ScalarValid profile ctx locals expr type

    /-- A source-free SELECT with one unaliased target and no clauses yields
    exactly one row. Its projected type resolves an unknown value to TEXT. -/
    | singletonSelect (child : ScalarValid profile ctx locals e type) :
        ScalarValid profile ctx locals (.scalarQuery {body := .select {items := [.expression e none]}}) (some (projectedType type))
    | queryValue (value : QueryValue profile ctx locals q t) :
        ScalarValid profile ctx locals (.scalarQuery q) (some t)
    /-- Both row predicates return a non-null Boolean. They need not be
    complementary on a partially null record. -/
    | recordNull (bound : ctx.returnedRow? e = some cols) :
        ScalarValid profile ctx locals (.isNull e neg) (some ⟨.bool,false⟩)
    | triggerCall (typed : triggerCall? ctx locals names args = some t) :
        ScalarValid profile ctx locals (.call names args) (some t)
    | triggerCast (typed : triggerCast? ctx locals arg target = some t) :
        ScalarValid profile ctx locals (.cast arg target) (some t)
    | recordJson (stock : ctx.registry = none) (fn : builtinName path = some "row_to_json")
        (bound : ctx.returnedRow? e = some cols) :
        ScalarValid profile ctx locals (.call path [e]) (some ⟨.json,true⟩)
    | existsRows (rows : RowsValid profile ctx locals q cols) :
        ScalarValid profile ctx locals (.exists q) (some ⟨.bool,false⟩)
    | localBuiltin (stock : ctx.registry = none) (operands : CallInputs profile ctx locals args inputs)
        (binding : localBuiltin? name inputs = some t) :
        ScalarValid profile ctx locals (.call name args) (some t)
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

/-- A scalar field of a fresh RECORD cannot have a type derivation. A
known composite initialized to SQL NULL still has its field descriptor. -/
theorem unassigned_field_invalid {ctx : Context} (empty : ctx.unassignedRecord n = true) :
    ¬ ScalarValid profile ctx locals (.column (some n) field none) t := by
  have unknown : ctx.unknownRecord n = true := (Bool.and_eq_true_iff.mp empty).2
  intro valid
  cases valid with
  | typed lowered _ _ =>
    simp [scalarSQL, scalarBinding, bindExpr, scalarLeaf, unknown, Except.toOption] at lowered
    contradiction

def diagnosticArea (stacked : Bool) : PLDiagnostic → Bool
  | .context => true
  | .rowCount | .routineOid => !stacked
  | _ => stacked

def diagnosticFits (d : PLDiagnostic) (target : ScalarType) : Bool :=
  match d with
  -- ROW_COUNT is an int8 datum. PL/pgSQL uses assignment coercion,
  -- including narrowing to int4 or int2 with a runtime range check.
  | .rowCount => implicitCast .int64 target || target == .int32 || target == .smallInt || target.isString
  | .routineOid => target.isString || target == .catalogAtom .oid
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

/-- PL/pgSQL assignments also admit narrowing numeric casts and array
element assignment casts. Runtime magnitude checks remain with PostgreSQL.
Only the integer spellings 0 and 1 pass Boolean input via the procedural
I/O fallback. A string initializer needs the destination input grammar. -/
def valueAssignable (expr : Advanced.Expr) (type : ExprType) (target : ScalarType) : Bool :=
  AssignmentContract.assignable expr type target ||
    match expr, type with
    | .literal (.text s), _ =>
      target == .catalogAtom .refcursor || LiteralInput.classify target s == .accepted
    | .literal (.int n), some t =>
      (target == .bool && (n == 0 || n == 1)) || (t.base.numericRank.isSome && target.numericRank.isSome)
    | _, some ⟨.array element, _⟩ =>
      element.numericRank.isSome && match target with
      | .array dest => dest == .text || dest.numericRank.isSome
      | _ => false
    | _, some t => t.base.numericRank.isSome && target.numericRank.isSome
    | _, none => false

/-- The six PostgreSQL numeric types admit elementwise array assignment.
An ARRAY expression can consequently have a wider OID than the array
declared by its PL/pgSQL return slot. -/
theorem numericArrayAssignment {source dest : ScalarType} (src : source.numericRank.isSome = true)
    (dst : dest.numericRank.isSome = true) :
    valueAssignable (.array items) (some ⟨.array source,nullable⟩) (.array dest) = true := by
  simp [valueAssignable,src,dst]

inductive ValueFits (profile : Profile) (ctx : Context) (locals : Locals) (target : ExactType) : Advanced.Expr → Prop where
  /-- Trigger assignments may send an integer or relation identity through
  the stock output function and text input. The rendered regclass name
  depends on visibility in the active search path. -/
  | triggerOutput (site : ctx.activeTable.isSome = true) (stock : ctx.registry = none)
      (expression : ScalarValid profile ctx locals expr (some t))
      (source : [ScalarType.smallInt,.int32,.int64,.catalogAtom .oid,.catalogAtom .regclass].contains t.base = true)
      (text : target.base = .text) (nulls : (target.nullable || !t.nullable) = true) :
      ValueFits profile ctx locals target expr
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
      (literal : commonLiteralInputs .int32 [functionStringLiteral e] = .accepted)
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
      (wf : DataTypeWellFormed d.type) (concrete : localScalarType d.type = some type)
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
def cursorAssignments? {α : Type} (name : α → Name) (formals : List α)
    (args : List CallArgument) : Option (List (Advanced.Expr × α)) := do
  guard (formals.length == args.length)
  let actuals ← args.zipIdx.mapM fun (arg, i) => do
    let p ← match arg with
      | .positional _ => formals[i]?
      | .named n _ .assignment => formals.find? (fun f => name f == n)
      | .named _ _ .arrow => none
    return (arg.expression,p)
  guard (actuals.map (fun (_,v) => name v)).Nodup
  return actuals

def cursorActuals? (formals : Locals) (args : List CallArgument) :=
  cursorAssignments? Local.name formals args

/-- The composite datum has its own null flag. A non-null constructor
can have nulls in every field. Width changes require a separate rule
because strict_multi_assignment can turn them into errors. -/
inductive RowInput (profile : Profile) (ctx : Context) (locals : Locals) (cols : List OutputColumn) :
    Bool → Advanced.Expr → Prop where
  | null : RowInput profile ctx locals cols false .null
  | constructor (fields : FieldValues profile ctx locals cols es) :
      RowInput profile ctx locals cols required (.row es)
  | variable (source : ctx.returnedRow? e = some sourceCols)
      (compatible : rowResultAccepts (.named cols) sourceCols = true) :
      RowInput profile ctx locals cols false e

/-- A point assignment selects a writable element. Literal NULL
subscripts fail independently of any runtime array dimensions. -/
structure RowArrayIndex (profile : Profile) (ctx : Context) (locals : Locals)
    (n : Name) (indices : List Subscript) (cols : List OutputColumn) : Prop where
  target : ctx.rowArrays.lookup n = some (false,cols)
  point : pointIndices indices = true
  size : indices.length ≤ 6
  bounds : ArrayBounds profile ctx locals (boundExpressions indices)
  nonNull : (boundExpressions indices).contains .null = false

theorem RowArrayIndex.writable (h : RowArrayIndex profile ctx locals n xs cols) :
    ∀ cs, ctx.rowArrays.lookup n ≠ some (true,cs) := by
  intro cs
  rw [h.target]
  simp

inductive RowArrayValue (profile : Profile) (ctx : Context) (locals : Locals)
    (cols : List OutputColumn) : Advanced.Expr → Prop where
  | direct (input : RowInput profile ctx locals cols false e) :
      RowArrayValue profile ctx locals cols e
  | element (source : ctx.rowArrays.lookup n = some (constant,other))
      (point : pointIndices xs = true) (size : xs.length ≤ 6)
      (bounds : ArrayBounds profile ctx locals (boundExpressions xs))
      (compatible : rowResultAccepts (.named cols) other = true) :
      RowArrayValue profile ctx locals cols (.subscript (.column none n none) xs)

inductive RowArrayField (profile : Profile) (ctx : Context) (locals : Locals)
    (cols : List OutputColumn) : List RoutineNameStep → Advanced.Expr → Prop where
  | field (present : cols.find? (·.name == f) = some c)
      (value : ValueFits profile ctx locals c.type e) :
      RowArrayField profile ctx locals cols [.field f] e
  | array (present : cols.find? (·.name == f) = some c) (container : c.type.base.isArray = true)
      (width : xs.length > 0 ∧ xs.length ≤ 6)
      (bounds : ArrayBounds profile ctx locals (boundExpressions xs))
      (nonNull : (boundExpressions xs).contains .null = false)
      (value : ValueFits profile ctx locals (storeTargetType c.type.base xs) e) :
      RowArrayField profile ctx locals cols [.field f,.subscripts xs] e

theorem RowArrayField.startsWithField (h : RowArrayField profile ctx locals cols path e) :
    ∃ n rest, path = .field n :: rest := by
  cases h <;> exact ⟨_,_,rfl⟩

inductive RowDefault (profile : Profile) (ctx : Context) (locals : Locals) (cols : List OutputColumn) :
    Bool → Option (Advanced.Expr ⊕ Advanced.Query) → Prop where
  | omitted : RowDefault profile ctx locals cols false none
  | value (fits : RowInput profile ctx locals cols required e) :
      RowDefault profile ctx locals cols required (some (.inl e))

theorem RowDefault.required_constructor
    (h : RowDefault profile ctx locals cols true init) :
    ∃ es, init = some (.inl (.row es)) ∧ FieldValues profile ctx locals cols es := by
  cases h with
  | value value =>
    cases value with
    | constructor fields => exact ⟨_,rfl,fields⟩

inductive ActualValues (profile : Profile) (ctx : Context) (locals : Locals) :
    List (Advanced.Expr × CursorSlot) → Prop where
  | nil : ActualValues profile ctx locals []
  | scalar (fits : ValueFits profile ctx locals slot.type e) (rest : ActualValues profile ctx locals xs) :
      ActualValues profile ctx locals ((e,.scalar slot) :: xs)
  | oidLiteral (target : slot.type.base = .catalogAtom .oid) (small : v ≤ 2147483647)
      (rest : ActualValues profile ctx locals xs) :
      ActualValues profile ctx locals ((.literal (.int v),.scalar slot) :: xs)
  | row (fits : RowInput profile ctx locals cols false e) (rest : ActualValues profile ctx locals xs) :
      ActualValues profile ctx locals ((e,.row name cols) :: xs)

inductive CursorArguments (profile : Profile) (ctx : Context) (locals : Locals)
    (formals : List CursorSlot) (args : List CallArgument) : Prop where
  | assigned (resolution : cursorAssignments? CursorSlot.name formals args = some assignedValues)
      (values : ActualValues profile ctx locals assignedValues) :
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
  let scalar (v : Local) :=
    let direct := match parts with
      | [src] => if src == name then introduced.scalarAliases else (name,src) :: introduced.scalarAliases
      | _ => introduced.scalarAliases
    let context := {introduced with scalarAliases := direct, scalarAliasSeen := true}
    (context.qualifyLocal {v with name}, {v with name} :: withoutScalar locals name)
  match parts with
  | [source] =>
    if let some v := locals.find? (·.name == source) then return scalar v
    if let some (constant,cols) := ctx.rowArrays.lookup source then
      if !(decide (recordShape ctx name cols)) then throw .unsupported
      return (introduced.withRowArray name constant cols, withoutScalar locals name)
    if let some cols := ctx.records.lookup source then
      if ctx.mutableRows.lookup source == some true || !(decide (recordShape ctx name cols)) then throw .unsupported
      let bound := match ctx.mutableRows.lookup source with
        | some _ => introduced.withMutableRow name false cols
        | none => if ctx.constantRows.contains source then introduced.withConstantRow name cols else introduced.withRecord name cols
      let bound := if ctx.requiredRows.contains source then {bound with requiredRows := name :: bound.requiredRows} else bound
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

/-- System attributes are outside the user-column projection. Their
availability depends on the relation kind, so a miss cannot refute them. -/
private def unresolvedAttribute (name : Name) : TypeRefError :=
  if ["tableoid","ctid","xmin","xmax","cmin","cmax"].contains name then .unknown else .missingColumn

/-- Copy the attribute type, typmod and collation identity. The SPI
translation spells a nondefault identity as a qualified SQL collation,
so require that spelling to resolve back to the same object. -/
private def columnTypeRef (profile : Profile) (catalog : Catalog) (schema : Option Name) (table col : Name) :
    Except TypeRefError (ScalarType × Option CollationEntry) := do
  let [row] := catalog.filter (·.matchesReference table schema) | throw .unknown
  let some c := row.columns.find? (·.name == col) | throw (unresolvedAttribute col)
  let some t := concreteType c.type | throw .unknown
  let source := tableColumnCollation row c t
  if source == t.defaultCollation then return (t,none)
  let some id := source | throw .collation
  let some entry := profile.collations.lookupId id | throw .collation
  unless t.collatable && profile.collations.lookup [entry.schema,entry.name] == some entry do throw .collation
  return (t,some entry)

/-- Unqualified lexical scalars take priority. A qualified block variable or
function input may also supply its type. A table-column reference copies
the column type and typmod; relation constraints are separate. -/
def localTypeRef (profile : Profile) (ctx : Context) (locals : Locals) :
    List Name → Except TypeRefError (ScalarType × Option CollationEntry)
  | [n] =>
    if let some v := locals.find? (·.name == n) then pure (v.type.base,v.collation)
    else if ctx.special n then throw .unknown else
      match n with
      | "int2" => pure (.smallInt,none) | "int4" => pure (.int32,none) | "int8" => pure (.int64,none)
      | "text" => pure (.text,none) | "bool" => pure (.bool,none) | _ => throw .unknown
  | [q,n] => do
    if let some v := ctx.blockTarget? q n then return (v.type.base,v.collation)
    if ctx.label == some q then
      if let some v := ctx.entryLocals.find? (·.name == n) then return (v.type.base,v.collation)
    if ctx.special q || ctx.blockLabels.contains q || ctx.label == some q then throw .unknown
    columnTypeRef profile ctx.catalog none q n
  | [ns,r,n] => columnTypeRef profile ctx.catalog (some ns) r n
  | _ => throw .unknown

def typeRefDecl (name : Name) (base : ScalarType) (constant notNull : Bool) (init : Option Advanced.Expr) : PLLocalDecl :=
  ⟨name,slotDataType base,constant,notNull,init⟩

def specifiedDecl (n : Name) (t : ObjectTypeName) (constant notNull : Bool) (v : Option (Advanced.Expr ⊕ Advanced.Query)) : PLLocalDecl :=
  ⟨n, t.lookupType, constant, notNull, v.map (fun | .inl e => e | .inr q => .scalarQuery q)⟩

def localCollation (profile : Profile) (type : DataType) : Option (List Name) → Except String (Option CollationEntry)
  | none => pure none
  | some names => do
    let some t := RoutineContract.routineType type | throw "plpgsql_type"
    let some entry := profile.collations.lookup names | throw "postgresql.42704"
    unless t.collatable do throw "postgresql.42804"
    return some entry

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
  types.zipIdx.map fun (t,i) => ⟨i+1,RoutineContract.storedOidType t.base,t.nullable⟩

/-- SQL whitespace, statement separators and comments cannot produce
a command tree. PostgreSQL line comments stop at either CR or LF. A
block comment may nest and must close even at the end of the input. -/
private def emptyCommands : List Char → Nat → Bool → Bool
  | [], depth, _ => depth == 0
  | c :: cs, 0, true => emptyCommands cs 0 (c != '\n' && c != '\r')
  | '-' :: '-' :: cs, 0, false => emptyCommands cs 0 true
  | '/' :: '*' :: cs, depth, false => emptyCommands cs (depth+1) false
  | '*' :: '/' :: cs, depth+1, false => emptyCommands cs depth false
  | _ :: cs, depth+1, false => emptyCommands cs (depth+1) false
  | c :: cs, 0, false => [9,10,12,13,32,59].contains c.toNat && emptyCommands cs 0 false
  | _, _+1, true => false

def emptyDynamicText (sql : String) : Bool :=
  !sql.toList.contains '\u0000' && emptyCommands sql.toList 0 false

/-- A nonempty command requires a parsed SQL template. An empty literal
has no row descriptor and still evaluates its USING expressions. Runtime
variables and computed SQL strings have no constructor. -/
inductive DynamicValid (profile : Profile) (ctx : Context) (locals : Locals) :
    PLCommand → List Advanced.Expr → Bool → List OutputColumn → Prop where
  | empty (blank : emptyDynamicText sql = true) (values : UsingValues profile ctx locals args types) :
      DynamicValid profile ctx locals (.runtime (.literal (.text sql))) args false []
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

/-- An anchored row has an exact, ordered descriptor, even for
collations different from the default of the base type. -/
def rowScope (ctx : Context) (n : Name) (cols : List OutputColumn) : Bool :=
  ctx.label != some n && !ctx.blockLabels.contains n &&
    !(ctx.rangeBindings.map Prod.fst).contains n && (cols.map (·.name)).Nodup

def Context.withFixedRow (ctx : Context) (n : Name) (constant required : Bool) (cols : List OutputColumn) :=
  let inner := if constant then ctx.withConstantRow n (nullableFields cols)
               else ctx.withMutableRow n false cols
  if required then {inner with requiredRows := n :: inner.requiredRows} else inner

theorem Context.fixedRow_required (ctx : Context) (n : Name) (constant : Bool) (cols : List OutputColumn) :
    n ∈ (ctx.withFixedRow n constant true cols).requiredRows := by
  simp [withFixedRow]

/-- A cursor parameter inherits a type, typmod and collation, without
copying the nullability or mutability of the referenced declaration. -/
def cursorAnchor (profile : Profile) (ctx : Context) (locals : Locals) (parts : List Name) :
    Except TypeRefError (ScalarType × Option CollationEntry) := do
  -- Each earlier scalar parameter also belongs to the cursor's namespace.
  -- A missing qualified parameter can still be a column of a real table.
  if let [q,n] := parts then
    if !ctx.special q then
      if let some (_,v) := ctx.rangeBindings.find? (fun (label,v) => label == q && v.name == n) then
        return (v.type.base,v.collation)
  match localTypeRef profile ctx locals parts with
  | .ok pair => return pair
  | .error .unknown =>
    let (ns,t,c) ← match parts with
      | [r,c] => do
        if ctx.special r || ctx.blockLabels.contains r || ctx.label == some r then throw .unknown
        pure (none,r,c)
      | [ns,r,c] => pure (some ns,r,c)
      | _ => throw .unknown
    let some fields := ctx.stockFields? ns t | throw .unknown
    let some field := fields.find? (·.name == c) | throw (unresolvedAttribute c)
    if field.collation == field.base.defaultCollation then return (field.base,none)
    let some entry := field.collation.bind profile.collations.lookupId | throw .collation
    unless field.base.collatable && profile.collations.lookup [entry.schema,entry.name] == some entry do throw .collation
    return (field.base,some entry)
  | .error e => throw e

inductive CursorParameter (p : Profile) (ctx : Context) (locals : Locals) (n : Name) :
    PLCursorType → CursorSlot → Prop where
  | ordinary (known : cursorFormals? [(n,t)] = some [arg]) :
      CursorParameter p ctx locals n (.ordinary t) (.scalar arg)
  | anchored (source : cursorAnchor p ctx locals parts = .ok (base,coll)) :
      CursorParameter p ctx locals n (.typeRef parts) (.scalar ⟨n,⟨base,true⟩,false,coll⟩)
  | row (source : ctx.anchorRow? ns t = some cols) (shape : recordShape ctx n cols) :
      CursorParameter p ctx locals n (.rowType ns t) (.row n cols)

def CursorSlot.enter (ctx : Context) (locals : Locals) (cursor : Name) : CursorSlot → Context × Locals
  | .scalar arg => (ctx.forCursorQuery cursor [arg],cursorQueryLocals locals [arg])
  | .row n cols => (ctx.withRecord n cols,withoutScalar locals n)

/-- Earlier cursor parameters are in scope when resolving a later
%TYPE reference. The body sees only the outer context plus the portal. -/
inductive CursorParameters (p : Profile) (cursor : Name) :
    Context → Locals → List (Name × PLCursorType) → List CursorSlot → Context → Locals → Prop where
  | nil : CursorParameters p cursor ctx locals [] [] ctx locals
  | cons (legal : localNameValid n = true) (head : CursorParameter p ctx locals n t arg)
      (tail : CursorParameters p cursor (arg.enter ctx locals cursor).1 (arg.enter ctx locals cursor).2
        rest args final inner) :
      CursorParameters p cursor ctx locals ((n,t) :: rest) (arg :: args) final inner

theorem CursorParameters.arity (h : CursorParameters p c ctx locals formals args final inner) :
    args.length = formals.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

def anchoredOrigin (ctx : Context) : PLRowSource → Option RelationIdentity
  | .statement (.query q) => cursorOrigin? ctx q
  | _ => none

/-- Repeated PostgreSQL array bounds all describe the same array
identity. Scalar declarations and decorated type spellings retain
different AST constructors. Both must refer to a visible composite. -/
def rowArrayDeclaration? (ctx : Context) (d : PLLocalDecl) : Option (List OutputColumn) := do
  guard (d.type.name.isArray && d.type.modifiers.isEmpty && (localScalarType d.type).isNone)
  let .named ns n := d.type.name.scalarBase | none
  guard ((localScalarType ⟨.named ns n,[]⟩).isNone)
  ctx.anchorRow? ns n

structure RowArrayDeclaration (ctx : Context) (seen : List Name) (d : PLLocalDecl)
    (cols : List OutputColumn) : Prop where
  resolved : rowArrayDeclaration? ctx d = some cols
  fresh : d.name ∉ seen
  valid : localNameValid d.name = true
  shape : recordShape ctx d.name cols
  uninitialized : d.initializer = none
  nullable : d.notNull = false

inductive BlockDeclarations (profile : Profile) : Context → Locals → List Name → List PLDeclaration → Context → Locals → Prop where
  | nil : BlockDeclarations profile ctx locals seen [] ctx locals
  | rowArray (decl : RowArrayDeclaration ctx seen d cols)
      (tail : BlockDeclarations profile (ctx.withRowArray d.name d.constant cols)
        (withoutScalar locals d.name) (d.name :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen (.scalar d :: ds) final remaining
  | specifiedArray (ordinary : t.setOf = false) (noCollation : coll = none)
      (decl : RowArrayDeclaration ctx seen (specifiedDecl n t c nn v) cols)
      (tail : BlockDeclarations profile (ctx.withRowArray n c cols)
        (withoutScalar locals n) (n :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen (.specified n t coll c nn v :: ds) final remaining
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
  | rowSpecified (fresh : n ∉ seen) (legal : localNameValid n = true)
      (source : ctx.anchorRow? schema table = some cols) (shape : rowScope ctx n cols = true)
      (init : RowDefault profile ctx locals cols required initial)
      (tail : BlockDeclarations profile (ctx.withFixedRow n constant required cols) (withoutScalar locals n)
        (n :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen
        (.rowSpecified n schema table none constant required initial :: ds) final remaining
  | anchoredCursor (legal : localNameValid n = true) (fresh : n ∉ seen) (unique : (formals.map Prod.fst).Nodup)
      (visible : ctx.special n = false)
      (resolved : CursorParameters profile n ctx locals formals args inner vars)
      (descriptor : DeclaredCursorSource profile inner vars source ready cols)
      (tail : BlockDeclarations profile
        (ctx.withCursorSlots n scroll cols args (anchoredOrigin ctx source) ready (sourceRowLocks source))
        (withoutScalar locals n) (n :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen (.anchoredCursor n scroll source formals :: ds) final remaining
  | constantRecord (decl : d.type.name = .named none "record" ∧ d.type.modifiers = [] ∧ d.constant = true ∧ d.notNull = false ∧ d.initializer = none)
      (fresh : d.name ∉ seen) (shape : recordShape ctx d.name [])
      (tail : BlockDeclarations profile (ctx.withConstantRow d.name []) (withoutScalar locals d.name) (d.name :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen (.scalar d :: ds) final remaining
  | recordVar (fresh : n ∉ seen) (shape : recordShape ctx n [])
      (tail : BlockDeclarations profile (ctx.withMutableRow n true []) (withoutScalar locals n) (n :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen (.recordVar n :: ds) final remaining
  | composite (type : d.type = ⟨.named schema table,[]⟩) (nominal : localScalarType d.type = none)
      (plain : !d.constant && !d.notNull && d.initializer.isNone) (fresh : d.name ∉ seen)
      (source : ctx.compositeRow? schema table = some cols) (shape : recordShape ctx d.name cols)
      (tail : BlockDeclarations profile (ctx.withMutableRow d.name false cols) (withoutScalar locals d.name) (d.name :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen (.scalar d :: ds) final remaining
  | typeRef (binding : localTypeRef profile ctx locals parts = .ok (base,inherited))
      (resolution : localCollation profile (slotDataType base) override = .ok explicit)
      (effective : entry = explicit.orElse (fun _ => inherited))
      (decl : Declarations profile ctx locals seen [typeRefDecl n base constant notNull init] inner)
      (tail : BlockDeclarations profile (ctx.afterScalar (typeRefDecl n base constant notNull init) entry) (withLocalCollation inner n entry) (n :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen (.typeRef n parts constant notNull init override :: ds) final remaining
  | scalar (head : Declarations profile ctx locals seen [d] inner)
      (tail : BlockDeclarations profile (ctx.afterScalar d) inner (d.name :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen (.scalar d :: ds) final remaining
  | cursorStatement (nameValid : localNameValid n = true) (fresh : n ∉ seen)
      (formalTypes : cursorFormals? formals = some args) (qualifier : args.isEmpty || !ctx.special n)
      (descriptor : DeclaredCursorSource profile (ctx.forCursorQuery n args) (cursorQueryLocals locals args) source ready cols)
      (tail : BlockDeclarations profile (ctx.withCursor n scroll cols args none ready (sourceRowLocks source)) (withoutScalar locals n) (n :: seen) ds final remaining) :
      BlockDeclarations profile ctx locals seen (.cursorStatement n scroll source formals :: ds) final remaining
  | cursor (nameValid : localNameValid n = true) (fresh : n ∉ seen)
      (formalTypes : cursorFormals? formals = some args) (qualifier : args.isEmpty || !ctx.special n)
      (descriptor : RowsValid profile (ctx.forCursorQuery n args) (cursorQueryLocals locals args) q cols)
      (tail : BlockDeclarations profile (ctx.withCursor n scroll cols args (cursorOrigin? ctx q) true (CursorContract.topRowLock? q)) (withoutScalar locals n) (n :: seen) ds final remaining) :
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

namespace Int4Fetch

/-- A cursor slot is already typed. A single bigint slot (for example COUNT(*))
admits PL/pgSQL assignment to a writable int4 scalar even though SQL does
not offer an implicit cast. A FETCH that finds no row writes NULL. -/
def accepts (ctx : Context) (locals : Locals) (cols : List OutputColumn) (targets : List Name) : Bool := Id.run do
  let [col] := cols | return false
  let [n] := targets | return false
  let some dst := locals.find? (·.name == n) | return false
  return !ctx.special n && !ctx.constantRows.contains n && !dst.constant && dst.type.nullable &&
    col.type.base == .int64 && dst.type.base == .int32 &&
    AssignmentContract.assignable (.column none col.name none) (some col.type) dst.type.base

/-- Value conversion occurs at FETCH. Static assignment eligibility does
not bound the actual row count or the value produced by another bigint expression. -/
def convert : Option Int → Except String (Option Int)
  | none => .ok none
  | some n => if -2147483648 ≤ n ∧ n ≤ 2147483647 then .ok (some n) else .error "22003"

theorem overflow (n : Int) : convert (some n) = .error "22003" ↔
    n < -2147483648 ∨ 2147483647 < n := by
  simp only [convert]
  split <;> simp <;> omega

end Int4Fetch

namespace BigintCapture

/-- The source descriptor is bigint. Narrowing at a PL/pgSQL assignment
uses the destination's range, independently of SQL implicit coercion. -/
inductive Width where
  | int2 | int4

def Width.base : Width → ScalarType
  | .int2 => .smallInt
  | .int4 => .int32

/-- Both a missing row and a SQL NULL supply a null datum. A non-null
datum can overflow during execution even when the assignment is typed. -/
def Width.store (w : Width) (nullable : Bool) : Option Int → Except String (Option Int)
  | none => if nullable then .ok none else .error "22004"
  | some n =>
    match w with
    | .int2 => if -32768 ≤ n ∧ n ≤ 32767 then .ok (some n) else .error "22003"
    | .int4 => Int4Fetch.convert (some n)

theorem Width.empty (w : Width) (nullable : Bool) :
    w.store nullable none = .ok none ↔ nullable = true := by
  cases nullable <;> simp [Width.store]

theorem smallOverflow (nullable : Bool) (n : Int) :
    Width.int2.store nullable (some n) = .error "22003" ↔ n < -32768 ∨ 32767 < n := by
  simp only [Width.store]
  split <;> simp <;> omega

/-- Scalar destinations have independent positional bindings. A match
against a deeper local cannot bypass a shadowing declaration. -/
structure Slot (ctx : Context) (locals : Locals) (col : OutputColumn) (n : Name) where
  dst : Local
  binding : locals.find? (·.name == n) = some dst
  scalar : ctx.special n = false
  ordinary : ctx.constantRows.contains n = false
  writable : dst.constant = false
  source : col.type.base = .int64
  width : Width
  destination : dst.type.base = width.base
  cast : AssignmentContract.assignable (.column none col.name none) (some col.type) dst.type.base = true
  miss : width.store dst.type.nullable none = .ok none

theorem Slot.nullable {ctx locals col n} (slot : Slot ctx locals col n) :
    slot.dst.type.nullable = true :=
  (slot.width.empty _).mp slot.miss

/-- Limit this extension to scalar routine bodies with a supplied relation
catalog. Aliases would require a separate check for repeated destinations. -/
def eligible (ctx : Context) : Bool :=
  !ctx.catalog.isEmpty && ctx.result.isSome && ctx.rowResult.isNone &&
    !ctx.scalarAliasSeen && ctx.argumentAliases.isEmpty

inductive Writes (ctx : Context) (locals : Locals) : List OutputColumn → List Name → Prop where
  | one (scope : eligible ctx = true) (slot : Slot ctx locals c n) :
      Writes ctx locals [c] [n]
  | two (scope : eligible ctx = true) (distinct : n ≠ m)
      (first : Slot ctx locals c n) (second : Slot ctx locals d m) :
      Writes ctx locals [c,d] [n,m]

theorem Writes.width {ctx locals cols targets} (h : Writes ctx locals cols targets) :
    cols.length = targets.length := by
  cases h <;> rfl

end BigintCapture

inductive CursorActionValid (profile : Profile) (ctx : Context) (locals : Locals) (cols : List OutputColumn) (formals : List CursorSlot := []) : PLCursorAction → Prop where
  | openCursor (empty : formals = []) : CursorActionValid profile ctx locals cols formals .openCursor
  | openWith (binding : CursorArguments profile ctx locals formals actuals) (present : actuals ≠ []) :
      CursorActionValid profile ctx locals cols formals (.openWith actuals)
  | closeCursor : CursorActionValid profile ctx locals cols formals .closeCursor
  | move (motion : MotionValid profile ctx locals m) : CursorActionValid profile ctx locals cols formals (.move m)
  | fetchFields (single : PLCursorMotion.single m = true) (motion : MotionValid profile ctx locals m)
      (writes : FieldDestinations ctx locals false targets cols) : CursorActionValid profile ctx locals cols formals (.fetchFields m targets)
  | fetch (single : PLCursorMotion.single m = true) (motion : MotionValid profile ctx locals m)
      (writes : RowTargets locals true cols targets) : CursorActionValid profile ctx locals cols formals (.fetch m targets)
  | fetchInt4 (single : PLCursorMotion.single m = true) (motion : MotionValid profile ctx locals m)
      (writes : Int4Fetch.accepts ctx locals cols targets = true) :
      CursorActionValid profile ctx locals cols formals (.fetch m targets)
  | fetchBigint (single : PLCursorMotion.single m = true) (motion : MotionValid profile ctx locals m)
      (writes : BigintCapture.Writes ctx locals cols targets) :
      CursorActionValid profile ctx locals cols formals (.fetch m targets)

/-- A procedural test uses assignment to Boolean, including the type input
function for literal operands. An embedded SQL predicate has no procedural
I/O fallback, even when it appears inside the same loop. -/
def conditionFits (procedural : Bool) (expr : Advanced.Expr) (type : ExprType) : Bool :=
  acceptsBase .bool type || (procedural && valueAssignable expr type .bool) ||
    match expr with
    | .literal (.text raw) => LiteralInput.boolean raw
    | _ => false

inductive GuardValid (procedural : Bool) (profile : Profile) (ctx : Context) (locals : Locals) : Option Advanced.Expr → Prop where
  | none : GuardValid procedural profile ctx locals none
  | some (typed : ScalarValid profile ctx locals expr type) (boolean : conditionFits procedural expr type = true) :
      GuardValid procedural profile ctx locals (some expr)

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

/-- RAISE renders a composite through its output function. A bare trigger
image has that operation at every site, even when its fields are unknown.
An ordinary RECORD needs a previously established descriptor. -/
private def wholeRecord (ctx : Context) (locals : Locals) : Advanced.Expr → Bool
  | .column none name none =>
    !locals.any (·.name == name) && (ctx.records.lookup name).any (fun fields =>
      !fields.isEmpty || ctx.triggerImages.contains name)
  | _ => false

/-- The stock JSON serializers consume an entire record, without a field
lookup. No application schema or visible alternative overload may intervene.
The resulting JSON or JSONB value can also be rendered through TEXT. -/
def formatRecord (ctx : Context) (locals : Locals) : Advanced.Expr → Bool
  | .call names [arg] | .cast (.call names [arg]) ⟨.text, []⟩ =>
    (builtinName names).any (["to_json", "to_jsonb", "row_to_json"].contains ·) &&
      !ctx.registry.any (fun reg => CallContract.hasVisibleFunctionName reg names) &&
      wholeRecord ctx locals arg
  | e => wholeRecord ctx locals e

inductive FormatArguments (profile : Profile) (ctx : Context) (locals : Locals) : List Advanced.Expr → Prop where
  | nil : FormatArguments profile ctx locals []
  | record (bound : formatRecord ctx locals e = true) (tail : FormatArguments profile ctx locals es) :
      FormatArguments profile ctx locals (e :: es)
  | rowConstructor {fields : List Advanced.Expr} (width : fields.length ≤ 1664)
      (typed : CallInputs profile ctx locals fields types)
      (tail : FormatArguments profile ctx locals es) :
      FormatArguments profile ctx locals (.row fields :: es)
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

/-- A positioned mutation has the same destination requirements as ordinary
DML. A field path must never be silently projected to its base variable. -/
inductive PositionedDestination (ctx : Context) (locals : Locals) (cols : List OutputColumn) :
    Bool → Option (Bool × List (Name × Option Name)) → Context → Prop where
  | command : PositionedDestination ctx locals cols false none ctx
  | into {targets : List (Name × Option Name)} (plain : targets.all (fun t => t.2.isNone) = true)
      (writes : DynamicTargets ctx locals (!strict) cols (targets.map Prod.fst) after) :
      PositionedDestination ctx locals cols true (some (strict,targets)) after
  | scalars {targets : List (Name × Option Name)} (plain : targets.all (fun t => t.2.isNone) = true)
      (ordinary : (targets.map Prod.fst).any ctx.special = false)
      (writes : ProjectedTargets ctx locals (!strict) cols (targets.map Prod.fst)) :
      PositionedDestination ctx locals cols true (some (strict,targets)) ctx
  | fields (writes : FieldDestinations ctx locals strict targets cols) :
      PositionedDestination ctx locals cols true (some (strict,targets)) ctx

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


/-- Each SPI command resolves independently against the same USING
types, without access to the surrounding PL variable namespace.
RETURN QUERY sends every tuple set to the declared receiver. Ordinary
EXECUTE discards intermediate results before processing its final INTO. -/
inductive BatchPrefix (profile : Profile) (ctx : Context) (types : List ExactType)
    (mode : PLDestination) : List WithBody → Prop where
  | nil : BatchPrefix profile ctx types mode []
  | cons (body : WithContract.BodyValid profile ctx.catalog (usingParameters types) [] cmd cols uses)
      (numbered : ∀ p ∈ uses, NumberedPositive p)
      (receiver : mode = .returnRows → WithContract.readable cmd = true ∧ ctx.acceptsDynamicSet cols = true)
      (rest : BatchPrefix profile ctx types mode tail) :
      BatchPrefix profile ctx types mode (cmd :: tail)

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

/-- pl_exec.c inspects CALL output expressions in declaration order after
resolution. A literal or operator is never a Param. For a bare variable
require the formal OID before deciding whether it is a constant. Other
coercions and l-values still need a separate write-back rule. -/
def procedureWriteFailure? (locals : Locals) (r : Routine) (cmd : ProcedureCall) : Option String := do
  let positions ← CallContract.namedPositions? r cmd
  let actuals := positions.zip cmd.arguments
  for (arg, i) in (RoutineContract.allArgs r).zipIdx do
    if RoutineContract.inputOnly arg then continue
    let e ← actuals.lookup i
    match e with
    | .literal _ | .decimal _ | .null | .binary .. | .concat .. => return "42601"
    | _ =>
      let n ← rowVariable? e
      let v ← locals.find? (·.name == n)
      let t ← RoutineContract.routineType arg.type
      guard (v.type.base.unmodified == t.unmodified)
      if v.constant then return "22005"
  none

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
  | .writeTree _ into next =>
      into.all (fun dest => dest.2.all (fun (n,field) =>
        (locals.find? (·.name == field.getD n)).all (fun v => v.type.base != .catalogAtom .refcursor))) &&
        stablePortalSuffix locals next
  | .positioned write _ next =>
      write.clauses.into.all (fun dest => dest.2.all (fun (n,field) =>
        (locals.find? (·.name == field.getD n)).all (fun v => v.type.base != .catalogAtom .refcursor))) &&
        stablePortalSuffix locals next
  | .qualifiedCursor _ _ (.action (.fetchFields _ dest)) next | .cursorAction _ (.fetchFields _ dest) next => dest.all (fun (n,field) =>
      (locals.find? (·.name == field.getD n)).all (fun v => v.type.base != .catalogAtom .refcursor)) && stablePortalSuffix locals next
  | .qualifiedCursor _ _ (.action (.fetch _ dest)) next | .cursorAction _ (.fetch _ dest) next => dest.all (fun n =>
      (locals.find? (·.name == n)).all (fun v => v.type.base != .catalogAtom .refcursor)) && stablePortalSuffix locals next
  | .qualifiedCursor _ _ (.action .closeCursor) next | .qualifiedCursor _ _ (.action (.move _)) next
  | .cursorAction _ .closeCursor next | .cursorAction _ (.move _) next | .skip next
  | .returnValue _ next | .returnVoid next | .returnNext _ next | .returnNextOutputs next
  | .raiseMessage _ _ _ next | .raiseStructured _ _ _ next | .assertion _ _ next | .perform _ next
  | .transfer _ _ _ next => stablePortalSuffix locals next
  | .assign n _ next => (locals.find? (·.name == n)).any (fun v => v.type.base != .catalogAtom .refcursor) && stablePortalSuffix locals next
  | .loopStmt _ _ body next | .block body next => stablePortalSuffix locals body && stablePortalSuffix locals next
  | .branch _ yes no next => stablePortalSuffix locals yes && stablePortalSuffix locals no && stablePortalSuffix locals next
  | _ => false

/-- OPEN on a bound declaration supplies the same base-table provenance as
OPEN FOR. Limit its propagation to a suffix with stable portal names. -/
def Context.afterCursorAction (ctx : Context) (locals : Locals) (name : Name)
    (decl : BoundCursor) (a : PLCursorAction) (next : PLProgram) : Context :=
  if requiresBoundOpen a && decl.origin.isSome && stablePortalSuffix locals next then
    ctx.withRefPortal name decl.scroll decl.columns decl.origin
  else ctx

/-- PostgreSQL evaluates the simple CASE subject once into a variable of its
actual result type. The cast retains this type during IN-list resolution. -/
inductive CaseSubject (p : Profile) (ctx : Context) (locals : Locals) : Option Advanced.Expr → Option Advanced.Expr → Prop where
  | searched : CaseSubject p ctx locals none none
  | simple (known : ScalarValid p ctx locals e (some type)) :
      CaseSubject p ctx locals (some e) (some (.cast e (slotDataType type.base)))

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
      (boolean : conditionFits true test type = true) (tail : CaseConditions p ctx locals subject rest) :
      CaseConditions p ctx locals subject (.whenArm terms b rest)

set_option inductive.autoPromoteIndices false in
inductive ValidProgram (profile : Profile) : Context → List (Option Name) → Locals → PLProgram → Prop where
  | done : ValidProgram profile ctx loops locals .done
  | merge (binding : MergeBinding profile ctx locals m params sql)
      (analysis : MutationContract.BodyValidIn profile ctx.catalog params [] (.merge sql) [] uses)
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
  | writeTree (projection : writeProjection? tree = some (cmd,cursor))
      (portal : WritePortal ctx cmd cursor)
      (command : MutationValid profile ctx locals cmd cols)
      (dest : PositionedDestination ctx locals cols (WithContract.readable cmd) into after)
      (rest : ValidProgram profile after loops locals next) :
      ValidProgram profile ctx loops locals (.writeTree tree into next)
  | positioned (cursor : positionedOrigin? ctx n = some origin) (target : writeOrigin? ctx write = some origin)
      (command : MutationValid profile ctx locals write.command cols)
      (dest : PositionedDestination ctx locals cols (WithContract.readable write.command) write.clauses.into after)
      (rest : ValidProgram profile after loops locals next) :
      ValidProgram profile ctx loops locals (.positioned write n next)
  | mutation (command : MutationValid profile ctx locals cmd cols)
      (dest : MutationDestination ctx locals cols (WithContract.readable cmd) into after)
      (rest : ValidProgram profile after loops locals next) : ValidProgram profile ctx loops locals (.mutation cmd into next)
  | executeSQL (command : DynamicValid profile ctx locals cmd args tuples cols)
      (dest : DynamicDestination ctx locals mode tuples cols after)
      (rest : ValidProgram profile after loops locals next) : ValidProgram profile ctx loops locals (.executeSQL cmd args mode next)
  | executeBatch (values : UsingValues profile ctx locals args types)
      (earlier : BatchPrefix profile ctx types mode (first :: middle))
      (body : WithContract.BodyValid profile ctx.catalog (usingParameters types) [] last cols uses)
      (numbered : ∀ p ∈ uses, NumberedPositive p)
      (dest : DynamicDestination ctx locals mode (WithContract.readable last) cols after)
      (rest : ValidProgram profile after loops locals next) :
      ValidProgram profile ctx loops locals (.executeSQL (.batch first middle last) args mode next)
  | forExecute (command : DynamicValid profile ctx locals cmd args true cols)
      (dest : DynamicTargets ctx locals true cols targets after)
      (inside : ValidProgram profile after (label :: loops) locals body)
      (rest : ValidProgram profile after loops locals next) :
      ValidProgram profile ctx loops locals (.forExecute label targets cmd args body next)
  | rethrow (active : ctx.canReadDiagnostics = true) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.rethrow next)
  | handled (declared : BlockDeclarations profile ctx locals [] ds innerCtx innerLocals)
      (inside : ValidProgram profile (innerCtx.protectedBody handlers) loops innerLocals body)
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
  | clearRow (fixed : ctx.mutableRows.lookup n = some false) (nullable : n ∉ ctx.requiredRows)
      (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.assign n .null next)
  | assignBoundName (visible : ctx.exposeBoundNames = true) (bound : ctx.cursors.lookup n = some decl)
      (value : ValueFits profile ctx locals ⟨.catalogAtom .refcursor,true⟩ e)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.assign n e next)
  | arrayElement (index : RowArrayIndex profile ctx locals n xs cols)
      (value : RowArrayValue profile ctx locals cols e) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.assignSubscript n none xs e next)
  | arrayField (index : RowArrayIndex profile ctx locals n xs cols)
      (field : RowArrayField profile ctx locals cols path e) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.assignPath ⟨n,.subscripts xs :: path⟩ e next)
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
      (dest : ctx.rowDestination? targets = some n) (assigned : RowAssignment ctx n cols next after)
      (rest : ValidProgram profile after loops locals next) : ValidProgram profile ctx loops locals (.selectInto values strict targets pred next)
  | intoRecord (query : RowsValid profile ctx locals q cols)
      (dest : ctx.rowDestination? targets = some n) (assigned : RowAssignment ctx n cols next after)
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
  | intoRows (query : RowsValid profile ctx locals q cols) (writes : ProjectedTargets ctx locals (!strict) cols targets)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.intoRows q strict targets next)
  | intoBigint (query : RowsValid profile ctx locals q cols) (ordinary : strict = false)
      (writes : BigintCapture.Writes ctx locals cols targets)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.intoRows q strict targets next)
  | openQuery (target : OpenTarget ctx locals n) (descriptor : RowsValid profile ctx locals q cols)
      (allowed : scrollAllowed scroll (CursorContract.topRowLock? q) = true)
      (stable : stablePortalSuffix locals next = true) (rest : ValidProgram profile (ctx.withRefPortal n scroll cols (cursorOrigin? ctx q)) loops locals next) :
      ValidProgram profile ctx loops locals (.openQuery n scroll q next)
  | qualifiedOpen (binding : ctx.blockTarget? l n = some v) (type : v.type.base = .catalogAtom .refcursor) (writable : v.constant = false)
      (source : IterationRows profile ctx locals cmd cols) (allowed : scrollAllowed scroll (sourceRowLocks cmd) = true)
      (stable : stablePortalSuffix locals next)
      (rest : ValidProgram profile (ctx.withQualifiedRef l n scroll cols) loops locals next) :
      ValidProgram profile ctx loops locals (.qualifiedCursor l n (.openFor scroll cmd) next)
  | qualifiedAction (binding : ctx.qualifiedPortal? l n = some decl)
      (opened : requiresBoundOpen a = true → (ctx.qualifiedBound.lookup (l,n)).isSome = true ∧ decl.canOpen = true)
      (action : CursorActionValid profile ctx locals decl.columns decl.formals a) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.qualifiedCursor l n (.action a) next)
  | openRows (target : OpenTarget ctx locals n) (source : IterationRows profile ctx locals cmd cols)
      (allowed : scrollAllowed scroll (sourceRowLocks cmd) = true)
      (stable : stablePortalSuffix locals next = true) (rest : ValidProgram profile (ctx.withRefPortal n scroll cols) loops locals next) :
      ValidProgram profile ctx loops locals (.openRows n scroll cmd next)
  | openExecute (target : OpenTarget ctx locals n) (query : DynamicValid profile ctx locals cmd args true cols)
      (allowed : scrollAllowed scroll (dynamicRowLocks cmd) = true)
      (stable : stablePortalSuffix locals next = true) (rest : ValidProgram profile (ctx.withRefPortal n scroll cols) loops locals next) :
      ValidProgram profile ctx loops locals (.openExecute n scroll cmd args next)
  | closeRef (binding : locals.find? (·.name == n) = some v) (type : v.type.base = .catalogAtom .refcursor)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.cursorAction n .closeCursor next)
  | moveRef (binding : locals.find? (·.name == n) = some v) (type : v.type.base = .catalogAtom .refcursor)
      (motion : MotionValid profile ctx locals m) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.cursorAction n (.move m) next)
  | cursorAction (cursor : ctx.portal? n = some decl) (ready : requiresBoundOpen a = true → decl.canOpen = true) (boundOpen : requiresBoundOpen a = true → (ctx.cursors.lookup n).isSome = true) (action : CursorActionValid profile ctx locals decl.columns decl.formals a)
      (rest : ValidProgram profile (ctx.afterCursorAction locals n decl a next) loops locals next) :
      ValidProgram profile ctx loops locals (.cursorAction n a next)
  | forCursor (cursor : ctx.cursors.lookup n = some decl) (ready : decl.canOpen = true) (binding : CursorArguments profile ctx locals decl.formals actuals) (descriptor : recordShape ctx r decl.columns)
      (inside : ValidProgram profile ({ctx with loopPortals := n :: ctx.loopPortals}.withRecord r decl.columns) (label :: loops) (withoutScalar locals r) body)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.forCursor label r n body next actuals)
  /-- A qualified loop obtains its descriptor from the declaring block.
  Opening that portal gives no positional evidence for a potentially
  different unqualified cursor of the same name in an inner scope. -/
  | forQualifiedCursor (visible : ctx.records.lookup l = none ∧ some l ∉ loops)
      (cursor : ctx.qualifiedBound.lookup (l,n) = some decl) (ready : decl.canOpen = true)
      (binding : CursorArguments profile ctx locals decl.formals actuals) (descriptor : recordShape ctx r decl.columns)
      (inside : ValidProgram profile (ctx.withRecord r decl.columns) (label :: loops) (withoutScalar locals r) body)
      (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.forQualifiedCursor label r l n body next actuals)
  | forQuery (query : RowsValid profile ctx locals q cols) (writes : ProjectedTargets ctx locals true cols targets)
      (bodyValid : ValidProgram profile ctx (label :: loops) locals body) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.forQuery label targets q body next)
  | returnQuery (element : ctx.setElement = some base) (value : ScalarValid profile ctx locals expr t)
      (matchesType : (projectedType t).base.unmodified = base)
      (guard : GuardValid false profile ctx locals condition)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.returnQuery expr condition next)
  | returnVoid (void : ctx.needsReturn = false) (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.returnVoid next)
  | returnSource (result : ctx.result = some base) (value : QueryValue profile ctx locals q t)
      (coerce : implicitCast t.base base = true) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.returnSource q next)
  | returnValue (result : ctx.result = some base) (value : ValueFits profile ctx locals ⟨base, true⟩ expr)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.returnValue expr next)
  | selectInto (nonempty : values ≠ []) (guard : GuardValid false profile ctx locals predicate)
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
  | assertion (expression : ScalarValid profile ctx locals expr type) (boolean : conditionFits true expr type = true)
      (message : MessageValid profile ctx locals detail) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.assertion expr detail next)
  | procedureCall (supplied : ctx.registry = some reg) (concrete : reg.concrete = true) (arity : cmd.arguments.length ≤ 100)
      (arguments : CallInputs profile ctx locals cmd.arguments inputs) (resolved : CallContract.Resolved reg cmd inputs r)
      (procedure : r.result = .procedure) (target : procedureWriteFailure? locals r cmd = none)
      (outputs : procedureWrites locals r cmd = true)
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
  | branch (expression : ScalarValid profile ctx locals expr type) (boolean : conditionFits true expr type = true)
      (onTrue : ValidProgram profile (ctx.branchArm expr true) loops locals yes)
      (onFalse : ValidProgram profile (ctx.branchArm expr false) loops locals no)
      (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.branch expr yes no next)
  | block (inner : ValidProgram profile ctx loops locals body) (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.block body next)

  | assign (dest : locals.find? (fun v => v.name == name) = some targetVar)
      (writable : targetVar.constant = false) (value : ValueFits profile ctx locals targetVar.type expr)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.assign name expr next)
  | declared (declarations : BlockDeclarations profile ctx locals [] ds innerCtx innerLocals)
      (inner : ValidProgram profile innerCtx loops innerLocals body) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.declared ds body next)

  | diagnosticFields (nonempty : entries ≠ []) (active : stacked = true → ctx.canReadDiagnostics = true)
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
  | diagnostics (nonempty : entries ≠ []) (active : stacked = true → ctx.canReadDiagnostics = true)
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
  | loopStmt (guard : GuardValid true profile ctx locals condition)
      (inside : ValidProgram profile ctx (label :: loops) locals body) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.loopStmt label condition body next)
  | namedBlock (free : ctx.blockNameFree loops name = true)
      (decls : BlockDeclarations profile (ctx.startNamed name) locals [] ds inner vars)
      (inside : ValidProgram profile inner.endDecls loops vars body) (rest : ValidProgram profile ctx loops locals next) :
      ValidProgram profile ctx loops locals (.namedBlock name ds body next)
  | exitBlock (existsLabel : ctx.blockLabels.contains label = true) (guard : GuardValid true profile ctx locals condition)
      (rest : ValidProgram profile ctx loops locals next) : ValidProgram profile ctx loops locals (.transfer false (some label) condition next)
  | transfer (binding : loopTarget? loops target = some depth) (guard : GuardValid true profile ctx locals condition)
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

/-- A possible path to normal completion is insufficient to diagnose 2F005.
This fragment contains no transfers, conditions, exceptions, accesses or
potentially failing operations. Restrict arithmetic to in-range int4 sums. -/
private def totalPerform : Advanced.Expr → Bool
  | .literal (.int n) => n ≤ 2147483647
  | .literal (.bool _) | .null => true
  | .binary .add (.literal (.int a)) (.literal (.int b)) => a + b ≤ 2147483647
  | _ => false

def directFallthrough : (body : PLProgram) → Option (PLift (FallsThrough body))
  | .done => some ⟨.done⟩
  | .skip next => do return ⟨.skip (← directFallthrough next).down⟩
  | .perform e next => do
    guard (totalPerform e)
    return ⟨.perform (← directFallthrough next).down⟩
  | _ => none

/-- On entry the automatic FOUND datum is false. Reach an initial test
only through declarations without initializers, shadowing or NOT NULL
constraints. After taking the false branch both its body and the suffix
must complete directly. A preceding PERFORM, SELECT or other statement
which can change FOUND disqualifies this rule. -/
private def keepsEntryFound : PLDeclaration → Bool
  | .recordVar n | .rowType n .. | .specified n _ _ false false none
  | .typeRef n _ false false none _ => n != "found"
  | .scalar d => d.name != "found" && !d.constant && !d.notNull && d.initializer.isNone
  | _ => false

def initialFoundFallthrough : (body : PLProgram) → Option (PLift (FallsThrough body))
  | .declared ds cmd .done => do
    guard (ds.all keepsEntryFound)
    return ⟨.declared (← initialFoundFallthrough cmd).down (.normal .done)⟩
  | .block cmd .done => do
    return ⟨.block (← initialFoundFallthrough cmd).down (.normal .done)⟩
  | .skip cmd => do return ⟨.skip (← initialFoundFallthrough cmd).down⟩
  | .branch (.column none "found" none) _ no next => do
    return ⟨.branchNo (← directFallthrough no).down (.normal (← directFallthrough next).down)⟩
  | _ => none

/-- A closed first command can force a particular handler to run. For a
scalar result, a normally completing arm followed by a normally completing
suffix witnesses the missing RETURN. Neither an arbitrary reachable arm
nor a division with unknown operands establishes that error. -/
private def firstProtectedState : PLProgram → Option String
  | .rethrow _ => some "0Z002"
  | .perform (.binary .div (.literal (.int n)) (.literal (.int 0))) _
  | .returnValue (.binary .div (.literal (.int n)) (.literal (.int 0))) _ =>
    if n ≤ 2147483647 then some "22012" else none
  | _ => none

/-- The abstract flow relation permits an arbitrary exception. At a
closed, forced fault, only the first matching handler can continue. -/
inductive SelectedExit : PLProgram → Prop where
  | handled (forced : firstProtectedState cmd = some state)
      (selected : Selects state handlers arm)
      (returns : ¬ FallsThrough arm) : SelectedExit (.handled [] cmd handlers next)

def selectedExit? : (b : PLProgram) → Option (PLift (SelectedExit b))
  | .handled [] cmd handlers _ => do
    match forced : firstProtectedState cmd with
    | none => none
    | some state =>
      let pick ← Initial.choose state handlers
      if done : alwaysReturns pick.action then
        return ⟨.handled forced pick.selected (fun path => by simp [path.noReturn] at done)⟩
      none
  | _ => none

def caughtFallthrough : (body : PLProgram) → Option (PLift (FallsThrough body))
  | .handled [] cmd handlers next => do
    let state ← firstProtectedState cmd
    if valid : validState state then
      let pick ← Initial.choose state handlers
      return ⟨.caught valid pick.selected (← directFallthrough pick.action).down
        (.normal (← directFallthrough next).down)⟩
    none
  | _ => none

/-- The error slot starts empty on entry. Stop at any operation whose
effect or control flow is unknown. No diagnostic follows from a possible
path alone. In particular a nested handler may intercept 0Z002. -/
def needsActiveError (locals : Locals) : PLProgram → Bool
  | .rethrow _ => true
  | .diagnostics true entries _ =>
    !entries.isEmpty && entries.all (diagnosticAssignment locals true)
  | .skip next => needsActiveError locals next
  | .perform e next => totalPerform e && needsActiveError locals next
  | .declared ds cmd _ =>
    let scope := ds.foldlM (fun ls d => do
      let .scalar decl := d | none
      guard (decl.initializer.isNone && !decl.notNull && !decl.constant)
      return bindLocal ls decl (← localScalarType decl.type)) locals
    scope.any (fun ls => needsActiveError ls cmd)
  | .handled [] cmd handlers _ =>
    (Initial.choose "0Z002" handlers).isNone && needsActiveError locals cmd
  | .block cmd next =>
    needsActiveError locals cmd || ((directFallthrough cmd).isSome && needsActiveError locals next)
  | .branch (.literal (.bool true)) yes _ next =>
    needsActiveError locals yes || ((directFallthrough yes).isSome && needsActiveError locals next)
  | .branch (.literal (.bool false)) _ no next | .branch .null _ no next =>
    needsActiveError locals no || ((directFallthrough no).isSome && needsActiveError locals next)
  | _ => false

abbrev Compiled (profile : Profile) (ctx : Context) (locals : Locals) (body : PLProgram) :=
  ValidProgram profile (ctx.entryContext body) [] locals body.core

/-- A closed sequence of singleton int4 projections into plain,
initially nullable integer variables. No filters, exceptions, set-returning
expressions or variable initializers can preempt the width check. -/
def singletonMismatch : PLProgram → Bool
  | .declared ds cmd .done =>
    ds.all (fun | .scalar ⟨_,⟨.int,[]⟩,false,false,none⟩ => true | _ => false) && singletonMismatch cmd
  | .selectInto values _ names none next =>
    values.all (fun | .literal (.int n) => n ≤ 2147483647 | _ => false) &&
      (values.length != names.length || singletonMismatch next)
  | _ => false

structure StrictWidthFailure (profile : Profile) (ctx : Context) (locals : Locals) (body : PLProgram) : Prop where
  policy : ctx.strictMultiAssignment = true
  closed : (locals == initialLocals) = true
  mismatch : singletonMismatch body = true
  ordinary : Compiled profile {ctx with strictMultiAssignment := false} locals body

abbrev ValidIn (profile : Profile) (locals : Locals) (body : PLProgram) := ValidProgram profile {} [] locals body

abbrev Valid (profile : Profile) (body : PLProgram) := ValidIn profile initialLocals body

structure Certificate (profile : Profile) (body : PLProgram) (catalog : Catalog := []) (caller : Caller := {}) : Prop where
  environment : WellFormedEnvironment catalog []
  collations : CollationEnvironment profile catalog
  supported : SupportedEnvironment catalog []
  valid : Compiled profile (caller.anonymous catalog) initialLocals body

end SQLean.PLpgSQL
