import SQLean.TypeModifierContract.Checker
import SQLean.SchemaElementContract.Checker
import SQLean.UtilityAccess
import SQLean.AdvancedParser
import SQLean.AssertionContract
import SQLean.PostgresGrammar
import SQLean.PostgresGrammar.ReductionErrors
import SQLean.PostgresScript.PLDefinition
import SQLean.SelectContract.Checker
import SQLean.MutationContract.Checker
import SQLean.MutationTreeContract.Checker
import SQLean.CatalogStatementContract.Checker
import SQLean.CatalogStatementContract.Rows
import SQLean.DDLContract.Checker
import SQLean.TransactionControl.Checker
import SQLean.CursorContract.Session
import SQLean.CursorContract.ScanJson
import SQLean.IndexContract.Checker
import SQLean.IndexDefinitionContract.Checker
import SQLean.CallContract.Checker
import SQLean.SchemaContract.Checker
import SQLean.TruncateContract.Checker
import SQLean.UtilityContract
import SQLean.TransactionContract
import SQLean.TwoPhaseContract
import SQLean.ExplainContract
import SQLean.ExplainContract.CommandChecker
import SQLean.PLpgSQL.Checker
import SQLean.RoutineContract.Checker
import SQLean.PreparedContract.Report
import SQLean.RoutineContract.SQLFilteredRows
import SQLean.RoutineContract.SQLRowConstructor
import SQLean.ViewDefinitionContract.Checker
import SQLean.SelectIntoContract.Checker
import SQLean.WithContract.Nominal
import SQLean.BackendEffectContract.Checker
import SQLean.PgCatalogContract.Checker
import SQLean.SystemViewContract.Checker
import SQLean.ScopedWithContract.Checker
import SQLean.IndexInferenceContract.Checker
import SQLean.CTERowsContract.Checker
import SQLean.NestedAggregateContract.Checker
import SQLean.AggregateContract.Checker
import SQLean.WindowContract.Checker
import SQLean.NominalContract.Checker
import SQLean.TriggerContract.Checker
import SQLean.SecurityLabelContract.Checker
import SQLean.RuleContract.Checker
import SQLean.RelationSettingsContract.Checker
import SQLean.RenameContract.Checker
import SQLean.RoutineDropContract.Checker
import SQLean.ObjectDropContract.Checker
import SQLean.ObjectDropContract.EffectJson
import SQLean.CatalogObjectContract.Checker
import SQLean.SchemaMoveContract.Checker
import SQLean.ObjectOwnerContract.Checker
import SQLean.HandlerContract.Checker
import SQLean.TextSearchContract.Checker
import SQLean.CopyContract.Checker
import SQLean.RelationAlterContract.Checker
import SQLean.RelationAlterContract.ConstraintRename
import SQLean.RelationAlterContract.OwnedIndex
import SQLean.WrittenDomainContract.Checker
import SQLean.TypeDefinitionContract.Checker
import SQLean.BaseTypeContract.Checker
import SQLean.CollationDefinitionContract.Checker
import SQLean.SearchDefinitionContract.Checker
import SQLean.StructuredTypeContract.Checker
import SQLean.CallableDefinitionContract.Checker
import SQLean.MaterializationContract.Checker
import SQLean.ConversionContract.Checker
import SQLean.ExtensionContract.Checker
import SQLean.TablespaceContract.Checker
import SQLean.CommentContract.Checker
import SQLean.DefaultPrivilegeContract.CreationChecker
import SQLean.SequenceContract.Checker
import SQLean.SequenceContract.Creation
import SQLean.DatabaseContract.Checker
import SQLean.SystemConfigContract.Checker
import SQLean.DDLContract.TableStorage
import SQLean.StatisticsContract.Checker
import SQLean.RowPolicyContract.Checker
import SQLean.EventTriggerContract.Checker
import SQLean.ReplicationContract.Checker
import SQLean.OperatorObjectContract.Checker
import SQLean.OpFamilyContract.Checker
import SQLean.OperatorFamilyDefinitionContract.Checker
import SQLean.ForeignTableContract.Checker
import SQLean.ForeignContract.Checker
import SQLean.MaintenanceContract.Indexes
import SQLean.CollationVersionContract.Checker
import SQLean.LibraryLoadContract.Checker
import SQLean.LanguageRoutineContract.Checker
import SQLean.RoutinePropertyContract.Checker
import SQLean.AlterObjectContract.Checker
import SQLean.OwnershipContract.Checker
import SQLean.PrivilegeContract.Checker
import SQLean.ExtendedPrivilegeContract.Checker
import SQLean.RoleContract.Checker
import SQLean.EnumContract.Checker

/-! Public parse-and-certify API for PostgreSQL statements. The returned type
selects the independent contract for the actual AST constructor. In particular,
a table DDL certificate contains the successor catalog and a transaction
certificate contains its effective successor state and command tag. -/
namespace SQLean.StatementContract
open Advanced SelectContract

/-- These PostgreSQL grammar reductions finish before catalog and parameter lookup. -/
private def directDefinitionError : Advanced.Statement → Option String
  | .relationAlteration c => ConstraintActions.relation c
  | .writtenDomain c => ConstraintActions.domain c
  | .databaseDDL c => DatabaseContract.actionError c
  | .roleDDL c => RoleContract.roleAction c
  | .schemaMove c => SchemaMoveContract.actionError c
  | .catalogObject c => CatalogObjectContract.actionError c
  | .foreignTable c => ForeignTableContract.actionError c
  | .createTrigger c => TriggerContract.actionError c
  | .schemaElements cmd es => SchemaElementContract.actionError cmd es
  | .objectRename c => RenameContract.actionError c
  | .routineRemoval c => if RoutineDropContract.malformedName c then some "42601" else none
  | .conversionDDL c => if ConversionContract.malformedRoutine c then some "42601" else none
  | .replicationDDL c => if ReplicationContract.invalidObjectList c then some "42601" else none
  | stmt => DDLContract.actionError stmt

/-- SQL-standard routine children are raw statements in the enclosing
grammar. Quoted function text is instead parsed by the language validator. -/
def rawDefinitionError : Advanced.Statement → Option String
  | .atomicRoutine _ steps => steps.findSome? fun
    | .command (.createAssertion a) => some (AssertionContract.action a).sqlstate
    | .command stmt => directDefinitionError stmt
    | .returnValue _ => none
  | .routine r =>
    match r.body with
    | .atomicCommands commands _ => commands.findSome? fun
      | .replication c => directDefinitionError (.replicationDDL c)
      | .role c => directDefinitionError (.roleDDL c)
      | .createTable c => directDefinitionError (.createTable c)
      | .alterTable name actions => directDefinitionError (.alterTable name actions)
      | _ => none
    | _ => none
  | stmt => directDefinitionError stmt

structure Context where
  profile : Profile := .basicV37
  catalog : Catalog := []
  parameters : SelectContract.ParameterEnv := []
  views : ViewContract.Catalog := []
  viewDefinitions : Option ViewDefinitionContract.State := none
  transactionControl : Option TransactionControlContract.State := none
  cursorState : Option CursorContract.State := none
  cursorPortals : Option CursorContract.Portals.Inventory := none
  indexState : Option IndexContract.State := none
  indexLayout : Option IndexDefinitionContract.Layout := none
  routineRegistry : Option CallContract.Registry := none
  routineCreation : Option CallContract.CreationContext := none
  systemConfig : Option SystemConfigContract.State := none
  tableNamespace : Option TableNamespace.State := none
  tableStorage : Option DDLContract.TableStorage.State := none
  statisticsState : Option StatisticsContract.State := none
  rowPolicies : Option RowPolicyContract.Registry := none
  compositeTypes : Option CompositeContract.Registry := none
  eventTriggers : Option EventTriggerContract.State := none
  replicationState : Option ReplicationContract.State := none
  operatorObjectState : Option OperatorObjectContract.State := none
  operatorFamilyDefinitionState : Option OperatorFamilyDefinitionContract.State := none
  operatorFamilyState : Option OpFamilyContract.State := none
  foreignTableState : Option ForeignTableContract.State := none
  triggerInvocation : Option RoutineContract.TriggerSite := none
  foreignState : Option ForeignContract.State := none
  maintenanceIndexes : Option MaintenanceContract.Indexes.Registry := none
  collationVersions : Option CollationVersionContract.State := none
  languageRoutines : Option LanguageRoutineContract.State := none
  libraryLoad : Option LibraryLoadContract.State := none
  routineProperties : Option RoutinePropertyContract.State := none
  alterObjects : Option AlterObjectContract.State := none
  ownership : Option OwnershipContract.State := none
  privileges : Option PrivilegeContract.State := none
  roleCatalog : Option RoleContract.Catalog := none
  databaseMove : Option DatabaseContract.MoveSite := none
  triggerState : Option TriggerContract.State := none
  securityLabelState : Option SecurityLabelContract.State := none
  ruleState : Option RuleContract.State := none
  relationSettings : Option RelationSettingsContract.State := none
  renameState : Option RenameContract.State := none
  objectDropState : Option ObjectDropContract.State := none
  routineDropState : Option RoutineDropContract.State := none
  extendedPrivileges : Option ExtendedPrivilegeContract.State := none
  catalogObjects : Option CatalogObjectContract.State := none
  schemaMoves : Option SchemaMoveContract.State := none
  plpgsqlHeaps : List PLpgSQL.HeapRelation := []
  plpgsqlCompositeTypes : Catalog := []
  plpgsqlExpectedRecord : Option (List OutputColumn) := none
  plpgsqlStrictMultiAssignment : Bool := false
  plpgsqlArrayInvocation : Option PLpgSQL.ArrayInvocation := none
  routineInvocationTypes : Option (List SelectContract.ScalarType) := none
  routineEnumType : Option DataType := none
  objectOwners : Option ObjectOwnerContract.State := none
  handlerState : Option HandlerContract.State := none
  textSearchState : Option TextSearchContract.State := none
  copyState : Option CopyContract.State := none
  callableDefinitionState : Option CallableDefinitionContract.State := none
  collationDefinitionState : Option CollationDefinitionContract.State := none
  searchDefinitionState : Option SearchDefinitionContract.State := none
  structuredTypeState : Option StructuredTypeContract.State := none
  baseTypeState : Option BaseTypeContract.State := none
  relationAlterState : Option RelationAlterContract.State := none
  domainState : Option WrittenDomainContract.State := none
  typeDefinitionState : Option TypeDefinitionContract.State := none
  materializationState : Option MaterializationContract.State := none
  executeIntoSite : Option PreparedMaterialization.Site := none
  conversionState : Option ConversionContract.State := none
  extensionState : Option ExtensionContract.State := none
  tablespaceState : Option TablespaceContract.State := none
  commentState : Option CommentContract.State := none
  defaultPrivilegeState : Option DefaultPrivilegeContract.Registry := none
  sequenceState : Option SequenceContract.Inventory := none
  schemaEnvironment : Option SchemaContract.Context := none
  typeCatalog : Option NominalContract.Snapshot := none
  indexInferenceState : Option IndexInferenceContract.State := none
  systemViews : Option SystemViewContract.Registry := none
  pgSystemCatalog : Option PgCatalogContract.Registry := none
  gucState : GucContract.State := {}
  sessionSettings : Option SessionGucContract.State := none
  prepared : PreparedContract.Registry := []
  twoPhaseSite : Option TwoPhaseContract.Site := none
  transactionDefaults : TransactionContract.Characteristics := {}
  transactionState : TransactionContract.State := .idle

/-- These additional table-based rules require the stock search path.
A supplied routine can win overload resolution even against a built-in. -/
def Context.stockTableLookup (ctx : Context) : Bool :=
  ctx.profile == .basicV37 && ctx.languageRoutines.isNone && ctx.routineCreation.isNone &&
  ctx.tableNamespace.isNone && ctx.typeCatalog.isNone && ctx.plpgsqlCompositeTypes.isEmpty &&
  ctx.operatorObjectState.isNone && ctx.callableDefinitionState.isNone && ctx.conversionState.isNone &&
  ctx.routineRegistry.all (fun r => r.searchPath == ["public"] && r.definitions.isEmpty)

def Context.explainInputs (c : Context) : ExplainContract.Inputs :=
  ⟨c.profile,c.catalog,c.parameters,c.prepared,c.materializationState,c.executeIntoSite⟩

inductive QueryEvidence (ctx : Context) (q : Advanced.Query) where
  | typeModifiers (proof : TypeModifierContract.QueryCertificate ctx.profile ctx.catalog ctx.parameters ctx.typeCatalog q)
  | ordinary (proof : SelectContract.Certificate ctx.profile ctx.catalog ctx.parameters q)
  | rows (registered : ctx.typeCatalog = some s)
      (proof : CatalogStatementContract.Rows.Certificate ctx.profile s ctx.catalog ctx.parameters q)
  | cataloged (registered : ctx.typeCatalog = some s)
      (proof : CatalogStatementContract.Certificate ctx.profile s ctx.catalog ctx.parameters (.query q))
  | backendVoid (proof : BackendEffectContract.Certificate ctx.profile ctx.parameters q)
  | pgSystem (registered : ctx.pgSystemCatalog = some r)
      (proof : PgCatalogContract.Certificate ctx.profile r ctx.catalog ctx.parameters q)
  | systemView (registered : ctx.systemViews = some r) (proof : SystemViewContract.Certificate ctx.profile r ctx.parameters q)
  | projectSet (proof : SetReturningContract.Certificate ctx.profile ctx.catalog ctx.parameters q)
  | correlated (proof : CorrelatedContract.Certificate ctx.profile ctx.catalog ctx.parameters q)
  | cteRows (proof : CTERowsContract.Certificate ctx.profile ctx.catalog ctx.parameters ctx.typeCatalog q)
  | systemCteRows (registered : ctx.pgSystemCatalog = some registry)
      (visible : PgCatalogContract.compatible registry ctx.catalog = true)
      (proof : CTERowsContract.Certificate ctx.profile registry.catalog ctx.parameters none q)
  | nestedAggregate (proof : NestedAggregateContract.Certificate ctx.profile ctx.catalog ctx.parameters q)
  | aggregate (proof : AggregateContract.Certificate ctx.profile ctx.catalog ctx.parameters q)
  | window (proof : WindowContract.Certificate ctx.profile ctx.catalog ctx.parameters q)
  | nominal (registered : ctx.typeCatalog = some snapshot)
      (proof : NominalContract.Certificate snapshot ctx.parameters q)

private def analyzeQuery (ctx : Context) (q : Advanced.Query) (fuel : Nat) :
    Except Failure (QueryEvidence ctx q) := do
  if TypeModifierContract.appliesQuery q then
    return .typeModifiers (← TypeModifierContract.checkQuery ctx.profile ctx.catalog ctx.parameters ctx.typeCatalog q fuel)
  if BackendEffectContract.handles q then
    return .backendVoid (← BackendEffectContract.check fuel ctx.profile ctx.parameters q)
  if PgCatalogContract.handles [] q &&
      ctx.pgSystemCatalog.any (fun r => !PgCatalogContract.compatible r ctx.catalog) then
    throw (unsupported "catalog_visibility" "Application and stock relation visibility declarations conflict")
  if PgCatalogContract.handles ctx.catalog q then
    match eq : ctx.pgSystemCatalog with
    | some r =>
      match PgCatalogContract.check ctx.profile r ctx.catalog ctx.parameters q fuel with
      | .ok c => return .pgSystem eq c
      | .error f =>
        if visible : PgCatalogContract.compatible r ctx.catalog = true then
          if let .ok c := CTERowsContract.check ctx.profile r.catalog ctx.parameters none q fuel then return .systemCteRows eq visible c
        throw f
    | none => throw (unsupported "system_catalog_snapshot" "Supply the effective PostgreSQL system catalog snapshot")
  if SystemViewContract.handles q then
    if SystemViewContract.conflicts ctx.catalog then
      throw (unsupported "system_view_snapshot" "Application tables overlap the system view registry")
    match eq : ctx.systemViews with
    | some r => return .systemView eq (← SystemViewContract.check ctx.profile r ctx.parameters q fuel)
    | none => throw (unsupported "system_view_snapshot" "Supply a registered system view catalog")
  if SetReturningContract.handles q then
    return .projectSet (← SetReturningContract.check fuel ctx.profile ctx.catalog ctx.parameters q)
  if CatalogStatementContract.Rows.handles ctx.catalog q then
    match eq : ctx.typeCatalog with
    | some s => return .rows eq (← CatalogStatementContract.Rows.check ctx.profile s ctx.catalog ctx.parameters q fuel)
    | none => pure ()
  if AggregateContract.handles q then
    match AggregateContract.check ctx.profile ctx.catalog ctx.parameters q fuel with
    | .ok c => return .aggregate c
    | .error f =>
      if let .ok c := NestedAggregateContract.check ctx.profile ctx.catalog ctx.parameters q fuel then return .nestedAggregate c
      throw f
  if WindowContract.handles q then
    return .window (← WindowContract.check ctx.profile ctx.catalog ctx.parameters q fuel)
  if NominalContract.appliesIn ctx.typeCatalog q then
    match h : ctx.typeCatalog with
    | some s => return .nominal h (← NominalContract.check s ctx.parameters q fuel)
    | none => throw (unsupported "type_catalog_missing" "Named casts require a declared type catalog")
  match h : ctx.typeCatalog with
  | some s =>
    if CatalogStatementContract.applies ctx.catalog ctx.parameters then
      match CatalogStatementContract.check ctx.profile s ctx.catalog ctx.parameters (.query q) fuel with
      | .ok c => return .cataloged h c
      | .error f =>
        if let .ok c := CTERowsContract.check ctx.profile ctx.catalog ctx.parameters ctx.typeCatalog q fuel then return .cteRows c
        throw f
  | none => pure ()
  match SelectContract.checkQuery ctx.profile ctx.catalog ctx.parameters q fuel with
  | .ok cert => return .ordinary cert
  | .error (.unsupported d) =>
    if ["aggregate","group_by"].contains d.code then
      if let .ok c := NestedAggregateContract.check ctx.profile ctx.catalog ctx.parameters q fuel then return .nestedAggregate c
    if CorrelatedContract.handles q && d.code == "subquery_correlation" then
      return .correlated (← CorrelatedContract.check ctx.profile ctx.catalog ctx.parameters q fuel)
    throw (.unsupported d)
  | .error f => throw f

inductive TableCreationEvidence (ctx : Context) (cmd : CreateTable) where
  | typeModifiers (names : ctx.tableNamespace = none) (storage : ctx.tableStorage = none)
      (proof : TypeModifierContract.TableCertificate ctx.profile ctx.catalog ctx.parameters ctx.typeCatalog cmd)
  | ordinary (omitted : ctx.tableStorage = none)
      (proof : DDLContract.SchemaCreate.Evidence ctx.profile ctx.catalog ctx.parameters cmd ctx.tableNamespace)
  | stored (registered : ctx.tableNamespace = some s) (physical : ctx.tableStorage = some st)
      (proof : DDLContract.TableStorage.Certificate ctx.profile ctx.catalog ctx.parameters s st cmd)

private def analyzeTableCreation (ctx : Context) (cmd : CreateTable) (fuel : Nat) : Except Failure (TableCreationEvidence ctx cmd) := do
  if TypeModifierContract.appliesTable cmd then
    match hn : ctx.tableNamespace,hs : ctx.tableStorage with
    | none,none => return .typeModifiers hn hs (← TypeModifierContract.checkTable ctx.profile ctx.catalog ctx.parameters ctx.typeCatalog cmd fuel)
    | _,_ => throw (unsupported "type_modifier_namespace" "The registered creation namespace requires a combined modifier and storage transition")
  match h : ctx.tableStorage with
  | none => return .ordinary h (← DDLContract.SchemaCreate.checkIn ctx.profile ctx.catalog ctx.parameters cmd fuel ctx.tableNamespace)
  | some st =>
    match ns : ctx.tableNamespace with
    | none => throw (unsupported "ddl.table_namespace" "The table storage profile requires the creation namespace snapshot")
    | some s => return .stored ns h (← DDLContract.TableStorage.check ctx.profile ctx.catalog ctx.parameters s st cmd)

inductive WithEvidence (ctx : Context) (cmd : WithStatement) where
  | ordinary (proof : WithContract.Evidence ctx.profile ctx.catalog ctx.parameters ctx.typeCatalog cmd)
  | scoped (nominal : ctx.typeCatalog = some s) (indexes : ctx.indexInferenceState = some st)
      (proof : ScopedWithContract.Certificate ctx.profile s ctx.catalog ctx.parameters st cmd)

private def analyzeWith (ctx : Context) (cmd : WithStatement) (fuel : Nat) : Except Failure (WithEvidence ctx cmd) := do
  match WithContract.checkRegistered ctx.profile ctx.catalog ctx.parameters ctx.typeCatalog cmd fuel with
  | .ok c => return .ordinary c
  | .error f =>
    match h : ctx.typeCatalog, hi : ctx.indexInferenceState with
    | some s,some st =>
      if let .ok c := ScopedWithContract.check ctx.profile s ctx.catalog ctx.parameters st cmd fuel then return .scoped h hi c
      throw f
    | _,_ => throw f

inductive MutationEvidence (ctx : Context) (cmd : Advanced.Statement) where
  | partialIndex (registered : ctx.typeCatalog = some s) (indexes : ctx.indexInferenceState = some state)
      (proof : IndexInferenceContract.Certificate ctx.profile s ctx.catalog ctx.parameters state cmd)
  | ordinary (proof : MutationContract.Certificate ctx.profile ctx.catalog ctx.parameters cmd)
  | nominal (registered : ctx.typeCatalog = some s)
      (proof : WithContract.Nominal.Standalone ctx.profile s ctx.catalog ctx.parameters cmd)
  | cataloged (registered : ctx.typeCatalog = some s)
      (proof : CatalogStatementContract.Certificate ctx.profile s ctx.catalog ctx.parameters cmd)

private def analyzeMutation (ctx : Context) (cmd : Advanced.Statement) (fuel : Nat) :
    Except Failure (MutationEvidence ctx cmd) := do
  match h : ctx.typeCatalog with
  | some s =>
    if idx : ctx.indexInferenceState.isSome then
      let indexes := ctx.indexInferenceState.get idx
      if let .ok cert := IndexInferenceContract.check ctx.profile s ctx.catalog ctx.parameters indexes cmd then
        return .partialIndex h (Option.eq_some_of_isSome idx) cert
    if WithContract.Nominal.handlesStandalone ctx.catalog cmd then
      if let .ok cert := WithContract.Nominal.checkStandalone ctx.profile s ctx.catalog ctx.parameters cmd fuel then
        return .nominal h cert
    if CatalogStatementContract.applies ctx.catalog ctx.parameters then
      return .cataloged h (← CatalogStatementContract.check ctx.profile s ctx.catalog ctx.parameters cmd fuel)
  | none => pure ()
  return .ordinary (← MutationContract.check ctx.profile ctx.catalog ctx.parameters cmd fuel)

def Context.plCaller (ctx : Context) : PLpgSQL.Caller :=
  {privileges := ctx.privileges, registry := ctx.routineRegistry, atomic := ctx.transactionState != .idle, catalogObjects := ctx.catalogObjects,
   enumInvocation := ctx.typeCatalog.bind fun s => ctx.routineEnumType.map fun t => (s,t)
   routineInvocationTypes := ctx.routineInvocationTypes, arrayInvocation := ctx.plpgsqlArrayInvocation, compositeTypes := ctx.plpgsqlCompositeTypes, expectedRecord := ctx.plpgsqlExpectedRecord,
   strictMultiAssignment := ctx.plpgsqlStrictMultiAssignment, settings := ctx.sessionSettings, heaps := ctx.plpgsqlHeaps,
   materialization := ctx.materializationState, placement := ctx.executeIntoSite, indexes := ctx.indexState, foreign := ctx.foreignState, foreignTables := ctx.foreignTableState, extensions := ctx.extensionState, callables := ctx.callableDefinitionState, routineCreation := ctx.routineCreation,
   tableNamespace := ctx.tableNamespace, views := ctx.viewDefinitions}

inductive RoutineBodyEvidence (ctx : Context) (r : Advanced.Routine) where
  | constructed (generic : ctx.triggerInvocation = none) (stock : ctx.stockTableLookup = true)
      (projection : RoutineContract.SQLRowConstructor.Certificate ctx.catalog r)
      (fits : RoutineContract.SQLRowConstructor.Fits projection.plan.mode projection.sources
        (projection.row.columns.map (·.type.base)))
  | field (generic : ctx.triggerInvocation = none) (stock : ctx.stockTableLookup = true)
      (projection : RoutineContract.SQLFilteredRows.DirectProjection ctx.catalog r)
      (assignable : projection.projected.accepted = true)
  | ordinary (generic : ctx.triggerInvocation = none) (proof : RoutineContract.Certificate ctx.profile ctx.catalog r ctx.plCaller)
  | trigger (invocation : ctx.triggerInvocation = some site) (proof : RoutineContract.TriggerCertificate ctx.profile ctx.catalog r site ctx.plCaller)

inductive RoutineEvidence (ctx : Context) : Advanced.Routine → Type where
  | body (externalCreation : ctx.routineCreation = none) (proof : RoutineBodyEvidence ctx r) : RoutineEvidence ctx r
  | installed (context : ctx.routineCreation = some setup) (registry : ctx.routineRegistry = some reg)
      (proof : CallContract.InstallCertificate ctx.profile ctx.catalog setup reg r ctx.plCaller.atomic)
      (invocation : ∀ site, ctx.triggerInvocation = some site → Nonempty (RoutineContract.TriggerCertificate ctx.profile ctx.catalog r site ctx.plCaller)) : RoutineEvidence ctx r

  | anchored (resolution : RoutineContract.resolveSignature ctx.catalog r = .ok effective)
      (valid : RoutineEvidence ctx effective) : RoutineEvidence ctx r

/-- A catalog-backed PL validator certificate establishes the declaration
independently of the invocation-specific body and installation profiles.
Only a judgment indexed by the original CREATE can carry its pg_proc row. -/
inductive RoutineCertification (ctx : Context) (r : Advanced.Routine) : Option String → Type where
  | builtin (access : LanguageRoutineContract.BuiltinAccess r ctx.languageRoutines)
      (profile : (r.body matches .plpgsql _) = false ∨
        ctx.languageRoutines = none ∧ ctx.routineCreation.isSome = true)
      (proof : RoutineEvidence ctx r) : RoutineCertification ctx r spelling
  | registeredPL (registration : PostgresScript.PLDefinition.RegisteredPL source r ctx.languageRoutines) :
      RoutineCertification ctx r (some source)

private def analyzeEffectiveRoutine (ctx : Context) (r : Advanced.Routine) (fuel : Nat) : Except Failure (RoutineEvidence ctx r) := do
  unless ctx.parameters.isEmpty do
    throw (unsupported "routine_parameter_environment" "Routine arguments are declared by the routine signature")
  match h : ctx.routineCreation with
  | none =>
    match call : ctx.triggerInvocation with
    | none =>
      match RoutineContract.check ctx.profile ctx.catalog r fuel ctx.plCaller with
      | .ok cert => return .body h (.ordinary call cert.down)
      | .error (.unsupported issue) =>
        if issue.code == "routine_signature" && fuel == 1024 then
          if stock : ctx.stockTableLookup then
            if let some projection := RoutineContract.SQLFilteredRows.direct? ctx.catalog r then
              if accepted : projection.projected.accepted then
                return .body h (.field call stock projection accepted)
              throw (invalid "postgresql.42P13" "The field cannot be assigned to the SQL result type")
        if ["routine_composite_descriptor","cast_type"].contains issue.code && fuel == 1024 then
          if stock : ctx.stockTableLookup then
            if let some projection := RoutineContract.SQLRowConstructor.check? ctx.catalog r then
              match fit : projection.issue with
              | none => return .body h (.constructed call stock projection
                  (RoutineContract.SQLRowConstructor.failure_none_iff.mp fit))
              | some (_,problem) => throw (invalid "postgresql.42846" problem.message)
        throw (.unsupported issue)
      | .error issue => throw issue
    | some site => return .body h (.trigger call (← RoutineContract.checkTrigger ctx.profile ctx.catalog r site fuel ctx.plCaller))
  | some setup =>
    match before : ctx.routineRegistry with
    | none => throw (unsupported "routine_registry" "Creation requires a complete routine registry")
    | some reg =>
      let install ← CallContract.checkInstall ctx.profile ctx.catalog setup reg r fuel ctx.plCaller.atomic
      match call : ctx.triggerInvocation with
      | none => return .installed h before install (by simp [call])
      | some site =>
        let typed ← RoutineContract.checkTrigger ctx.profile ctx.catalog r site fuel ctx.plCaller
        return .installed h before install (by intro arg eq; have : site = arg := Option.some.inj (call.symm.trans eq); subst arg; exact ⟨typed⟩)

private def analyzeRoutine (ctx : Context) (r : Advanced.Routine) (fuel : Nat) : Except Failure (RoutineEvidence ctx r) := do
  if r.typeColumns.isEmpty && r.writtenTypes.isEmpty then return ← analyzeEffectiveRoutine ctx r fuel
  match h : RoutineContract.resolveSignature ctx.catalog r with
  | .error e => throw (RoutineContract.signatureFailure e)
  | .ok effective => return .anchored h (← analyzeEffectiveRoutine ctx effective fuel)

/-- Lower a recursive standard SQL body only when every step has a
RoutineContract judgment. A utility can be rejected at definition without
performing the utility itself. Earlier statements may fail transformation,
so only use this shortcut on the first step of an uncomplicated signature. -/
def atomicDefinition (d : RoutineDeclaration) (steps : List (AtomicStep Advanced.Statement)) :
    Except Failure Advanced.Routine := do
  unless d.parsedBody.isNone && (d.languages.isEmpty || d.languages == ["sql"]) &&
      d.clauses.all (fun | .language _ | .property _ => true | _ => false) do
    throw (unsupported "routine.atomic_clauses" "The routine needs a language and declaration catalog")
  if d.arguments.isEmpty && d.schema.isNone && d.properties.isEmpty &&
      d.writtenTypes.isEmpty && d.typeColumns.isEmpty then
    if d.result == .inferredOutput then
      throw (invalid "postgresql.42P13" "Function result type must be specified")
    if d.result == .voidFunction || d.result == .procedure || d.result == .scalar ⟨.int,[]⟩ then
      if let .command first :: _ := steps then
        match first with
        | .query _ | .selectInto .. | .misplacedInto .. | .insert _ | .update _ | .delete _ | .merge _
        | .mutationTree _ | .withStatement _ | .explain .. | .explainCommand .. | .procedureCall _
        | .cursor _ | .queryInto _ | .materialization _ | .executeInto _ => pure ()
        | _ => throw (invalid "postgresql.0A000" "PostgreSQL prohibits this utility in an unquoted SQL body")
  let (prefixSteps,finalReturn) := match steps.getLast? with
    | some (.returnValue e) => (steps.dropLast,some e)
    | _ => (steps,none)
  let commands : List RoutineCommand ← prefixSteps.mapM fun
    | .returnValue e => pure (.intermediateReturn e)
    | .command (.query q) => pure (.ordinary (.query q))
    | .command (.insert q) => pure (.ordinary (.insert q))
    | .command (.update q) => pure (.ordinary (.update q))
    | .command (.delete q) => pure (.ordinary (.delete q))
    | .command (.merge m) => pure (.merge m)
    | .command (.withStatement w) => pure (.withStatement w)
    | .command _ => throw (unsupported "routine.atomic_statement" "The nested statement needs a separate transformation judgment")
  return {
    name := d.name, schema := d.schema, arguments := d.arguments, result := d.result,
    body := .atomicCommands commands finalReturn, replace := d.replace, properties := d.properties,
    typeColumns := d.typeColumns, writtenTypes := d.writtenTypes, defaults := d.defaults}

structure AtomicCertification (ctx : Context) (d : RoutineDeclaration) (steps : List (AtomicStep Advanced.Statement)) where
  routine : Advanced.Routine
  lowered : atomicDefinition d steps = .ok routine
  access : LanguageRoutineContract.BuiltinAccess routine ctx.languageRoutines
  checked : RoutineEvidence ctx routine

private def tableAlteration (ctx : Context) (stmt : Advanced.Statement)
    (snapshot : Option RenameContract.State) (command : Option RenameCommand)
    (physical : Option RelationAlterContract.State) (action : Option RelationAlteration) : Type :=
  match physical, action, snapshot, command with
  | some s, some c, _, _ => RelationAlterContract.Registered c (some s)
  | _, _, some s, some c => RenameContract.Certificate (some s) c
  | _, _, _, _ => DDLContract.Certificate ctx.profile ctx.catalog ctx.parameters stmt

private def checkTableAlteration (ctx : Context) (stmt : Advanced.Statement) (fuel : Nat) :
    (snapshot : Option RenameContract.State) → (command : Option RenameCommand) →
    (physical : Option RelationAlterContract.State) → (action : Option RelationAlteration) →
      Except Failure (tableAlteration ctx stmt snapshot command physical action)
  | _, _, some s, some c =>
    if !ctx.parameters.isEmpty then .error (unsupported "relation_alter.parameters" "Relation alterations do not accept parameters")
    else RelationAlterContract.checkRegistered c fuel (some s)
  | some s, some c, none, _ | some s, some c, some _, none =>
    if !ctx.parameters.isEmpty then .error (unsupported "rename.parameters" "RENAME has no parameter slots")
    else RenameContract.check (some s) c fuel
  | none, _, none, _ | none, _, some _, none |
    some _, none, none, _ | some _, none, some _, none =>
    DDLContract.check ctx.profile ctx.catalog ctx.parameters stmt fuel

private def typeEvidence (ctx : Context) (c : TypeDefinition) :
    Option BaseTypeDDL → Option BaseTypeContract.State → Type
  | some cmd,some s => BaseTypeContract.Certificate (some s) cmd
  | _,_ => TypeDefinitionContract.Certificate ctx.typeDefinitionState c

private def checkTypeEvidence (ctx : Context) (c : TypeDefinition) (fuel : Nat) :
    (alt : Option BaseTypeDDL) → (s : Option BaseTypeContract.State) → Except Failure (typeEvidence ctx c alt s)
  | some cmd,some s => BaseTypeContract.check (some s) cmd fuel
  | none,_ | some _,none => TypeDefinitionContract.check ctx.typeDefinitionState c fuel

private def compactSequence (ctx : Context) : Bool :=
  ctx.catalog.isEmpty && ctx.schemaEnvironment.isNone && ctx.roleCatalog.isNone &&
    ctx.typeCatalog.isNone && ctx.sequenceState.isNone && ctx.defaultPrivilegeState.isNone &&
    ctx.privileges.isNone && ctx.tableNamespace.isNone && ctx.tableStorage.isNone &&
    ctx.indexState.isNone && ctx.transactionControl.isNone

/-- Only the full certificate determines a concrete successor. In an
empty context the caller can specialize the conditional plan using
`SequenceContract.Creation.Plan.transition_iff`. -/
inductive SequenceEvidence (ctx : Context) (cmd : SequenceDDL) where
  | catalog (proof : DefaultPrivilegeContract.SequenceEvidence ctx.catalog ctx.schemaEnvironment
      ctx.roleCatalog ctx.typeCatalog ctx.sequenceState ctx.defaultPrivilegeState ctx.privileges cmd)
  | conditional (empty : compactSequence ctx = true) (plan : SequenceContract.Creation.Plan cmd)

private def checkSequence (ctx : Context) (cmd : SequenceDDL) (fuel : Nat) :
    Except Failure (SequenceEvidence ctx cmd) := do
  if !ctx.parameters.isEmpty then throw (unsupported "sequence.parameters" "Sequence DDL has no query parameters")
  if ctx.transactionState != .idle then
    throw (unsupported "sequence.transaction" "Sequence transitions describe an autocommit session")
  match DefaultPrivilegeContract.checkSequence ctx.catalog ctx.schemaEnvironment ctx.roleCatalog
      ctx.typeCatalog ctx.sequenceState ctx.defaultPrivilegeState ctx.privileges cmd fuel with
  | .ok cert => return .catalog cert
  | .error (.unsupported d) =>
    if d.code == "sequence.catalog" then
      if h : compactSequence ctx then
        if let some plan := SequenceContract.Creation.inspect? cmd then return .conditional h plan
    throw (.unsupported d)
  | .error failure => throw failure

private def settingsEvidence (legacy : GucContract.State) (cmd : GucCommand) : Option SessionGucContract.State → Type
  | none => GucContract.Certificate legacy cmd ⊕ SessionGucContract.Identity.Named cmd
  | some s => SessionGucContract.Certificate s cmd

private def checkSettings (ctx : Context) (cmd : GucCommand) (fuel : Nat) :
    (s : Option SessionGucContract.State) → Except Failure (settingsEvidence ctx.gucState cmd s)
  | some s => SessionGucContract.check s cmd fuel
  | none =>
    if ctx.transactionState != .idle then .error (unsupported "guc_transaction" "Expected an idle autocommit session")
    else match GucContract.check ctx.gucState cmd fuel with
      | .ok c => .ok (.inl c)
      | .error (.unsupported d) =>
        match SessionGucContract.Identity.namedAssignment? cmd with
        | some named => if ctx.gucState.autocommit then .ok (.inr named) else .error (.unsupported d)
        | none => .error (.unsupported d)
      | .error e => .error e

private def tableRemovalEvidence (ctx : Context) (n : Name) (g k : Bool) : Option ObjectDropContract.State → Type
  | none => DDLContract.Certificate ctx.profile ctx.catalog ctx.parameters (.dropTable n g k)
  | some s => ObjectDropContract.Certificate (some s) (ObjectDropContract.singleTable n g k)

private def checkTableRemoval (ctx : Context) (n : Name) (g k : Bool) (fuel : Nat) :
    (s : Option ObjectDropContract.State) → Except Failure (tableRemovalEvidence ctx n g k s)
  | none => DDLContract.check ctx.profile ctx.catalog ctx.parameters _ fuel
  | some s => if ctx.parameters.isEmpty then ObjectDropContract.check (some s) _ fuel
    else .error (unsupported "object_drop.parameters" "DROP has no parameter slots")

private def viewRemovalEvidence (ctx : Context) (ns : Option Name) (n : Name) (g k : Bool) : Option ObjectDropContract.State → Type
  | none => ViewDefinitionContract.Evidence ctx.profile ctx.catalog ctx.views ctx.tableNamespace ctx.viewDefinitions (.drop ns n g k)
  | some s => ObjectDropContract.Certificate (some s) (ObjectDropContract.singleView ns n g k)

private def checkViewRemoval (ctx : Context) (ns : Option Name) (n : Name) (g k : Bool) (fuel : Nat) :
    (s : Option ObjectDropContract.State) → Except Failure (viewRemovalEvidence ctx ns n g k s)
  | none => ViewDefinitionContract.checkIn ctx.profile ctx.catalog ctx.views ctx.tableNamespace ctx.viewDefinitions (.drop ns n g k) fuel
  | some s => if ctx.parameters.isEmpty then ObjectDropContract.check (some s) _ fuel
    else .error (unsupported "object_drop.parameters" "DROP has no parameter slots")

private def legacyRemovalEvidence (ctx : Context) (cmd : DropRoutine) : Option RoutineDropContract.State → Type
  | none => CallContract.DropCertificate ctx.profile ctx.catalog ctx.routineRegistry cmd
  | some s => RoutineDropContract.Certificate s cmd.asRemoval

private def legacyRemoval (ctx : Context) (cmd : DropRoutine) (fuel : Nat) :
    (s : Option RoutineDropContract.State) → Except Failure (legacyRemovalEvidence ctx cmd s)
  | none => CallContract.checkDrop ctx.profile ctx.catalog ctx.routineRegistry cmd fuel
  | some s =>
    if ctx.parameters.isEmpty then RoutineDropContract.check s cmd.asRemoval fuel
    else .error (unsupported "routine_drop.parameters" "DROP has no parameter slots")

private def definitionEvidence (ctx : Context) (cmd : TypeDefinition) :
    Option WrittenDomainContract.State → Option WrittenDomain → Type
  | some s, some d => WrittenDomainContract.Certificate s d
  | _,_ => typeEvidence ctx cmd (BaseTypeContract.storageCommand cmd) ctx.baseTypeState

private def definitionCheck (ctx : Context) (cmd : TypeDefinition) (fuel : Nat) :
    (s : Option WrittenDomainContract.State) → (d : Option WrittenDomain) → Except Failure (definitionEvidence ctx cmd s d)
  | some s, some d => WrittenDomainContract.checkRegistered d fuel (some s)
  | some _, none | none,_ => checkTypeEvidence ctx cmd fuel (BaseTypeContract.storageCommand cmd) ctx.baseTypeState

def Evidence (ctx : Context) (stmt : Advanced.Statement) (spelling : Option String := none) : Type :=
  match stmt with
  | .guc c => settingsEvidence ctx.gucState c ctx.sessionSettings
  | .transactionControl c => TransactionControlContract.Certificate ctx.catalog ctx.transactionControl c
  | .cursor c => CursorContract.Scan.Evidence ctx.profile ctx.catalog ctx.parameters ctx.cursorState ctx.cursorPortals c
  | .indexDefinition c => IndexDefinitionContract.Certificate ctx.profile ctx.catalog ctx.indexState ctx.indexLayout c
  | .createIndex c => IndexContract.Certificate ctx.profile ctx.catalog ctx.indexState c
  | .dropRoutine c => legacyRemovalEvidence ctx c ctx.routineDropState
  | .objectRemoval c => ObjectDropContract.Effect.Evidence c ctx.catalog ctx.typeCatalog ctx.objectDropState
  | .routineRemoval c => RoutineDropContract.Registered ctx.routineDropState c
  | .procedureCall c => CallContract.Certificate ctx.profile ctx.catalog ctx.parameters ctx.routineRegistry c
  | .createTrigger c => TriggerContract.Certificate ctx.profile ctx.catalog ctx.triggerState c
  | .securityLabel c => SecurityLabelContract.Certificate ctx.securityLabelState c
  | .rule c => RuleContract.Certificate ctx.profile ctx.catalog ctx.ruleState c
  | .relationSettings c => RelationSettingsContract.Certificate ctx.relationSettings c
  | .schemaMove c => SchemaMoveContract.Certificate ctx.schemaMoves c
  | .catalogObject c => CatalogObjectContract.Certificate ctx.catalogObjects c
  | .objectRename c => RelationAlterContract.ConstraintRename.Registered c ctx.renameState ctx.relationAlterState
  | .objectOwner c => ObjectOwnerContract.Certificate ctx.objectOwners c
  | .handlerDDL c => HandlerContract.Certificate ctx.handlerState c
  | .textSearch c => TextSearchContract.Certificate ctx.textSearchState c
  | .copyCommand c => CopyContract.Certificate ctx.profile ctx.catalog ctx.copyState c
  | .callableDefinition c => CallableDefinitionContract.Certificate ctx.callableDefinitionState c
  | .createCollation c => CollationDefinitionContract.Certificate ctx.collationDefinitionState c
  | .searchDefinition c => SearchDefinitionContract.Certificate ctx.searchDefinitionState c
  | .structuredType c => StructuredTypeContract.Certificate ctx.structuredTypeState c
  | .baseType c => BaseTypeContract.Certificate ctx.baseTypeState c
  | .mutationTree t => MutationTreeContract.Certificate ctx.profile ctx.catalog ctx.parameters t
  | .relationAlteration c => RelationAlterContract.Registered c ctx.relationAlterState
  | .writtenDomain c => WrittenDomainContract.Registered c ctx.domainState
  | .typeDefinition c => definitionEvidence ctx c ctx.domainState (WrittenDomainContract.ofTypeDefinition c)
  | .queryInto c => QueryMaterialization.Certificate ctx.profile ctx.materializationState ctx.executeIntoSite c .create
  | .executeInto c => PreparedMaterialization.Certificate ctx.profile ctx.materializationState ctx.executeIntoSite ctx.prepared c true
  | .materialization c => MaterializationContract.Certificate ctx.profile ctx.materializationState c
  | .conversionDDL c => ConversionContract.Certificate ctx.conversionState c
  | .extensionDDL c => ExtensionContract.Checked ctx.extensionState c
  | .tablespaceDDL c => TablespaceContract.Certificate ctx.schemaEnvironment ctx.roleCatalog ctx.tablespaceState c
  | .commentOn c => CommentContract.Certificate ctx.schemaEnvironment ctx.roleCatalog ctx.commentState c
  | .defaultPrivileges c => DefaultPrivilegeContract.Certificate ctx.schemaEnvironment ctx.roleCatalog ctx.defaultPrivilegeState ctx.sequenceState c
  | .sequenceDDL c => SequenceEvidence ctx c
  | .databaseDDL c => DatabaseContract.Certificate ctx.schemaEnvironment ctx.roleCatalog c ctx.databaseMove
  | .systemConfig c => SystemConfigContract.Certificate ctx.systemConfig (MaintenanceContract.phase ctx.transactionState) c
  | .statistics c => StatisticsContract.Certificate ctx.profile ctx.catalog ctx.privileges ctx.statisticsState c
  | .rowPolicy c => RowPolicyContract.Certificate ctx.profile ctx.catalog ctx.privileges ctx.rowPolicies c ctx.compositeTypes
  | .eventTrigger c => EventTriggerContract.Certificate ctx.eventTriggers c
  | .replicationDDL c => ReplicationContract.Certificate ctx.replicationState c
  | .operatorObject c => OperatorObjectContract.Certificate ctx.operatorObjectState c
  | .writtenOpFamily c => OperatorFamilyDefinitionContract.Certificate ctx.operatorFamilyDefinitionState ctx.conversionState c
  | .opFamily c => OperatorFamilyDefinitionContract.LegacyCertificate ctx.operatorFamilyDefinitionState ctx.conversionState ctx.operatorFamilyState c
  | .foreignTable c => ForeignTableContract.Certificate ctx.foreignState ctx.foreignTableState c
  | .foreignDDL c => ForeignContract.Certificate ctx.foreignState c
  | .indexMaintenance c => MaintenanceContract.Indexes.Certificate ctx.privileges ctx.maintenanceIndexes (MaintenanceContract.phase ctx.transactionState) c
  | .maintenance c => MaintenanceContract.Certificate ctx.privileges (MaintenanceContract.phase ctx.transactionState) c
  | .refreshCollation ref => CollationVersionContract.Certificate ctx.collationVersions ref
  | .loadLibrary f => LibraryLoadContract.Certificate ctx.libraryLoad f
  | .routineProperties c => RoutinePropertyContract.Certificate ctx.alterObjects ctx.routineProperties c
  | .alterObject c => AlterObjectContract.Certificate ctx.alterObjects c
  | .ownedCommand c => OwnershipContract.Certificate ctx.ownership c
  | .extendedPrivileges c => ExtendedPrivilegeContract.Certificate ctx.extendedPrivileges ctx.routineDropState c
  | .objectPrivileges c => PrivilegeContract.Certificate ctx.privileges c
  | .roleDDL c => RoleContract.Certificate ctx.schemaEnvironment ctx.roleCatalog c
  | .enumDDL c => EnumContract.Certificate ctx.typeCatalog c
  | .schemaElements h es => SchemaElementContract.Certificate ctx.profile ctx.schemaEnvironment ctx.tableNamespace h es ctx.indexLayout
  | .createSchema s => SchemaContract.Certificate ctx.schemaEnvironment s
  | .withStatement w => WithEvidence ctx w
  | .misplacedInto .. => Empty
  | .selectInto t q => SelectIntoContract.Certificate ctx.profile ctx.catalog ctx.parameters
      (ViewDefinitionContract.namespaceFor ctx.tableNamespace ctx.catalog ctx.views (ctx.viewDefinitions.getD {}))
      (ctx.viewDefinitions.getD {}) t q
  | .view (.drop ns n g k) => viewRemovalEvidence ctx ns n g k ctx.objectDropState
  | .view (.create ns n a q) => ViewDefinitionContract.Evidence ctx.profile ctx.catalog ctx.views ctx.tableNamespace ctx.viewDefinitions (.create ns n a q)
  | .view (.define v) => ViewDefinitionContract.Evidence ctx.profile ctx.catalog ctx.views ctx.tableNamespace ctx.viewDefinitions (.define v)
  | .prepared c => PreparedContract.SessionCertificate ctx.profile ctx.catalog ctx.prepared c
  | .createAssertion a => PLift ((AssertionContract.action a).accepts = true)
  | .query q => QueryEvidence ctx q
  | .merge _ | .insert _ | .update _ | .delete _ =>
      MutationEvidence ctx stmt
  | .createTable c => TableCreationEvidence ctx c
  | .alterTable t actions => tableAlteration ctx stmt ctx.renameState (RenameContract.tableAction t actions)
      ctx.relationAlterState (RelationAlterContract.bindAttribute t actions)
  | .dropTable n g k => tableRemovalEvidence ctx n g k ctx.objectDropState
  | .explainCommand opts child => ExplainContract.CommandCertificate ctx.explainInputs opts child
  | .explain _ _ => ExplainContract.Certificate ctx.profile ctx.catalog ctx.parameters stmt
  | .truncate t => TruncateContract.Certificate ctx.profile ctx.catalog ctx.parameters t
  | .twoPhase c => TwoPhaseContract.Certificate ctx.transactionState ctx.twoPhaseSite c
  | .transaction t => TransactionContract.Certificate ctx.transactionDefaults ctx.transactionState t
  | .utility u => UtilityContract.Certificate u
  | .doBlock body => PLift (LanguageRoutineContract.InlineAccess ctx.languageRoutines ∧ PLpgSQL.Certificate ctx.profile body ctx.catalog ctx.plCaller)
  | .routineDeclaration r | .quotedRoutine r _ => LanguageRoutineContract.Registered ctx.languageRoutines r
  | .doOptions opts => LanguageRoutineContract.Anonymous ctx.languageRoutines opts
      (LanguageRoutineContract.TypedBlock ctx.profile ctx.catalog ctx.plCaller)
  | .atomicRoutine d steps => AtomicCertification ctx d steps
  | .routine r => RoutineCertification ctx r spelling

private def analyze (ctx : Context) (fuel : Nat) (spelling : Option String) :
    (stmt : Advanced.Statement) → Except Failure (Evidence ctx stmt spelling)
  | .guc c =>
    if !ctx.parameters.isEmpty then .error (unsupported "guc_parameters" "GUC commands have no parameters")
    else checkSettings ctx c fuel ctx.sessionSettings
  | .transactionControl c => TransactionControlContract.check ctx.catalog ctx.transactionControl c fuel
  | .cursor c =>
    if (ctx.transactionState matches .failed _) || ctx.transactionControl.any (·.transaction == .failed) ||
        ctx.sessionSettings.any (·.phase == "failed") then
      .error (invalid "postgresql.25P02" "Aborted transaction requires rollback")
    else if ctx.cursorState.isNone && ctx.cursorPortals.isNone && ctx.transactionState == .idle && fuel != 0 &&
        ((ctx.sessionSettings.isNone && ctx.transactionControl.any (fun s =>
            s.transaction == .idle && TransactionControlContract.consistent ctx.catalog s)) ||
          (ctx.transactionControl.isNone && ctx.sessionSettings.any (fun s =>
            s.phase == "idle" && !s.recovery && SessionGucContract.legal s))) &&
        (CursorContract.Session.needsBlock? ctx.profile ctx.catalog ctx.parameters fuel c).isSome then
      .error (invalid "postgresql.25P01" "A non-holdable cursor requires a transaction block")
    else CursorContract.Scan.check ctx.profile ctx.catalog ctx.parameters ctx.cursorState ctx.cursorPortals c fuel
      (ctx.transactionState == .idle && ctx.transactionControl.isNone && ctx.sessionSettings.isNone &&
       ctx.routineRegistry.all (fun r => r.searchPath == ["public"] && r.definitions.isEmpty &&
         r.dropConditions.isNone))
  | .indexDefinition c => IndexDefinitionContract.check ctx.profile ctx.catalog ctx.indexState ctx.indexLayout c fuel
  | .createIndex c => IndexContract.check ctx.profile ctx.catalog ctx.indexState c fuel
  | .dropRoutine c => legacyRemoval ctx c fuel ctx.routineDropState
  | .objectRemoval c =>
    if !ctx.parameters.isEmpty then .error (unsupported "object_drop.parameters" "DROP has no parameter slots")
    else if ctx.objectDropState.isNone && ctx.sessionSettings.any
        (fun s => (ObjectDropContract.blockedIndex? s c).isSome) then
      .error (.invalid ObjectDropContract.blockError)
    else if fuel > 0 && ctx.catalog.isEmpty && ctx.objectDropState.isNone && ctx.typeCatalog.isNone &&
        ctx.routineDropState.isNone && ctx.renameState.isNone && ctx.objectOwners.isNone &&
        ctx.catalogObjects.isNone && ctx.tableNamespace.isNone && ctx.sessionSettings.isNone &&
        ctx.transactionControl.isNone && ctx.transactionState == .idle &&
        ctx.relationAlterState.any (fun s => (RelationAlterContract.OwnedIndex.refute? s c).isSome) then
      .error (.invalid RelationAlterContract.OwnedIndex.diagnostic)
    else ObjectDropContract.Effect.check c ctx.catalog fuel
      (ctx.objectOwners.isNone && ctx.renameState.isNone &&
       ctx.catalogObjects.isNone && ctx.routineDropState.isNone &&
       ctx.tableNamespace.isNone && ctx.sessionSettings.isNone && ctx.transactionControl.isNone &&
       ctx.transactionState == .idle) ctx.typeCatalog ctx.objectDropState
  | .routineRemoval c =>
    if ctx.parameters.isEmpty then RoutineDropContract.checkRegistered ctx.routineDropState c fuel
    else .error (unsupported "routine_drop.parameters" "DROP has no parameter slots")
  | .procedureCall c => CallContract.check ctx.profile ctx.catalog ctx.parameters ctx.routineRegistry c fuel
  | .createTrigger c =>
    if !ctx.parameters.isEmpty then .error (unsupported "trigger.parameters" "Trigger definitions have no parameter slots")
    else TriggerContract.check ctx.profile ctx.catalog ctx.triggerState c fuel ctx.tableNamespace
  | .securityLabel c =>
    if !ctx.parameters.isEmpty then .error (unsupported "security_label.parameters" "Security labels have no parameter slots")
    else SecurityLabelContract.check ctx.securityLabelState c fuel
  | .rule c =>
    if !ctx.parameters.isEmpty then .error (unsupported "rule.parameters" "Rewrite rules have no parameter slots")
    else RuleContract.check ctx.profile ctx.catalog ctx.ruleState c fuel
  | .relationSettings c =>
    if !ctx.parameters.isEmpty then .error (unsupported "relation_settings.parameters" "Relation settings have no parameter slots")
    else RelationSettingsContract.check ctx.relationSettings c fuel
  | .schemaMove c =>
    if !ctx.parameters.isEmpty then .error (unsupported "schema_move.parameters" "Schema relocation has no parameter slots")
    else SchemaMoveContract.check ctx.schemaMoves c fuel
  | .catalogObject c =>
    if !ctx.parameters.isEmpty then .error (unsupported "object_address.parameters" "Catalog object commands have no parameter slots")
    else CatalogObjectContract.check ctx.catalogObjects c fuel
  | .objectRename c =>
    if !ctx.parameters.isEmpty then .error (unsupported "rename.parameters" "RENAME has no parameter slots")
    else RelationAlterContract.ConstraintRename.check c fuel ctx.catalog.isEmpty ctx.renameState ctx.relationAlterState
  | .objectOwner c =>
    if !ctx.parameters.isEmpty then .error (unsupported "object_owner.parameters" "Ownership transfer has no parameter slots")
    else ObjectOwnerContract.check ctx.objectOwners c fuel
  | .handlerDDL c =>
    if !ctx.parameters.isEmpty then .error (unsupported "handler.parameters" "Handler declarations have no parameter slots")
    else HandlerContract.check ctx.handlerState c fuel
  | .textSearch c =>
    if !ctx.parameters.isEmpty then .error (unsupported "textsearch.parameters" "Text search DDL has no parameter slots")
    else TextSearchContract.check ctx.textSearchState c fuel
  | .copyCommand c =>
    if !ctx.parameters.isEmpty then .error (unsupported "copy.parameters" "COPY has no external parameter slots")
    else CopyContract.check ctx.profile ctx.catalog ctx.copyState c fuel
  | .callableDefinition c =>
    if !ctx.parameters.isEmpty then .error (unsupported "callable_definition.parameters" "Callable definitions have no parameter slots")
    else CallableDefinitionContract.check ctx.callableDefinitionState c fuel
  | .createCollation c =>
    if !ctx.parameters.isEmpty then .error (unsupported "create_collation.parameters" "Object definitions have no parameter slots")
    else CollationDefinitionContract.check ctx.collationDefinitionState c fuel
  | .searchDefinition c =>
    if !ctx.parameters.isEmpty then .error (unsupported "create_text_search.parameters" "Object definitions have no parameter slots")
    else SearchDefinitionContract.check ctx.searchDefinitionState c fuel
  | .structuredType c =>
    if !ctx.parameters.isEmpty then .error (unsupported "structured_type.parameters" "Structured type declarations have no parameter slots")
    else StructuredTypeContract.check ctx.structuredTypeState c fuel
  | .baseType c =>
    if !ctx.parameters.isEmpty then .error (unsupported "base_type.parameters" "Type DDL has no parameter slots")
    else BaseTypeContract.check ctx.baseTypeState c fuel
  | .mutationTree t => MutationTreeContract.check ctx.profile ctx.catalog ctx.parameters t fuel
  | .relationAlteration c =>
    if !ctx.parameters.isEmpty then .error (unsupported "relation_alter.parameters" "Relation alterations do not accept parameters")
    else RelationAlterContract.checkRegistered c fuel ctx.relationAlterState
  | .writtenDomain c =>
    if !ctx.parameters.isEmpty then .error (unsupported "domain.parameters" "Domain DDL does not accept parameters")
    else WrittenDomainContract.checkRegistered c fuel ctx.domainState
  | .typeDefinition c =>
    if !ctx.parameters.isEmpty then .error (unsupported "type_definition.parameters" "Type definition DDL does not accept parameters")
    else definitionCheck ctx c fuel ctx.domainState (WrittenDomainContract.ofTypeDefinition c)
  | .queryInto c =>
    if !ctx.parameters.isEmpty then .error (unsupported "query_materialization.parameters" "Outer parameters require a call-site binding")
    else QueryMaterialization.check ctx.profile ctx.materializationState ctx.executeIntoSite c .create fuel
  | .executeInto c =>
    if !ctx.parameters.isEmpty then .error (unsupported "execute_into.parameters" "Outer parameters require binding at the call site")
    else PreparedMaterialization.check ctx.profile ctx.materializationState ctx.executeIntoSite ctx.prepared c true fuel
  | .materialization c =>
    if !ctx.parameters.isEmpty then .error (unsupported "materialization.parameters" "The materialization profile accepts unparameterized queries")
    else MaterializationContract.check ctx.profile ctx.materializationState c fuel
  | .conversionDDL c =>
    if !ctx.parameters.isEmpty then .error (unsupported "conversion.parameters" "Conversion DDL has no parameters")
    else ConversionContract.check ctx.conversionState c fuel
  | .extensionDDL c =>
    if !ctx.parameters.isEmpty then .error (unsupported "extension.parameters" "Extension DDL has no parameters")
    else ExtensionContract.check ctx.extensionState c fuel
  | .tablespaceDDL c =>
    if !ctx.parameters.isEmpty then .error (unsupported "tablespace.parameters" "Tablespaces have no query parameters")
    else if ctx.transactionState != .idle then .error (unsupported "tablespace.transaction" "Tablespace transitions require standalone statements")
    else TablespaceContract.check ctx.schemaEnvironment ctx.roleCatalog ctx.tablespaceState c fuel
  | .commentOn c =>
    if !ctx.parameters.isEmpty then .error (unsupported "comment.parameters" "Object comments have no query parameters")
    else CommentContract.check ctx.schemaEnvironment ctx.roleCatalog ctx.commentState c fuel
  | .defaultPrivileges c =>
    if !ctx.parameters.isEmpty then .error (unsupported "default_privileges.parameters" "Default privilege DDL has no parameters")
    else DefaultPrivilegeContract.check ctx.schemaEnvironment ctx.roleCatalog ctx.defaultPrivilegeState ctx.sequenceState c fuel
  | .sequenceDDL c => checkSequence ctx c fuel
  | .databaseDDL c =>
    if !ctx.parameters.isEmpty then .error (unsupported "database.parameters" "Database DDL has no parameters")
    else if ctx.transactionState != .idle then .error (unsupported "database.transaction" "This database profile checks standalone statements")
    else DatabaseContract.check ctx.schemaEnvironment ctx.roleCatalog c fuel ctx.databaseMove
  | .systemConfig cmd =>
    if !ctx.parameters.isEmpty then .error (unsupported "alter_system.parameters" "ALTER SYSTEM has no parameter slots")
    else SystemConfigContract.check ctx.systemConfig (MaintenanceContract.phase ctx.transactionState) cmd fuel
  | .statistics cmd =>
    if !ctx.parameters.isEmpty then .error (unsupported "statistics.parameters" "Extended statistics DDL has no parameter slots")
    else StatisticsContract.check ctx.profile ctx.catalog ctx.privileges ctx.statisticsState cmd fuel
  | .rowPolicy cmd =>
    if !ctx.parameters.isEmpty then .error (unsupported "policy.parameters" "Policy DDL has no parameters")
    else RowPolicyContract.check ctx.profile ctx.catalog ctx.privileges ctx.rowPolicies cmd fuel ctx.compositeTypes ctx.tableNamespace
  | .eventTrigger cmd =>
    if !ctx.parameters.isEmpty then .error (unsupported "event_trigger.parameters" "Event trigger DDL has no parameters")
    else EventTriggerContract.check ctx.eventTriggers cmd fuel
  | .replicationDDL cmd =>
    if !ctx.parameters.isEmpty || ctx.transactionState != .idle then .error (unsupported "replication.session" "Use a standalone replication DDL statement without parameters")
    else ReplicationContract.check ctx.replicationState cmd fuel
  | .operatorObject cmd =>
    if !ctx.parameters.isEmpty then .error (unsupported "operator_object.parameters" "Operator and aggregate DDL has no parameter slots")
    else OperatorObjectContract.check ctx.operatorObjectState cmd fuel
  | .writtenOpFamily cmd =>
    if !ctx.parameters.isEmpty then .error (unsupported "opfamily.parameters" "Operator families have no parameter slots")
    else OperatorFamilyDefinitionContract.check ctx.operatorFamilyDefinitionState ctx.conversionState cmd fuel
  | .opFamily cmd =>
    if !ctx.parameters.isEmpty then .error (unsupported "opfamily.parameters" "Operator families have no parameter slots")
    else OperatorFamilyDefinitionContract.checkLegacy ctx.operatorFamilyDefinitionState ctx.conversionState ctx.operatorFamilyState cmd fuel
  | .foreignTable cmd =>
    if !ctx.parameters.isEmpty then .error (unsupported "foreign_table.parameters" "Foreign tables have no external parameter slots")
    else ForeignTableContract.check ctx.foreignState ctx.foreignTableState cmd fuel
  | .foreignDDL cmd =>
    if !ctx.parameters.isEmpty then .error (unsupported "foreign.parameters" "Foreign DDL has no parameters")
    else ForeignContract.check ctx.foreignState cmd fuel
  | .indexMaintenance cmd =>
    if !ctx.parameters.isEmpty then .error (unsupported "maintenance.parameters" "Index maintenance has no parameter slots")
    else MaintenanceContract.Indexes.check ctx.privileges ctx.maintenanceIndexes (MaintenanceContract.phase ctx.transactionState) cmd fuel
  | .maintenance cmd =>
    if !ctx.parameters.isEmpty then .error (unsupported "maintenance.parameters" "Maintenance has no parameter slots")
    else MaintenanceContract.check ctx.privileges (MaintenanceContract.phase ctx.transactionState) cmd fuel
  | .refreshCollation ref =>
    if !ctx.parameters.isEmpty then .error (unsupported "collation_version.parameters" "Collation refresh has no parameter slots")
    else CollationVersionContract.check ctx.collationVersions ref fuel
  | .loadLibrary f =>
    if !ctx.parameters.isEmpty then .error (unsupported "load.parameters" "LOAD has no parameter slots")
    else LibraryLoadContract.check ctx.libraryLoad f fuel
  | .routineProperties cmd =>
    if !ctx.parameters.isEmpty then .error (unsupported "routine_property.parameters" "Routine property commands have no parameter slots")
    else RoutinePropertyContract.check ctx.alterObjects ctx.routineProperties cmd fuel
  | .alterObject cmd =>
    if !ctx.parameters.isEmpty then .error (unsupported "alter_object.parameters" "ALTER object commands have no parameter slots")
    else AlterObjectContract.check ctx.alterObjects cmd fuel
  | .ownedCommand cmd =>
    if !ctx.parameters.isEmpty then .error (unsupported "ownership.parameters" "Ownership commands have no parameter slots")
    else OwnershipContract.check ctx.ownership cmd fuel
  | .extendedPrivileges c =>
    if ctx.parameters.isEmpty then ExtendedPrivilegeContract.check ctx.extendedPrivileges ctx.routineDropState c fuel
    else throw (SelectContract.unsupported "extended_privilege.parameters" "Object privileges have no parameter slots")
  | .objectPrivileges cmd =>
    if !ctx.parameters.isEmpty then .error (unsupported "acl.parameters" "Object privileges have no parameters")
    else PrivilegeContract.check ctx.privileges cmd fuel
  | .roleDDL cmd =>
    if !ctx.parameters.isEmpty then .error (unsupported "role.parameters" "Role DDL has no parameters")
    else RoleContract.check ctx.schemaEnvironment ctx.roleCatalog cmd fuel
  | .enumDDL cmd =>
    if !ctx.parameters.isEmpty then .error (unsupported "enum_parameters" "Enum DDL has no parameters")
    else if ctx.transactionState != .idle then .error (unsupported "enum_transaction" "Enum DDL describes successful autocommit completion")
    else EnumContract.check ctx.typeCatalog cmd fuel
  | .schemaElements h es => SchemaElementContract.check ctx.profile ctx.schemaEnvironment ctx.tableNamespace h es fuel ctx.indexLayout
  | .createSchema s => SchemaContract.check ctx.schemaEnvironment s fuel
  | .withStatement w => analyzeWith ctx w fuel
  | .misplacedInto site target child =>
    if (SelectIntoContract.reject? site target child).isSome then
      .error (invalid "postgresql.42601" "INTO is only allowed on the first SELECT of the outer query")
    else .error (unsupported "select_into.left" "Check the earlier set operand first")
  | .selectInto t q => SelectIntoContract.check ctx.profile ctx.catalog ctx.parameters
      (ViewDefinitionContract.namespaceFor ctx.tableNamespace ctx.catalog ctx.views (ctx.viewDefinitions.getD {}))
      (ctx.viewDefinitions.getD {}) t q fuel
  | .view (.drop ns n g k) => checkViewRemoval ctx ns n g k fuel ctx.objectDropState
  | .view (.create ns n a q) => ViewDefinitionContract.checkIn ctx.profile ctx.catalog ctx.views ctx.tableNamespace ctx.viewDefinitions (.create ns n a q) fuel
  | .view (.define v) => ViewDefinitionContract.checkIn ctx.profile ctx.catalog ctx.views ctx.tableNamespace ctx.viewDefinitions (.define v) fuel
  | .prepared c =>
    if ctx.parameters.isEmpty then
      PreparedContract.checkSession ctx.profile ctx.catalog ctx.prepared c true fuel ctx.stockTableLookup
    else .error (unsupported "prepared_parameters" "SQL PREPARE declares its own parameter types")
  | .createAssertion a => .error (invalid ("postgresql." ++ (AssertionContract.action a).sqlstate)
      "PostgreSQL 16 rejects CREATE ASSERTION during raw parse actions")
  | .query q => analyzeQuery ctx q fuel
  | .merge _ | .insert _ | .update _ | .delete _ =>
    analyzeMutation ctx _ fuel
  | .createTable c => analyzeTableCreation ctx c fuel
  | .alterTable t actions => checkTableAlteration ctx (.alterTable t actions) fuel ctx.renameState (RenameContract.tableAction t actions)
      ctx.relationAlterState (RelationAlterContract.bindAttribute t actions)
  | .dropTable n g k => checkTableRemoval ctx n g k fuel ctx.objectDropState
  | .truncate t => TruncateContract.check ctx.profile ctx.catalog ctx.parameters t fuel
  | .twoPhase c => TwoPhaseContract.check ctx.transactionState ctx.twoPhaseSite c
  | .transaction t =>
    (TransactionContract.check ctx.transactionDefaults ctx.transactionState t).mapError (invalid "transaction.precondition")
  | .utility u => (UtilityContract.check u).mapError (invalid "utility.operands")
  | .explainCommand opts child => ExplainContract.checkCommand ctx.explainInputs opts child fuel
  | .explain options q => ExplainContract.check ctx.profile ctx.catalog ctx.parameters options q fuel
  | .doBlock body => do
    let ⟨access⟩ ← LanguageRoutineContract.checkPLAccess ctx.languageRoutines
    let ⟨valid⟩ ← PLpgSQL.check ctx.profile fuel body ctx.catalog ctx.plCaller
    return ⟨access,valid⟩
  | .routineDeclaration r | .quotedRoutine r _ => LanguageRoutineContract.check ctx.languageRoutines r ctx.parameters fuel
  | .doOptions opts => LanguageRoutineContract.checkDo ctx.languageRoutines opts ctx.profile ctx.catalog ctx.plCaller ctx.parameters fuel
  | .atomicRoutine d steps => do
    match h : atomicDefinition d steps with
    | .error e => throw e
    | .ok r =>
      let ⟨access⟩ ← LanguageRoutineContract.checkBuiltinAccess ctx.languageRoutines r
      return ⟨r,h,access,← analyzeRoutine ctx r fuel⟩
  | .routine r => do
    if profile : (r.body matches .plpgsql _) = false ∨
        ctx.languageRoutines.isNone = true ∧ ctx.routineCreation.isSome = true then
      let ⟨access⟩ ← LanguageRoutineContract.checkBuiltinAccess ctx.languageRoutines r
      return .builtin access (by simpa using profile) (← analyzeRoutine ctx r fuel)
    if ctx.languageRoutines.isSome then
      throw (unsupported "plpgsql.creation_source" "Use the original CREATE source to certify the stored PL/pgSQL body")
    throw (.unsupported PostgresScript.PLDefinition.missingCatalog)

private def checkAt (ctx : Context) (stmt : Advanced.Statement) (fuel : Nat) (spelling : Option String) :
    Except Failure (Evidence ctx stmt spelling) :=
  if fuel = 0 then .error exhausted
  else if let some code := rawDefinitionError stmt then
    .error (invalid ("postgresql." ++ code) "PostgreSQL rejects this definition during raw parsing")
  else if UtilityAccess.denied ctx.sessionSettings stmt then .error UtilityAccess.failure
  else if ctx.tableStorage.any (fun st => DDLContract.TableStorage.blocksPlainContract st stmt) then
    .error DDLContract.TableStorage.plainDiagnostic
  else analyze ctx fuel spelling stmt

def check (ctx : Context) (stmt : Advanced.Statement) (fuel : Nat := 1024) :
    Except Failure (Evidence ctx stmt) :=
  checkAt ctx stmt fuel none

/-- No catalog completion can supply a public statement certificate via
this checker when the transaction blocks the command. -/
theorem read_only_rejected {ctx : Context} (binding : ctx.sessionSettings = some s)
    (refusal : UtilityAccess.Refusal s cmd) (fuel : Nat) (proof : Evidence ctx cmd) :
    check ctx cmd fuel ≠ .ok proof := by
  have denied := UtilityAccess.denied_iff.mpr ⟨s,binding,refusal⟩
  cases h : rawDefinitionError cmd <;> by_cases f : fuel = 0 <;> simp [check,checkAt,f,h,denied]

inductive Error where
  | parse (diagnostic : ParseError)
  | contract (failure : Failure)
  deriving Repr

structure Checked (ctx : Context) (source : String) where
  statement : Advanced.Statement
  parsed : Advanced.parse source = .ok statement
  certificate : Evidence ctx statement (some source)

/-- Extract the resolved statement and its transition without replacing
the parsed command or trusting a serialized signature. -/
def Checked.prepared? {ctx : Context} {source : String} (checked : Checked ctx source) :
    Option ((c : Advanced.PreparedCommand) ×
      PreparedContract.SessionCertificate ctx.profile ctx.catalog ctx.prepared c) :=
  match checked.statement, checked.certificate with
  | .prepared c, cert => some ⟨c,cert⟩
  | _, _ => none

/-- Recover the source-indexed registration directly from this certificate.
An equal AST with a different AS literal cannot supply this witness. -/
def Checked.plRegistration {ctx : Context} {source : String} (checked : Checked ctx source) :
    Option ((r : Advanced.Routine) × PostgresScript.PLDefinition.RegisteredPL source r ctx.languageRoutines) :=
  match checked.statement, checked.certificate with
  | .routine r, .registeredPL registration => some ⟨r,registration⟩
  | _, _ => none

/-- Parse and certify a single SQL statement in the supplied static context.
Selecting a weaker assurance tier is a separate operation. -/
def parse (ctx : Context) (source : String) (fuel : Nat := 1024) : Except Error (Checked ctx source) := do
  match parsed : Advanced.parse source with
  | .error e => throw (.parse e)
  | .ok (.routine r) =>
    if UtilityAccess.denied ctx.sessionSettings (.routine r) && (rawDefinitionError (.routine r)).isNone then
      throw (.contract UtilityAccess.failure)
    if PostgresScript.PLDefinition.plRegistrationApplies ctx.languageRoutines r then
      let registration ← (PostgresScript.PLDefinition.registerPL source r ctx.languageRoutines ctx.parameters fuel parsed).mapError Error.contract
      return ⟨.routine r, parsed, .registeredPL registration⟩
    let certificate ← (checkAt ctx (.routine r) fuel (some source)).mapError Error.contract
    return ⟨.routine r, parsed, certificate⟩
  | .ok stmt =>
    let certificate ← (checkAt ctx stmt fuel (some source)).mapError Error.contract
    return ⟨stmt, parsed, certificate⟩

/-- Both derivations are indexed by the identical PostgreSQL source. The typed
parse equation links the supplied text to the AST used by the static checker. -/
structure CheckedPostgreSQL (ctx : Context) (source : String) where
  grammar : PostgresGrammar.Parsed source
  typed : Checked ctx source
  actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none

inductive PostgreSQLError where
  | grammar (failure : PostgresGrammar.ParseFailure)
  | rawAction (failure : PostgresGrammar.ReductionErrors.Failure)
  | typed (failure : Error)
  deriving Repr

def parsePostgreSQL (ctx : Context) (source : String) (fuel : Nat := 1024)
    (grammarFuel : Nat := 1000000) : Except PostgreSQLError (CheckedPostgreSQL ctx source) := do
  let grammar ← (PostgresGrammar.parse source grammarFuel).mapError PostgreSQLError.grammar
  match actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree with
  | some failure => throw (.rawAction failure)
  | none =>
    let typed ← (parse ctx source fuel).mapError PostgreSQLError.typed
    return ⟨grammar, typed, actions⟩

end SQLean.StatementContract
