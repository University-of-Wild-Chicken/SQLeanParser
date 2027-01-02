import Tests.ResourceAnalysis
import Tests.ChannelAnalysis
import Tests.StockDestinationAnalysis
import Tests.PublisherAnalysis
import Tests.PublisherEntry
import Tests.ConcreteInvocation
import Tests.NominalInvocation
import Tests.CommandInvocation
import Tests.DomainRegistration
import Tests.RowRegistration
import Tests.RegistryRegistration
import Tests.SessionQueries
import Tests.SessionParameters
import Tests.RangeLiteral
import Tests.DomainMetadata
import Tests.VisibleInvocation
import Tests.RegisteredQueries
import Tests.CompositeRegistration
import Tests.CallableAnalysis
import Tests.LocaleAnalysis
import Tests.NamespaceAnalysis
import Tests.RoutineEntry
import Tests.TableAnalysis
import Tests.MaintenanceAnalysis
import Tests.RelationAnalysis
import Tests.TargetAnalysis
import Tests.InlineAnalysis
import Tests.RoleSettingsAnalysis
import Tests.RoutineAnalysis
import Tests.ExpressionInputs
import Tests.RegistryInputs
import Tests.GroupedInputs
import Tests.CatalogParameters
import Tests.DynamicInvocationContext
import Tests.SessionExecution
import Tests.ContextQueries
import Tests.ContextRoutines
import Tests.ContextSession
import Tests.ContextCommands
import Tests.ControlTables
import Tests.ControlAddresses
import Tests.ControlPrincipals
import Tests.ControlDefinitions
import Tests.ControlBodies
import Tests.ControlRecords
import Tests.ControlSequences
import Tests.ControlConversions
import Tests.ControlSettings
import Tests.StandaloneDDL
import Tests.StandaloneObjects
import Tests.StandaloneRoutines
import Tests.StandaloneOperators
import Tests.StandaloneEntry
import Tests.StandaloneDestinations
import Tests.StandaloneCalls
import Tests.IsolationCalls
import Tests.IsolationCatalog
import Tests.IsolationSession
import Tests.IsolationSettings
import Tests.IsolationToast
import Tests.IsolationTrigger
import Tests.IsolationUtility
import Tests.UtilityState
import Tests.UtilityNamespace
import Tests.UtilityDestinations
import Tests.ArrayBody
import Tests.ExtensionRoutine
import Tests.ExtensionProperty
import Tests.ExtensionOpClass
import Tests.ExtensionOperator
import Tests.ExtensionCallable
import Tests.InstalledLanguage
import Tests.InstalledSql
import Tests.SystemView
import Tests.NumericStorage
import Tests.SettingsRule
import Tests.InstalledDomain
import Tests.StockPrivileges
import Tests.RoutineAcl
import Tests.InternalCreation
import Tests.SearchStock
import Tests.SnowballCreate
import Tests.SnowballHandler
import Tests.SequenceCreation
import Tests.ObjectRemovalEffects
import Tests.PLQualifiedLoops
import Tests.PLQualifiedRows
import Tests.PLScopedDestinations
import Tests.CursorScan
import Tests.PLRegistration
import Tests.SuppliedRegistration
import Tests.RoutineRemovalEffects
import Tests.SelectObligations
import Tests.PLLoopForms
import Tests.PLLoopRows
import Tests.RoleRemoval
import Tests.SelectRequirements
import Tests.SignatureInventory
import Tests.PLMutationForms
import Tests.PLMutationRows
import Tests.RequiredCalls
import Tests.RoleCreation
import Tests.CopyMutationTargets
import Tests.RequiredTypes
import Tests.SchemaCreation
import Tests.StockCalls
import Tests.MergeFieldTargets
import Tests.PLRowArrayFields
import Tests.ScopedInputs
import Tests.StandalonePlacement
import Tests.IsolatedRegistration
import Tests.PLAnchoredDeclarations
import Tests.SchemaRelationTargets
import Tests.SelectDependencies
import Tests.CursorDependencies
import Tests.IsolatedCreate
import Tests.PLPerformSets
import Tests.PublicationTargets
import Tests.ClosedObjectTargets
import Tests.DestinationSources
import Tests.PLWrittenAssignments
import Tests.PrivilegeTargets
import Tests.ClosedMaintenance
import Tests.CopyTargets
import Tests.PLCursorTargets
import Tests.RulePolicyTargets
import Tests.SuppliedRowWrapper
import Tests.SuppliedTargets
import Tests.SuppliedTempTable
import Tests.SuppliedCompositeCreation
import Tests.SuppliedIndexDefinition
import Tests.SuppliedMaintenance
import Tests.SuppliedStructuredView
import Tests.CursorLimit
import Tests.ClosedDrop
import Tests.PLPositionedReturning
import Tests.SQLPolymorphicFrames
import Tests.TriggerTargets
import Tests.ClosedAlter
import Tests.PLPolymorphicProjection
import Tests.SQLPolymorphicOperators
import Tests.TableForeignKeys
import Tests.PLRecordAlternatives
import Tests.SQLPolymorphicContainers
import Tests.StoredTarget
import Tests.TableParents
import Tests.PLPolymorphicConstruction
import Tests.PrivilegeCall
import Tests.ReplicationDeclarations
import Tests.SQLPolymorphicProjection
import Tests.PLPolymorphicReturn
import Tests.SQLSessionProjection
import Tests.SuppliedAnalysis
import Tests.SuppliedRelation
import Tests.SuppliedJoinScopes
import Tests.SuppliedExplain
import Tests.SuppliedIdentityPlan
import Tests.SuppliedIdentityMembership
import Tests.SuppliedLateralProjection
import Tests.SuppliedParallelCall
import Tests.SuppliedSequencePlan
import Tests.SuppliedAggregateSelect
import Tests.SuppliedExplainFilter
import Tests.TableShapeFailures
import Tests.SQLRowConstructor
import Tests.SuppliedScopes
import Tests.TableDeclarationDefects
import Tests.QuantifiedOperatorPrecedence
import Tests.DefaultPrivilegeActions
import Tests.PLpgSQLTriggerFallthrough
import Tests.SQLDeclarationExclusions
import Tests.SettingHooks
import Tests.PLpgSQLSequenceCache
import Tests.PolymorphicAggregateCalls
import Tests.RoleCatalogIdentities
import Tests.TransactionModes
import Tests.PLpgSQLPreparedParameters
import Tests.PolymorphicViewCalls
import Tests.SequenceLookup
import Tests.TimeZoneOffsets
import Tests.MembershipIdentities
import Tests.PLpgSQLViewInspections
import Tests.PolymorphicExplain
import Tests.RelationRuleLookup
import Tests.PLpgSQLSessionFailures
import Tests.PolymorphicNumericRanges
import Tests.RoleNumericSettings
import Tests.TableCopyEffects
import Tests.ClientEncoding
import Tests.PLpgSQLDynamicAnalysis
import Tests.PolymorphicNamedRanges
import Tests.TableSources
import Tests.PLpgSQLAggregateNumeric
import Tests.PolymorphicHelperCalls
import Tests.RelationIdentityLookup
import Tests.RoleEnumSettings
import Tests.FixedSettings
import Tests.PLpgSQLScalarPlanning
import Tests.PolymorphicTableCalls
import Tests.RoutinePlannerFacts
import Tests.CursorCardinality
import Tests.PLpgSQLCompositeNumeric
import Tests.PolymorphicTargetList
import Tests.RoutinePropertyOwners
import Tests.DropGraphReuse
import Tests.PLpgSQLDomainPlanning
import Tests.PolymorphicInputCalls
import Tests.RoleBooleanSettings
import Tests.PLpgSQLScanPlanning
import Tests.PolymorphicSearchPath
import Tests.RelationOwnerLookup
import Tests.SystemTypeNames
import Tests.CursorSession
import Tests.MixedValues
import Tests.PLpgSQLSeriesBounds
import Tests.RoleSessionAccess
import Tests.PLpgSQLSeriesPlanning
import Tests.RenameLookup
import Tests.TransactionActions
import Tests.ValuesArguments
import Tests.ExtensionAddresses
import Tests.IdentityActions
import Tests.IdentitySequenceOptions
import Tests.PLpgSQLAggregateCalls
import Tests.RangeAggregates
import Tests.CreationShape
import Tests.PLpgSQLDomainLayers
import Tests.RangeGrouping
import Tests.TransactionModeActions
import Tests.PLpgSQLScalarHelper
import Tests.RangePagination
import Tests.RoleAttributeActions
import Tests.StockValues
import Tests.DatabaseActions
import Tests.PLpgSQLCompositeArithmetic
import Tests.RangeDistinctOn
import Tests.StockSettings
import Tests.ExtensionAcl
import Tests.PLpgSQLDomainArrays
import Tests.RangeOrder
import Tests.SessionActions
import Tests.SignatureOrder
import Tests.TemporaryMoves
import Tests.ColumnAuthority
import Tests.ExtensionPlacement
import Tests.PLpgSQLCompositeInto
import Tests.RangeFilters
import Tests.RoutineLookup
import Tests.PLpgSQLStreamTransfer
import Tests.PrivilegeScope
import Tests.RangePredicates
import Tests.SchemaRelocation
import Tests.ObjectDependencies
import Tests.OwnerActions
import Tests.PLpgSQLScanTransfer
import Tests.RangeProjection
import Tests.PLpgSQLTarget
import Tests.ProcedureSlots
import Tests.SymbolicPrivileges
import Tests.PLpgSQLRange
import Tests.PrivilegeAuthority
import Tests.TargetCall
import Tests.TypePath
import Tests.DeclaredRange
import Tests.DestinationExecution
import Tests.OwnerRevocations
import Tests.PLDynamicFor
import Tests.DestinationRegistration
import Tests.OwnerEdits
import Tests.PLDynamicRows
import Tests.VariadicCall
import Tests.DestinationLookup
import Tests.PLDynamicInto
import Tests.PartialPrivileges
import Tests.PolymorphicRecords
import Tests.PLDomainChoices
import Tests.PartialMoves
import Tests.PolymorphicLiterals
import Tests.SQLNamedProjection
import Tests.DropAuthority
import Tests.PLDelayedCompilation
import Tests.PLRowCoercion
import Tests.PolymorphicNamed
import Tests.PLDeclarationLookup
import Tests.PolymorphicPositional
import Tests.CreationLookup
import Tests.DomainChecks
import Tests.PolymorphicArrays
import Tests.RoutinePropertyProjection
import Tests.InvocationHandlers
import Tests.OwnerTypes
import Tests.PolymorphicFixed
import Tests.RelationLookup
import Tests.AddressLookup
import Tests.PolymorphicMixed
import Tests.RoleSession
import Tests.DropLookup
import Tests.InvocationStore
import Tests.BoundTypeNames
import Tests.InvocationDivision
import Tests.PLTriggerCharacter
import Tests.RoleExclusions
import Tests.SQLNextval
import Tests.InvocationOverflow
import Tests.SQLCalleePaths
import Tests.SQLRelationInputs
import Tests.CallPrerequisites
import Tests.DestinationPrerequisites
import Tests.EventTriggerPrerequisites
import Tests.HandlerPrerequisites
import Tests.LanguageRoutinePrerequisites
import Tests.LibraryLoadPrerequisites
import Tests.MaintenanceTargets
import Tests.QueryClauseExclusions
import Tests.SearchDefinitionPrerequisites
import Tests.TransactionPrerequisites
import Tests.AlterObjectPrerequisites
import Tests.ColumnIndexLookup
import Tests.IndexMaintenancePrerequisites
import Tests.SchemaPrerequisites
import Tests.SessionPrerequisites
import Tests.ParameterPrivileges
import Tests.PrivilegePrerequisites
import Tests.ReplicationPrerequisites
import Tests.TemplatePrivileges
import Tests.TriggerPrerequisites
import Tests.ObjectPrerequisites
import Tests.OwnershipPrerequisites
import Tests.RoutineDropPrerequisites
import Tests.RoutinePropertyPrerequisites
import Tests.RelationAlterPrerequisites
import Tests.SQLInstallation
import Tests.SQLSignature
import Tests.CreationPrerequisites
import Tests.PLRowVariables
import Tests.PLTriggerPrograms
import Tests.ConversionPrerequisites
import Tests.PLCallContracts
import Tests.NamedInvocations
import Tests.InlineEntry
import Tests.InlinePolling
import Tests.DiagnosticTarget
import Tests.SchemaEntry
import Tests.PLCatalogCommands
import Tests.StoredItems
import Tests.PLCurrentOwner
import Tests.PLInlinePopulation
import Tests.PLServerCommands
import Tests.PLTransitionPlan
import Tests.PLTruncateLog
import Tests.PLTriggerTransfer
import Tests.StoredPredicate
import Tests.CallArgumentOrder
import Tests.PLCursorTransfer
import Tests.PLForeachEntry
import Tests.PLPolymorphicEntry
import Tests.ClosedTableCalls
import Tests.CommandFormatting
import Tests.UtilityContract
import Tests.TransactionContract
import Tests.PLQuery
import Tests.PLCursor
import Tests.PLDynamic
import Tests.PLFirstFailure
import Tests.RoutineCommands
import Tests.RoutineOutputs
import Tests.RoutineDropCatalog
import Tests.SchemaMoves
import Tests.PLRecord
import Tests.PLMutations
import Tests.PLRaise
import Tests.PLTriggerBodies
import Tests.PLControlEntries
import Tests.PLHandlers
import Tests.PLLocals
import Tests.ProcedureCall
import Tests.CreateIndex
import Tests.TransactionControl
import Tests.CursorContract
import Tests.CreateSchema
import Tests.ViewContract
import Tests.WithContract
import Tests.ArraySubquery
import Tests.GucContract
import Tests.SessionGuc
import Tests.PgCatalogContract
import Tests.SystemViewContract
import Tests.AggregateContract
import Tests.GroupingContract
import Tests.WindowContract
import Tests.ExplainContract
import Tests.RoutineContract
import Tests.NominalContract
import Tests.OperatorObjects
import Tests.OpFamilies
import Tests.ForeignTables
import Tests.CallableDefinitions
import Tests.StructuredTypes
import Tests.BaseTypes
import Tests.RelationAlterations
import Tests.MutationTargets
import Tests.WrittenDomains
import Tests.TypeDefinitions
import Tests.Materializations
import Tests.Conversions
import Tests.Extensions
import Tests.Correlated
import Tests.Composite
import Tests.Replication
import Tests.Tablespaces
import Tests.Comments
import Tests.Rename
import Tests.ProviderCommands
import Tests.RoutineProperties
import Tests.AlterObjects
import Tests.Ownership
import Tests.DefaultPrivileges
import Tests.SequenceContract
import Tests.DatabaseContract
import Tests.RoleContract
import Tests.EnumContract
import Tests.PreparedContract
import Tests.PreparedMaterialization
import Tests.TruncateContract
import Tests.DDLContract
import Tests.MutationContract
import Tests.StatementContract
import Tests.ValuesQueryContract
import Tests.Parsing
import Tests.Validation
import Tests.Corpus
import Tests.Proofs
import Tests.CrudParsing
import Tests.CrudValidation
import Tests.CrudCorpus
import Tests.CrudAPI
import Tests.RelationalParsing
import Tests.RelationalValidation
import Tests.NestedValidation
import Tests.OrderedAggregateContract
import Tests.RelationalCorpus
import Tests.IndustrialParsing
import Tests.IndustrialValidation
import Tests.IndustrialCorpus
import Tests.IndustrialAPI
import Tests.PostgresParsing
import Tests.PostgresValidation
import Tests.PostgresReturning
import Tests.PostgresCorpus
import Tests.AdvancedParsing
import Tests.AdvancedValidation
import Tests.AdvancedStatements
import Tests.AdvancedCorpus
import Tests.SelectContract
import Tests.SelectContractTrust
import Tests.ScopeContract
import Tests.ScopeContractTrust
import Tests.RenderContract
import Tests.DialectRendering
import Tests.PaginationRendering
import Tests.PaginationCorpus
import Tests.ExtendedTypeRendering
import Tests.ExtendedTypeCorpus
import Tests.PostgresGrammar
import Tests.PostgresTypedModes
import Tests.PostgresLexer
import Tests.ScalarFormCorpus
import Tests.LockingRendering
import Tests.LockingContract
import Tests.ParserDispatch
import Tests.JoinContract
import Tests.JoinPreservation
import Tests.MergedJoinPreservation
import Tests.MergedJoinContract
import Tests.DerivedContract
import Tests.DerivedPreservation
import Tests.ArrayTypeContract
import Tests.ArrayTypeRendering
import Tests.ArrayConstructorContract
import Tests.ArrayConstructorRendering
import Tests.ArrayQuantifiedContract
import Tests.ArrayQuantifiedRendering
import Tests.QuantifiedSubqueryContract
import Tests.ArraySubscriptContract
import Tests.ArraySubscriptRendering
import Tests.LateralContract
import Tests.RowComparisonContract
import Tests.RowComparisonRendering
import Tests.ConcatenationContract
import Tests.ConcatenationRendering
import Tests.PatternMatchingContract
import Tests.PgExpressionForms
import Tests.PgXmlTable
import Tests.PatternMatchingRendering
import Tests.JsonExtractionContract
import Tests.JsonExtractionRendering
import Tests.JsonContainmentContract
import Tests.JsonContainmentRendering
import Tests.ArrayConcatenationContract
import Tests.ArrayConcatenationRendering
import Tests.ArrayPredicateContract
import Tests.ArrayPredicateRendering
import Tests.ExtractContract
import Tests.ExtractRendering
import Tests.IntervalFieldsContract
import Tests.IntervalFieldsRendering
import Tests.SubstringContract
import Tests.SubstringRendering
import Tests.QualifiedNamesContract
import Tests.QualifiedNamesRendering
import Tests.JsonExistenceContract
import Tests.JsonExistenceRendering
import Tests.ContextValuesContract
import Tests.ContextValuesRendering
import Tests.NamedArgumentsContract
import Tests.NamedArgumentsRendering
import Tests.KeywordFunctionsContract
import Tests.KeywordFunctionsRendering
import Tests.OrderingConstantsContract
import Tests.CTEContract
import Tests.CTERendering
import Tests.SetOperationsContract
import Tests.SetOperationsRendering
import Tests.RecursiveContract
import Tests.RecursiveContractRendering
import Tests.CollationContract
import Tests.BoundaryContract
import Tests.CollationCorpus
import Tests.CollationRendering
import Tests.SubqueryCorpus
import Tests.SubqueryContract
import Tests.NullPredicatesContract
import Tests.NullPredicatesRendering

namespace SQLean.Tests

private def runPostgresContracts : IO Unit := do
  let pgLexical ← postgresLexerTests
  IO.println s!"PASS: {pgLexical} PostgreSQL lexer and exact-source checks"
  let typedFragments ← postgresTypedModeTests
  IO.println s!"PASS: {typedFragments} typed PostgreSQL entry-mode certificate checks"
  let pgGrammar ← postgresGrammarTests
  IO.println s!"PASS: {pgGrammar} PostgreSQL grammar derivations and parser boundary checks"
  ScopeContract.run
  let subqueryCorpus ← subqueryCorpusTests
  IO.println s!"PASS: {subqueryCorpus} authored scalar, EXISTS and IN-subquery full-query certificates"
  let subquerySource ← subquerySourceCorpusTests
  IO.println s!"PASS: {subquerySource} unchanged subquery full-query certificates (all 150 rendered)"
  let (rowInAuthored, rowInSources) ← rowInSubqueryCorpusTests
  IO.println s!"PASS: {rowInAuthored} authored and {rowInSources} unchanged row-IN certificates (all 50 sources rendered)"
  let quantifiedQueries ← quantifiedSubqueryContractTests
  IO.println s!"PASS: {quantifiedQueries} quantified-query typing, scope, constructor and transport checks"
  let arraySubqueries ← arraySubqueryTests
  IO.println s!"PASS: {arraySubqueries} PostgreSQL array subquery checks"
  let withChecks ← withContractTests
  IO.println s!"PASS: {withChecks} PostgreSQL writable WITH checks"
  let callChecks ← procedureCallTests
  IO.println s!"PASS: {callChecks} PostgreSQL CALL binding and coercion checks"
  transactionControlTests
  IO.println "PASS: PostgreSQL table locks and constraint timing"
  cursorContractTests
  cursorScanTests
  IO.println "PASS: PostgreSQL cursor state, movement and descriptor checks"
  let indexes ← createIndexTests
  IO.println s!"PASS: {indexes} PostgreSQL CREATE INDEX transition checks"
  let createSchemas ← createSchemaTests
  IO.println s!"PASS: {createSchemas} PostgreSQL CREATE SCHEMA checks"
  let viewChecks ← viewContractTests
  IO.println s!"PASS: {viewChecks} PostgreSQL regular view checks"
  plQueryTests
  plCursorTests
  routineCommandTests
  routineOutputTests
  plDynamicTests
  plRecordTests
  IO.println "PASS: PL/pgSQL relational query binding, row assignment and control flow"
  plMutationTests
  plRaiseTests
  triggerBodyTests
  plControlEntryTests
  let handlerChecks ← plHandlerTests
  IO.println s!"PASS: {handlerChecks} PL/pgSQL exception scope and flow checks"
  let localChecks ← plLocalTests
  IO.println s!"PASS: {localChecks} PL/pgSQL local declaration and assignment checks"
  let transactions ← transactionContractTests
  IO.println s!"PASS: {transactions} PostgreSQL transaction statement checks"
  let utilities ← utilityContractTests
  IO.println s!"PASS: {utilities} PostgreSQL utility statement checks"
  let opObjects ← operatorObjectTests
  IO.println s!"PASS: {opObjects} operator and aggregate transitions"
  let opFamilies ← operatorFamilyTests
  IO.println s!"PASS: {opFamilies} operator class/family catalog transitions"
  let foreignTables ← foreignTableTests
  IO.println s!"PASS: {foreignTables} PostgreSQL foreign table and schema import transitions"
  let callables ← callableDefinitionTests
  IO.println s!"PASS: {callables} PostgreSQL operator and aggregate definition controls"
  let structured ← structuredTypeTests
  IO.println s!"PASS: {structured} PostgreSQL range and composite type controls"
  let baseTypes ← baseTypeTests
  IO.println s!"PASS: {baseTypes} PostgreSQL base type transitions and syntax controls"
  let typeDefs ← typeDefinitionTests
  IO.println s!"PASS: {typeDefs} domain, composite and base type catalog transitions"
  let mats ← materializationTests
  IO.println s!"PASS: {mats} table and materialized view storage transitions"
  let conversions ← conversionTests
  IO.println s!"PASS: {conversions} catalog cast and transform transitions"
  let extensions ← extensionTests
  IO.println s!"PASS: {extensions} extension installs, upgrades and membership transitions"
  let correlated ← correlatedTests
  IO.println s!"PASS: {correlated} correlated EXISTS binding and lexical parameter checks"
  let composite ← compositeTests
  IO.println s!"PASS: {composite} composite record input and field selection checks"
  let replication ← replicationTests
  IO.println s!"PASS: {replication} logical replication state and scope checks"
  let spaces ← tablespaceTests
  IO.println s!"PASS: {spaces} tablespace storage and role dependency transitions"
  let comments ← commentTests
  IO.println s!"PASS: {comments} comment object address transitions"
  let renames ← renameTests
  IO.println s!"PASS: {renames} PostgreSQL rename signature, identity and action checks"
  let providers ← providerCommandTests
  IO.println s!"PASS: {providers} collation provider and backend loader transitions"
  let routineOptions ← routinePropertyTests
  IO.println s!"PASS: {routineOptions} ordered routine attribute transitions"
  let moves ← alterObjectTests
  IO.println s!"PASS: {moves} object relocation and extension dependencies"
  let owned ← ownershipTests
  IO.println s!"PASS: {owned} bulk ownership transitions"
  let defaultAcls ← defaultPrivilegeTests
  IO.println s!"PASS: {defaultAcls} default privilege template transitions"
  let sequences ← sequenceContractTests
  IO.println s!"PASS: {sequences} typed sequence transitions"
  let dbEdits ← databaseContractTests
  IO.println s!"PASS: {dbEdits} typed database catalog transitions"
  let roleEdits ← roleContractTests
  IO.println s!"PASS: {roleEdits} typed role catalog transitions"
  let enums ← enumContractTests
  IO.println s!"PASS: {enums} typed enum catalog transitions"
  let nominal ← nominalContractTests
  IO.println s!"PASS: {nominal} catalog-qualified cast and opaque DDL checks"
  let schemaMoves ← schemaMoveTests
  IO.println s!"PASS: {schemaMoves} catalog schema move checks"
  let routineDrops ← routineDropCatalogTests
  IO.println s!"PASS: {routineDrops} multi-object routine deletion checks"
  let routines ← routineContractTests
  IO.println s!"PASS: {routines} typed SQL and PL/pgSQL routine bodies"
  let sessionSettings ← sessionGucTests
  IO.println s!"PASS: {sessionSettings} PostgreSQL session setting checks"
  let guc ← gucContractTests
  IO.println s!"PASS: {guc} PostgreSQL Boolean GUC state transitions"
  let systemCatalog ← pgCatalogTests
  IO.println s!"PASS: {systemCatalog} PostgreSQL catalog binding and visibility checks"
  let systemViews ← systemViewTests
  IO.println s!"PASS: {systemViews} information_schema domain and base-wire checks"
  let grouping ← groupingContractTests
  IO.println s!"PASS: {grouping} grouping sets, masks and scalar subquery checks"
  let aggregates ← aggregateContractTests
  IO.println s!"PASS: {aggregates} typed aggregate and grouped-query projections"
  let windows ← windowContractTests
  IO.println s!"PASS: {windows} typed ROW_NUMBER window projection checks"
  let explain ← explainContractTests
  IO.println s!"PASS: {explain} typed EXPLAIN option and descriptor checks"
  let preparedTables ← preparedMaterializationTests
  IO.println s!"PASS: {preparedTables} prepared table creation checks"
  let preparedChecks ← preparedContractTests
  IO.println s!"PASS: {preparedChecks} prepared statement registry checks"
  let truncateChecks ← truncateContractTests
  IO.println s!"PASS: {truncateChecks} TRUNCATE binding and option checks"
  let ddl ← ddlContractTests
  IO.println s!"PASS: {ddl} table DDL catalog transitions"
  let statements ← statementContractTests
  IO.println s!"PASS: {statements} combined source grammar and typed contract checks"
  let mutations ← mutationContractTests
  IO.println s!"PASS: {mutations} independent typed mutation checks"
  let valuesQueries ← valuesQueryContractTests
  IO.println s!"PASS: {valuesQueries} VALUES typing, anonymous scope, constructor and transport checks"

def run : IO Unit := do
  let parsing ← parsingTests
  IO.println s!"PASS: {parsing} parser acceptance/rejection, AST, round-trip, and position cases"
  let validation ← validationTests
  IO.println s!"PASS: {validation} schema/type/API cases"
  let corpus ← corpusTests
  IO.println s!"PASS: {corpus} distinct generated queries parsed, certified, and round-tripped"
  let crudParsing ← crudParsingTests
  IO.println s!"PASS: {crudParsing} CRUD parser and compatibility cases"
  let crudValidation ← crudValidationTests
  IO.println s!"PASS: {crudValidation} CRUD schema/type and certificate cases"
  let crudAPI ← crudAPITests
  IO.println s!"PASS: {crudAPI} CRUD public API cases"
  let crudCorpus ← crudCorpusTests
  IO.println s!"PASS: {crudCorpus} new CRUD examples (50 per category) parsed, certified, and round-tripped"
  let relationalParsing ← relationalParsingTests
  IO.println s!"PASS: {relationalParsing} relational parser and round-trip cases"
  let relationalValidation ← relationalValidationTests
  IO.println s!"PASS: {relationalValidation} join/group/type validity cases"
  let orderedAggregates ← orderedAggregateContractTests
  IO.println s!"PASS: {orderedAggregates} aggregate levels and ordered-set checks"
  let nested ← nestedValidationTests
  IO.println s!"PASS: {nested} nested query scope and certificate cases"
  let relationalCorpus ← relationalCorpusTests
  IO.println s!"PASS: {relationalCorpus} relational examples (50 per query class) certified and round-tripped"
  let industrialParsing ← industrialParsingTests
  IO.println s!"PASS: {industrialParsing} recursive CTE, UNION, and source-free parsing cases"
  let industrialValidation ← industrialValidationTests
  IO.println s!"PASS: {industrialValidation} recursive scope, compound type, and certificate cases"
  let industrialCorpus ← industrialCorpusTests
  IO.println s!"PASS: {industrialCorpus} industrial examples (50 per query class) certified and round-tripped"
  let industrialAPI ← industrialAPITests
  IO.println s!"PASS: {industrialAPI} industrial public API cases"
  let postgresParsing ← postgresParsingTests
  IO.println s!"PASS: {postgresParsing} PostgreSQL syntax, precedence, and AST round-trip checks"
  let postgresValidation ← postgresValidationTests
  IO.println s!"PASS: {postgresValidation} PostgreSQL type, grouping, and option validity checks"
  let postgresReturning ← postgresReturningTests
  IO.println s!"PASS: {postgresReturning} RETURNING mutation, projection, and API checks"
  let postgresCorpus ← postgresCorpusTests
  IO.println s!"PASS: {postgresCorpus} PostgreSQL examples (50 per feature class) certified and round-tripped"
  let advancedParsing ← advancedParsingTests
  IO.println s!"PASS: {advancedParsing} advanced parser, parameter identity, and round-trip checks"
  let advancedValidation ← advancedValidationTests
  IO.println s!"PASS: {advancedValidation} advanced query scope, type, and parameter checks"
  let advancedStatements ← advancedStatementTests
  IO.println s!"PASS: {advancedStatements} advanced mutation, DDL, catalog, and API checks"
  let advancedCorpus ← advancedCorpusTests
  IO.println s!"PASS: {advancedCorpus} advanced examples (50 per query class) certified and round-tripped"
  let contract ← selectContractTests
  IO.println s!"PASS: {contract} independent SELECT contract and assurance API checks"
  let render ← renderContractTests
  IO.println s!"PASS: {render} SELECT rendering, exact round-trip, binding-map, and corpus checks"
  let dialect ← dialectRenderingTests
  IO.println s!"PASS: {dialect} SQLite and PostgreSQL dialect rendering checks"
  let paginationRender ← paginationRenderingTests
  IO.println s!"PASS: {paginationRender} pagination rendering and parameter boundary checks"
  let paginationCorpus ← paginationCorpusTests
  IO.println s!"PASS: {paginationCorpus} synthetic/full-query and concrete/bounds-only pagination certificates"
  let extendedTypes ← extendedTypeRenderingTests
  IO.println s!"PASS: {extendedTypes} extended type syntax and rendering checks"
  let extendedTypeCorpus ← extendedTypeCorpusTests
  IO.println s!"PASS: {extendedTypeCorpus} exact-type synthetic SELECT certificates and rendering checks"
  let scalarForms ← scalarFormCorpusTests
  IO.println s!"PASS: {scalarForms} function/conditional full SELECT certificates and rendering checks"
  let scalarBoundaries ← scalarFormBoundaryTests
  IO.println s!"PASS: {scalarBoundaries} scalar signatures, parameter order, and syntax boundaries"
  let dispatch ← parserDispatchTests
  IO.println s!"PASS: {dispatch} default-parser special-form dispatch checks"
  let lockingRender ← lockingRenderingTests
  IO.println s!"PASS: {lockingRender} row-locking rendering and parameter-order checks"
  let lockingContract ← lockingContractTests
  IO.println s!"PASS: {lockingContract} row-locking validity and scope boundary checks"
  let lockingCorpus ← lockingCorpusTests
  IO.println s!"PASS: {lockingCorpus} row-locking full-query and renderer certificates"
  let joinContract ← joinContractTests
  IO.println s!"PASS: {joinContract} independent JOIN scope, nullability, and parameter checks"
  let joinCorpus ← joinCorpusTests
  IO.println s!"PASS: {joinCorpus} JOIN full-query and renderer certificates"
  let mergedJoinContract ← mergedJoinContractTests
  IO.println s!"PASS: {mergedJoinContract} USING/NATURAL namespace, type, and output-order checks"
  let usingCorpus ← usingCorpusTests
  IO.println s!"PASS: {usingCorpus} USING full-query and renderer certificates"
  let naturalCorpus ← naturalCorpusTests
  IO.println s!"PASS: {naturalCorpus} NATURAL full-query and renderer certificates"
  let derivedContract ← derivedContractTests
  IO.println s!"PASS: {derivedContract} nested derived-source scope and parameter checks"
  let derivedCorpus ← derivedCorpusTests
  IO.println s!"PASS: {derivedCorpus} derived-source full-query and renderer certificates"
  let arrayTypeContract ← arrayTypeContractTests
  IO.println s!"PASS: {arrayTypeContract} exact array type and parameter modifier checks"
  let arrayTypeCorpus ← arrayTypeCorpusTests
  IO.println s!"PASS: {arrayTypeCorpus} array type full-query and renderer certificates"
  let arrayTypeRendering ← arrayTypeRenderingTests
  IO.println s!"PASS: {arrayTypeRendering} array type parsing and rendering checks"
  let arrayConstructorContract ← arrayConstructorContractTests
  IO.println s!"PASS: {arrayConstructorContract} ARRAY construction validity and context checks"
  let arrayConstructorCorpus ← arrayConstructorCorpusTests
  IO.println s!"PASS: {arrayConstructorCorpus} ARRAY constructor full-query certificates"
  let arrayConstructorRendering ← arrayConstructorRenderingTests
  IO.println s!"PASS: {arrayConstructorRendering} ARRAY constructor parsing and rendering checks"
  let arrayQuantifiedContract ← arrayQuantifiedContractTests
  IO.println s!"PASS: {arrayQuantifiedContract} quantified array validity and operator checks"
  let arrayQuantifiedCorpus ← arrayQuantifiedCorpusTests
  IO.println s!"PASS: {arrayQuantifiedCorpus} quantified array full-query certificates"
  let arrayQuantifiedRendering ← arrayQuantifiedRenderingTests
  IO.println s!"PASS: {arrayQuantifiedRendering} quantified array parsing and rendering checks"
  let arraySubscriptContract ← arraySubscriptContractTests
  IO.println s!"PASS: {arraySubscriptContract} array subscript/slice validity and label checks"
  let arraySubscriptCorpus ← arraySubscriptCorpusTests
  IO.println s!"PASS: {arraySubscriptCorpus} array subscript/slice full-query certificates"
  let arraySubscriptRendering ← arraySubscriptRenderingTests
  IO.println s!"PASS: {arraySubscriptRendering} array subscript/slice parsing and rendering checks"
  let lateral ← lateralContractTests
  IO.println s!"PASS: {lateral} lateral and correlated binding checks"
  let rowComparisonContract ← rowComparisonContractTests
  IO.println s!"PASS: {rowComparisonContract} row comparison validity and operator checks"
  let rowComparisonCorpus ← rowComparisonCorpusTests
  IO.println s!"PASS: {rowComparisonCorpus} row comparison full-query certificates"
  let rowComparisonRendering ← rowComparisonRenderingTests
  IO.println s!"PASS: {rowComparisonRendering} row comparison parsing and rendering checks"
  let concatenationContract ← concatenationContractTests
  IO.println s!"PASS: {concatenationContract} concatenation validity and operator checks"
  let concatenationCorpus ← concatenationCorpusTests
  IO.println s!"PASS: {concatenationCorpus} concatenation full-query certificates"
  let concatenationRendering ← concatenationRenderingTests
  IO.println s!"PASS: {concatenationRendering} concatenation parsing and rendering checks"
  let patternMatchingContract ← patternMatchingContractTests
  IO.println s!"PASS: {patternMatchingContract} pattern matching validity and operator checks"
  let patternMatchingCorpus ← patternMatchingCorpusTests
  IO.println s!"PASS: {patternMatchingCorpus} pattern matching full-query certificates"
  let patternMatchingRendering ← patternMatchingRenderingTests
  IO.println s!"PASS: {patternMatchingRendering} pattern matching parsing and rendering checks"
  let jsonExtractionContract ← jsonExtractionContractTests
  IO.println s!"PASS: {jsonExtractionContract} JSON extraction validity and operator checks"
  let jsonExtractionCorpus ← jsonExtractionCorpusTests
  IO.println s!"PASS: {jsonExtractionCorpus} JSON extraction full-query certificates"
  let jsonExtractionConcrete ← jsonExtractionConcreteContractTests
  IO.println s!"PASS: {jsonExtractionConcrete} unchanged JSON extraction source certificates"
  let jsonExtractionRendering ← jsonExtractionRenderingTests
  IO.println s!"PASS: {jsonExtractionRendering} JSON extraction parsing and rendering checks"
  let jsonContainmentContract ← jsonContainmentContractTests
  IO.println s!"PASS: {jsonContainmentContract} JSONB containment validity and operator checks"
  let jsonContainmentCorpus ← jsonContainmentCorpusTests
  IO.println s!"PASS: {jsonContainmentCorpus} JSONB containment full-query certificates"
  let jsonContainmentConcrete ← jsonContainmentConcreteContractTests
  IO.println s!"PASS: {jsonContainmentConcrete} unchanged JSONB containment source certificates"
  let jsonContainmentRendering ← jsonContainmentRenderingTests
  IO.println s!"PASS: {jsonContainmentRendering} JSONB containment parsing and rendering checks"
  let arrayConcatenationContract ← arrayConcatenationContractTests
  IO.println s!"PASS: {arrayConcatenationContract} array concatenation validity and operator checks"
  let arrayConcatenationCorpus ← arrayConcatenationCorpusTests
  IO.println s!"PASS: {arrayConcatenationCorpus} array concatenation full-query certificates"
  let arrayConcatenationConcrete ← arrayConcatenationConcreteContractTests
  IO.println s!"PASS: {arrayConcatenationConcrete} unchanged array concatenation source certificates"
  let arrayConcatenationRendering ← arrayConcatenationRenderingTests
  IO.println s!"PASS: {arrayConcatenationRendering} array concatenation rendering checks"
  let arrayPredicateContract ← arrayPredicateContractTests
  IO.println s!"PASS: {arrayPredicateContract} array predicate validity and operator checks"
  let arrayPredicateCorpus ← arrayPredicateCorpusTests
  IO.println s!"PASS: {arrayPredicateCorpus} array predicate full-query certificates"
  let arrayPredicateConcrete ← arrayPredicateConcreteContractTests
  IO.println s!"PASS: {arrayPredicateConcrete} unchanged array predicate source certificates"
  let arrayPredicateRendering ← arrayPredicateRenderingTests
  IO.println s!"PASS: {arrayPredicateRendering} array predicate parsing and rendering checks"
  let extractContract ← extractContractTests
  IO.println s!"PASS: {extractContract} EXTRACT validity and signature checks"
  let extractCorpus ← extractCorpusTests
  IO.println s!"PASS: {extractCorpus} EXTRACT full-query certificates"
  let extractConcrete ← extractConcreteContractTests
  IO.println s!"PASS: {extractConcrete} unchanged EXTRACT source certificates"
  let extractRendering ← extractRenderingTests
  IO.println s!"PASS: {extractRendering} EXTRACT parsing and rendering checks"
  let intervalFieldsContract ← intervalFieldsContractTests
  IO.println s!"PASS: {intervalFieldsContract} interval field modifier and signature checks"
  let intervalFieldsCorpus ← intervalFieldsCorpusTests
  IO.println s!"PASS: {intervalFieldsCorpus} interval field full-query certificates"
  let intervalFieldsConcrete ← intervalFieldsConcreteContractTests
  IO.println s!"PASS: {intervalFieldsConcrete} unchanged interval field source judgments"
  let intervalFieldsRendering ← intervalFieldsRenderingTests
  IO.println s!"PASS: {intervalFieldsRendering} interval field parsing and rendering checks"
  let substringContract ← substringContractTests
  IO.println s!"PASS: {substringContract} SUBSTRING validity and signature checks"
  let substringCorpus ← substringCorpusTests
  IO.println s!"PASS: {substringCorpus} SUBSTRING full-query certificates"
  let substringConcrete ← substringConcreteContractTests
  IO.println s!"PASS: {substringConcrete} unchanged SUBSTRING source certificates"
  let substringRendering ← substringRenderingTests
  IO.println s!"PASS: {substringRendering} SUBSTRING parsing and rendering checks"
  let qualifiedNamesContract ← qualifiedNamesContractTests
  IO.println s!"PASS: {qualifiedNamesContract} qualified relation namespace checks"
  let qualifiedNamesCorpus ← qualifiedNamesCorpusTests
  IO.println s!"PASS: {qualifiedNamesCorpus} qualified relation full-query certificates"
  let qualifiedNamesConcrete ← qualifiedNamesConcreteRenderingTests
  IO.println s!"PASS: {qualifiedNamesConcrete} unchanged qualified source rendering certificates"
  let qualifiedNamesRendering ← qualifiedNamesRenderingTests
  IO.println s!"PASS: {qualifiedNamesRendering} qualified relation parsing and rendering checks"
  let jsonExistenceContract ← jsonExistenceContractTests
  IO.println s!"PASS: {jsonExistenceContract} JSONB existence validity and signature checks"
  let jsonExistenceCorpus ← jsonExistenceCorpusTests
  IO.println s!"PASS: {jsonExistenceCorpus} JSONB existence full-query certificates"
  let jsonExistenceConcrete ← jsonExistenceConcreteContractTests
  IO.println s!"PASS: {jsonExistenceConcrete} unchanged JSONB existence full-query certificates (all 50 rendered)"
  let jsonExistenceRendering ← jsonExistenceRenderingTests
  IO.println s!"PASS: {jsonExistenceRendering} JSONB existence parsing and rendering checks"
  let contextValuesContract ← contextValuesContractTests
  IO.println s!"PASS: {contextValuesContract} context values and NAME signature checks"
  let contextValuesCorpus ← contextValuesCorpusTests
  IO.println s!"PASS: {contextValuesCorpus} context-value full-query certificates"
  let contextValuesConcrete ← contextValuesConcreteContractTests
  IO.println s!"PASS: {contextValuesConcrete} unchanged context-value full-query certificates (all 50 rendered)"
  let contextValuesRendering ← contextValuesRenderingTests
  IO.println s!"PASS: {contextValuesRendering} context-value parsing and rendering checks"
  let namedArgumentsContract ← namedArgumentsContractTests
  IO.println s!"PASS: {namedArgumentsContract} named argument binding and default checks"
  let namedArgumentsCorpus ← namedArgumentsCorpusTests
  IO.println s!"PASS: {namedArgumentsCorpus} named/default call full-query certificates"
  let namedArgumentsConcrete ← namedArgumentsConcreteContractTests
  IO.println s!"PASS: {namedArgumentsConcrete} unchanged named-call full-query certificates (all 50 rendered)"
  let namedArgumentsRendering ← namedArgumentsRenderingTests
  IO.println s!"PASS: {namedArgumentsRendering} named-call parsing and rendering checks"
  let keywordFunctionsContract ← keywordFunctionsContractTests
  IO.println s!"PASS: {keywordFunctionsContract} keyword function signature and coercion checks"
  let keywordFunctionsCorpus ← keywordFunctionsCorpusTests
  IO.println s!"PASS: {keywordFunctionsCorpus} keyword function full-query certificates"
  let keywordFunctionsConcrete ← keywordFunctionsConcreteContractTests
  IO.println s!"PASS: {keywordFunctionsConcrete} unchanged keyword function certificates (all 50 rendered)"
  let keywordFunctionsRendering ← keywordFunctionsRenderingTests
  IO.println s!"PASS: {keywordFunctionsRendering} keyword function parsing and rendering checks"
  let nullPredicatesContract ← nullPredicatesContractTests
  IO.println s!"PASS: {nullPredicatesContract} NULL-aware scalar/row predicate checks"
  let nullPredicatesCorpus ← nullPredicatesCorpusTests
  IO.println s!"PASS: {nullPredicatesCorpus} NULL predicate full-query certificates"
  let nullPredicatesConcrete ← nullPredicatesConcreteContractTests
  IO.println s!"PASS: {nullPredicatesConcrete} unchanged NULL predicate certificates (all 100 rendered)"
  let nullPredicatesRendering ← nullPredicatesRenderingTests
  IO.println s!"PASS: {nullPredicatesRendering} NULL predicate parsing and rendering checks"
  let orderingConstants ← orderingConstantsContractTests
  IO.println s!"PASS: {orderingConstants} PostgreSQL ORDER BY constant classifications"
  let cteContract ← cteContractTests
  IO.println s!"PASS: {cteContract} CTE scope, typing and locking checks"
  let cteCorpus ← cteCorpusTests
  IO.println s!"PASS: {cteCorpus} CTE full-query certificates"
  let cteConcrete ← cteConcreteContractTests
  IO.println s!"PASS: {cteConcrete} unchanged closed CTE certificates (all 50 rendered)"
  let cteRendering ← cteRenderingTests
  IO.println s!"PASS: {cteRendering} CTE parsing and rendering checks"
  let setContract ← setOperationsContractTests
  IO.println s!"PASS: {setContract} set-operation type, scope and ordering checks"
  let setCorpus ← setOperationsCorpusTests
  IO.println s!"PASS: {setCorpus} authored set-operation full-query certificates"
  let setConcrete ← setOperationsConcreteContractTests
  IO.println s!"PASS: {setConcrete} unchanged set-operation certificates (all 150 rendered)"
  let setRendering ← setOperationsRenderingTests
  IO.println s!"PASS: {setRendering} set-operation parsing and rendering checks"
  let recursiveContract ← recursiveContractTests
  IO.println s!"PASS: {recursiveContract} recursive CTE type, scope and coverage checks"
  let recursiveCorpus ← recursiveCorpusTests
  IO.println s!"PASS: {recursiveCorpus} authored recursive CTE full-query certificates"
  let recursiveConcrete ← recursiveConcreteContractTests
  IO.println s!"PASS: {recursiveConcrete} unchanged recursive CTE certificates (all 50 rendered)"
  let recursiveRendering ← recursiveContractRenderingTests
  IO.println s!"PASS: {recursiveRendering} recursive CTE parsing and rendering checks"
  let boundaries ← boundaryContractTests
  IO.println s!"PASS: {boundaries} mixed IN, array limits and initial function lookup checks"
  let collationContract ← collationContractTests
  IO.println s!"PASS: {collationContract} independent collation environment and derivation checks"
  let collationCorpus ← collationCorpusTests
  IO.println s!"PASS: {collationCorpus} authored collation full-query certificates"
  let collationConcrete ← collationConcreteContractTests
  IO.println s!"PASS: {collationConcrete} unchanged collation certificates under declared snapshots"
  let collationRendering ← collationRenderingTests
  IO.println s!"PASS: {collationRendering} COLLATE parsing and rendering checks"
  runPostgresContracts
  IO.println "All tests passed. Lean proof examples compiled successfully."

end SQLean.Tests
