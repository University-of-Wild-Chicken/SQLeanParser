import SQLean.RoutinePropertyContract.Standalone
import SQLean.EventTriggerContract.Registration
import SQLean.InitialCatalog.StandaloneUtility
import SQLean.SelectContract.TableSourceLookup
import SQLean.SelectContract.SystemSources
import SQLean.PrivilegeContract.Lookup
import SQLean.TransactionControl.EmptyInventory
import SQLean.HandlerContract.Bootstrap
import SQLean.PLpgSQL.InlineTypes
import SQLean.ForeignTableContract.ServerLookup
import SQLean.SelectContract.WindowSources
import SQLean.TypeDefinitionContract.Transitions
import SQLean.ConversionContract.Transitions
import SQLean.PreparedMaterialization.Projection
import SQLean.PLpgSQL.InlineCatalog
import SQLean.SelectContract.ScalarOperands
import SQLean.SchemaMoveContract.Transitions
import SQLean.MaintenanceContract.Catalog
import SQLean.CatalogObjectContract.Transitions
import SQLean.OperatorObjectContract.Transitions
import SQLean.ReplicationContract.Transitions
import SQLean.OpFamilyContract.Transitions
import SQLean.CallContract.Transitions
import SQLean.SearchDefinitionContract.Bindings
import SQLean.SelectContract.CallBindings
import SQLean.SelectContract.TypeBindings
import SQLean.CollationDefinitionContract.Bindings
import SQLean.RoleContract.Transitions
import SQLean.ObjectOwnerContract.Transitions
import SQLean.MaterializationContract.Transitions
import SQLean.ForeignContract.WrapperTransitions
import SQLean.WrittenDomainContract.Transitions
import SQLean.RoutineContract.MembershipExecution
import SQLean.AggregateContract.Resolution
import SQLean.PLpgSQL.RowEntry
import SQLean.PLpgSQL.RowCalls
import SQLean.PLpgSQL.SeriesPlanning
import SQLean.PLpgSQL.SeriesBounds
import SQLean.PLpgSQL.SequenceCache
import SQLean.PLpgSQL.ScanPlanning
import SQLean.PLpgSQL.ForeachEntry
import SQLean.PLpgSQL.CompositeTransfer
import SQLean.PLpgSQL.CompositeNumeric
import SQLean.PLpgSQL.AggregateCalls
import SQLean.PLpgSQL.CompositeInto
import SQLean.PLpgSQL.InputBinding
import SQLean.PLpgSQL.ScalarHelper
import SQLean.PLpgSQL.ScalarPlanning
import SQLean.PLpgSQL.ValueEntry
import SQLean.PLpgSQL.DomainCalls
import SQLean.PLpgSQL.DomainPlanning
import SQLean.PLpgSQL.LocalEntry
import SQLean.PLpgSQL.DeclarationLookup
import SQLean.PLpgSQL.DelayedCompilation
import SQLean.PLpgSQL.SiteEntry
import SQLean.PLpgSQL.CollationInspection
import SQLean.PLpgSQL.DynamicInvocationContext
import SQLean.PLpgSQL.CommandInvocation
import SQLean.PLpgSQL.ZeroReturn
import SQLean.PLpgSQL.SessionFailures
import SQLean.PLpgSQL.ViewInspections
import SQLean.PLpgSQL.PreparedParameters
import SQLean.RoutineContract.SQLInputs
import SQLean.RoutineContract.SQLNextval
import SQLean.RoutineContract.SQLInstallation
import SQLean.RoutineContract.SQLDeclarationExclusions
import SQLean.RoutineContract.SQLCallee
import SQLean.RoutineContract.SQLParameterResult
import SQLean.RoutineContract.SQLFilteredRows
import SQLean.RoutineContract.SQLRowConstructor
import SQLean.RoutineContract.SQLSignature
import SQLean.RoutineContract.SQLSignatureActions
import SQLean.RoutineContract.NamespaceSignature
import SQLean.PLpgSQL.FreshRegistration
import SQLean.PLpgSQL.CreationActions
import SQLean.PLpgSQL.SignatureActions
import SQLean.PLpgSQL.RegisteredCall
import SQLean.RoutineContract.SignatureInventory
import SQLean.RoutineContract.PolymorphicObligation
import SQLean.RoutineContract.InitialFamily
import SQLean.RoutineContract.EntryFamily
import SQLean.PLpgSQL.InitialInlineType
import SQLean.RoutineContract.UnknownArguments
import SQLean.RoutineContract.PositionalArguments
import SQLean.RoutineContract.MixedValues
import SQLean.RoutineContract.SearchPath
import SQLean.RoutineContract.ConcreteInvocation
import SQLean.RoutineContract.InputCalls
import SQLean.RoutineContract.TargetList
import SQLean.RoutineContract.RegistryTargets
import SQLean.RoutineContract.TableCalls
import SQLean.RoutineContract.PolymorphicViewCalls
import SQLean.RoutineContract.PolymorphicAggregateCalls
import SQLean.RoutineContract.HelperCalls
import SQLean.RoutineContract.NamedRangeCalls
import SQLean.RoutineContract.NumericRangeCalls
import SQLean.RoutineContract.PolymorphicExplain
import SQLean.RoutineContract.StockCall
import SQLean.RoutineContract.ProcedureSlots
import SQLean.RoutineContract.RecordCall
import SQLean.RoutineContract.DeclaredRange
import SQLean.RoutineContract.RangeProjection
import SQLean.RoutineContract.RangeFilters
import SQLean.RoutineContract.RangeOrder
import SQLean.RoutineContract.RangeDistinctOn
import SQLean.RoutineContract.RangeGrouping
import SQLean.RoutineContract.RangeAggregates
import SQLean.RoutineContract.RangePagination
import SQLean.RoutineContract.TargetCall
import SQLean.PLpgSQL.TargetCall
import SQLean.InitialCatalog.SignatureObligation
import SQLean.PLpgSQL.SignatureEntry
import SQLean.PostgresScript
import SQLean.RecordContract
import SQLean.LateralContract.Refutation
import SQLean.SuppliedScopes
import SQLean.SuppliedAnalysis
import SQLean.PrivilegeCall.Checker
import SQLean.AggregateProjection
import SQLean.AggregateAnalysis
import SQLean.RoutineContract.InitialCatalog
import SQLean.RoutineContract.Invocation
import SQLean.InitialCatalog.ExtensionSQL
import SQLean.InitialCatalog.ExtensionEntry
import SQLean.InitialCatalog.IsolationCatalog
import SQLean.InitialCatalog.IsolationCalls
import SQLean.InitialCatalog.IsolationUtility
import SQLean.PLpgSQL.IsolationBlock
import SQLean.PLpgSQL.IsolationDynamic
import SQLean.PLpgSQL.IsolationSession
import SQLean.PLpgSQL.IsolationToast
import SQLean.PLpgSQL.IsolationTrigger
import SQLean.InitialCatalog.GuardedDefinitions
import SQLean.RoutineContract.CatalogSQL
import SQLean.RoutineContract.FinalProjection
import SQLean.RoutineContract.LiteralResult
import SQLean.RoutineContract.ReadOnly
import SQLean.RoutineContract.LocalSettings
import SQLean.PLpgSQL.LocalValue
import SQLean.PLpgSQL.AssignmentEntry
import SQLean.PLpgSQL.TriggerSite
import SQLean.PLpgSQL.TriggerPrograms
import SQLean.PLpgSQL.TriggerAnchor
import SQLean.PLpgSQL.TriggerBranch
import SQLean.PLpgSQL.TriggerTransfer
import SQLean.PLpgSQL.TriggerFallthrough
import SQLean.PLpgSQL.ControlEntry
import SQLean.PLpgSQL.InvocationFlow
import SQLean.RoutineContract.InformationSQL
import SQLean.InitialCatalog.Settings
import SQLean.InitialCatalog.PreparedQueries
import SQLean.RoutineContract.CompositeArguments
import SQLean.InitialCatalog.Recursive
import SQLean.InitialCatalog.Creation
import SQLean.InitialCatalog.ExternalRegistration
import SQLean.InitialCatalog.RoutineOptions
import SQLean.InitialCatalog.UnexpandedModule
import SQLean.InitialCatalog.SQLBodies
import SQLean.InitialCatalog.Roles
import SQLean.InitialCatalog.RoleRegistration
import SQLean.InitialCatalog.RoleDefaults
import SQLean.EventTriggerContract.Prerequisites
import SQLean.TriggerContract.Prerequisites
import SQLean.TriggerContract.TargetLookup
import SQLean.InitialCatalog.SchemaChildren
import SQLean.InitialCatalog.EarlyUtility
import SQLean.InitialCatalog.DescribedTable
import SQLean.InitialCatalog.Session
import SQLean.InitialCatalog.SystemProtection
import SQLean.InitialCatalog.MaintenanceLookup
import SQLean.InitialCatalog.UtilityState
import SQLean.InitialCatalog.UtilityNamespace
import SQLean.InitialCatalog.UtilityDestinations
import SQLean.InitialCatalog.StandaloneDestinations
import SQLean.InitialCatalog.StandaloneObjects
import SQLean.InitialCatalog.StandaloneRoutines
import SQLean.InitialCatalog.StandaloneOperators
import SQLean.InitialCatalog.ControlSequences
import SQLean.InitialCatalog.ControlConversions
import SQLean.InitialCatalog.ControlSettings
import SQLean.InitialCatalog.ControlTables
import SQLean.InitialCatalog.ControlQueries
import SQLean.InitialCatalog.ControlAddresses
import SQLean.InitialCatalog.ControlPrincipals
import SQLean.InitialCatalog.ControlDefinitions
import SQLean.InitialCatalog.ContextQueries
import SQLean.InitialCatalog.QueryAnalysis
import SQLean.InitialCatalog.SessionQueries
import SQLean.InitialCatalog.SessionParameters
import SQLean.InitialCatalog.DomainMetadata
import SQLean.InitialCatalog.RoutineAnalysis
import SQLean.InitialCatalog.RoleSettingsAnalysis
import SQLean.InitialCatalog.CallableAnalysis
import SQLean.InitialCatalog.LocaleAnalysis
import SQLean.InitialCatalog.NamespaceAnalysis
import SQLean.InitialCatalog.RoutineEntry
import SQLean.InitialCatalog.ResourceAnalysis
import SQLean.InitialCatalog.ChannelAnalysis
import SQLean.InitialCatalog.StockDestinationAnalysis
import SQLean.InitialCatalog.PublisherAnalysis
import SQLean.InitialCatalog.PublisherEntry
import SQLean.InitialCatalog.TableAnalysis
import SQLean.InitialCatalog.MaintenanceAnalysis
import SQLean.InitialCatalog.RelationAnalysis
import SQLean.InitialCatalog.TargetAnalysis
import SQLean.PLpgSQL.InlineAnalysis
import SQLean.InitialCatalog.ContextCommands
import SQLean.InitialCatalog.ContextRoutines
import SQLean.InitialCatalog.ContextSession
import SQLean.InitialCatalog.SessionExecution
import SQLean.InitialCatalog.ControlBodies
import SQLean.InitialCatalog.ControlRecords
import SQLean.InitialCatalog.StandaloneDDL
import SQLean.InitialCatalog.StandaloneCallable
import SQLean.InitialCatalog.StandaloneCalls
import SQLean.PLpgSQL.StandaloneEntry
import SQLean.InitialCatalog.AddressLookup
import SQLean.InitialCatalog.SearchStock
import SQLean.InitialCatalog.SnowballCreate
import SQLean.InitialCatalog.SnowballHandler
import SQLean.InitialCatalog.StockPrivileges
import SQLean.InitialCatalog.InternalCreation
import SQLean.InitialCatalog.InstalledDomain
import SQLean.InitialCatalog.SettingsRule
import SQLean.InitialCatalog.ArrayBody
import SQLean.InitialCatalog.ExtensionRoutine
import SQLean.InitialCatalog.ExtensionProperty
import SQLean.InitialCatalog.ExtensionOpClass
import SQLean.InitialCatalog.ExtensionOperator
import SQLean.InitialCatalog.InstalledLanguage
import SQLean.InitialCatalog.InstalledSql
import SQLean.InitialCatalog.SystemView
import SQLean.InitialCatalog.DefinitionLookup
import SQLean.InitialCatalog.RoleRoutineLookup
import SQLean.InitialCatalog.CastLookup
import SQLean.InitialCatalog.RoleEditLookup
import SQLean.InitialCatalog.SourceLookup
import SQLean.InitialCatalog.DescribeLookup
import SQLean.InitialCatalog.ObjectVisibility
import SQLean.InitialCatalog.BodyLookup
import SQLean.CursorContract.Standalone
import SQLean.InitialCatalog.StandaloneDefinition
import SQLean.InitialCatalog.SchemaMaterialization
import SQLean.SelectContract.ExpressionResolution
import SQLean.InitialCatalog.Procedure
import SQLean.ReplicationContract.Prerequisites
import SQLean.ReplicationContract.PublicationTargets
import SQLean.InitialCatalog.Replication
import SQLean.InitialCatalog.Standalone
import SQLean.InitialCatalog.Foreign
import SQLean.ForeignContract.Named
import SQLean.HandlerContract.Prerequisites
import SQLean.ForeignContract.Prerequisites
import SQLean.ForeignContract.MappingActions
import SQLean.ForeignContract.ServerActions
import SQLean.InitialCatalog.Definitions
import SQLean.InitialCatalog.Access
import SQLean.InitialCatalog.Operators
import SQLean.InitialCatalog.OperatorDDL
import SQLean.InitialCatalog.CreateTable
import SQLean.DDLContract.CreationRequirementJson
import SQLean.DDLContract.IsolatedCreate
import SQLean.DDLContract.IsolatedRegistration
import SQLean.DDLContract.StandalonePlacement
import SQLean.DDLContract.DeclarationActions
import SQLean.DDLContract.CreationLookup
import SQLean.DDLContract.CopyRequirement
import SQLean.DDLContract.TableSources
import SQLean.DDLContract.TableCopyEffects
import SQLean.InitialCatalog.Objects
import SQLean.InitialCatalog.ObjectAlterations
import SQLean.MaintenanceContract.Targets
import SQLean.InitialCatalog.Descriptions
import SQLean.MaintenanceContract.Prerequisites
import SQLean.MaintenanceContract.TargetLookup
import SQLean.InitialCatalog.Administration
import SQLean.InitialCatalog.Transfer
import SQLean.QueryClauseExclusions
import SQLean.InitialCatalog.MaterializationRegistration
import SQLean.InitialCatalog.SeriesPopulation
import SQLean.InitialCatalog.DestinationAnalysis
import SQLean.InitialCatalog.QueryRegistration
import SQLean.InitialCatalog.Functions
import SQLean.InitialCatalog.QueryObligations
import SQLean.InitialCatalog.CallResolution
import SQLean.InitialCatalog.TableCalls
import SQLean.InitialCatalog.Xml
import SQLean.InitialCatalog.CollatedSelect
import SQLean.InitialCatalog.SystemRelations
import SQLean.InitialCatalog.CatalogSelect
import SQLean.InitialCatalog.QueryScopes
import SQLean.InitialCatalog.CallContexts
import SQLean.InitialCatalog.Callable
import SQLean.DefinitionPrerequisiteJson
import SQLean.CallableDefinitionContract.Actions
import SQLean.ObjectPrerequisites
import SQLean.SchemaMoveContract.PrerequisiteJson
import SQLean.PrivilegePrerequisites
import SQLean.ExtendedPrivilegeContract.Actions
import SQLean.PrivilegeTarget.Checker
import SQLean.DefaultPrivilegePrerequisites
import SQLean.DefaultPrivilegeContract.Actions
import SQLean.DomainPrerequisiteJson
import SQLean.InitialCatalog.CheckedCalls
import SQLean.InitialCatalog.ScalarOperators
import SQLean.InitialCatalog.ScalarCalls
import SQLean.BoundaryContract
import SQLean.SuppliedBoundary
import SQLean.SuppliedUtility
import SQLean.SuppliedCatalogChecks
import SQLean.SuppliedCall
import SQLean.VisibleScalar.Composition
import SQLean.VisibleScalar.Body
import SQLean.VisibleScalar.RowResult
import SQLean.SelectContract.DependencyLookup
import SQLean.SelectContract.ScopedLookup
import SQLean.NominalContract.CastLookup
import SQLean.SelectContract.StockCallLookup
import SQLean.SelectContract.SearchProjection
import SQLean.SelectContract.SearchBinding
import SQLean.SelectContract.CatalogProjection
import SQLean.SelectContract.RangeProjection
import SQLean.SelectContract.FunctionProjection
import SQLean.SelectContract.CallActions
import SQLean.SelectContract.CallResolution
import SQLean.SelectContract.RangeActions
import SQLean.ExtensionContract.PackageActions
import SQLean.SystemConfigContract.FileActions
import SQLean.LanguageRoutineContract.ExternalActions
import SQLean.SelectContract.ExtensionProjection
import SQLean.SelectContract.CastActions
import SQLean.SelectContract.TypeProjection
import SQLean.SelectContract.RequirementLookup
import SQLean.SelectContract.JointLookup
import SQLean.SelectContract.RequiredCallLookup
import SQLean.InitialCatalog.ScalarBoundaries
import SQLean.InitialCatalog.QueryChild
import SQLean.InitialCatalog.LookupInputs
import SQLean.InitialCatalog.WindowCall
import SQLean.SuppliedSeries
import SQLean.SuppliedSubquery
import SQLean.SuppliedWindow
import SQLean.SuppliedField
import SQLean.RoutineContract.InitialExecution
import SQLean.RoutineContract.SessionExecution
import SQLean.RoutineContract.SQLSessionProjection
import SQLean.PLpgSQL.Initial
import SQLean.PLpgSQL.BodyDefect
import SQLean.PLpgSQL.BodyTransfer
import SQLean.PLpgSQL.InitialValidator
import SQLean.PLpgSQL.StandaloneInvocation
import SQLean.PLpgSQL.DomainEntry
import SQLean.PLpgSQL.CompositeArgument
import SQLean.PLpgSQL.ScalarArgument
import SQLean.PLpgSQL.InlineEntry
import SQLean.PLpgSQL.InlinePolling
import SQLean.PLpgSQL.SchemaEntry
import SQLean.PLpgSQL.DiagnosticTarget
import SQLean.PLpgSQL.RowInvocation
import SQLean.PLpgSQL.CompositeReturn
import SQLean.PLpgSQL.DescriptorInvocation
import SQLean.PLpgSQL.InitialUtilities
import SQLean.PLpgSQL.BodyEffects
import SQLean.PLpgSQL.RowArray
import SQLean.PLpgSQL.RowDynamic
import SQLean.PLpgSQL.BodyDynamic
import SQLean.PLpgSQL.EntryFlow
import SQLean.PLpgSQL.CommandBinding
import SQLean.PLpgSQL.ScalarQueries
import SQLean.PLpgSQL.CommandArguments
import SQLean.PLpgSQL.DynamicInto
import SQLean.PLpgSQL.DynamicRows
import SQLean.PLpgSQL.DynamicAnalysis
import SQLean.PLpgSQL.DynamicFor
import SQLean.PLpgSQL.RaiseInvocation
import SQLean.SystemAttributeContract.Checker
import SQLean.RoutineContract.AliasProjection
import SQLean.PLpgSQL.SessionCommand
import SQLean.PLpgSQL.StockRelations
import SQLean.PLpgSQL.CatalogInvocation
import SQLean.PLpgSQL.CatalogUse
import SQLean.PostgresGrammar.TypedModes.Report
import SQLean
import SQLean.PLpgSQL.SourceEntry
import SQLean.PLpgSQL.ConcreteEntry
import SQLean.PLpgSQL.RecordAlternatives
import SQLean.PLpgSQL.HandledField
import SQLean.PLpgSQL.BackendPolling
import SQLean.PLpgSQL.CalleeSites
import SQLean.PLpgSQL.EntryFacts
import SQLean.PLpgSQL.QueryTypeLimit
import SQLean.PLpgSQL.TypeResolution
import SQLean.PLpgSQL.ConversionRetry
import SQLean.PLpgSQL.SuppliedResolution
import SQLean.PLpgSQL.CursorEntry
import SQLean.PLpgSQL.CursorTransfer
import SQLean.PLpgSQL.DatabaseLocale
import SQLean.PLpgSQL.PartitionBlock
import SQLean.PLpgSQL.PartitionTree
import SQLean.PLpgSQL.StoredIndexDrop
import SQLean.PLpgSQL.TemporaryPlan
import SQLean.PLpgSQL.TemporaryInsert
import SQLean.PLpgSQL.TemporaryRandom
import SQLean.PLpgSQL.TransitionPlan
import SQLean.PLpgSQL.TruncateLog
import SQLean.PLpgSQL.CurrentOwner
import SQLean.PLpgSQL.InlinePopulation
import SQLean.PLpgSQL.ServerCommands
import SQLean.PLpgSQL.ResolvedLocals
import SQLean.PLpgSQL.NominalInvocation
import SQLean.PLpgSQL.DomainRegistration
import SQLean.PLpgSQL.RowRegistration
import SQLean.PLpgSQL.RegistryRegistration
import SQLean.PLpgSQL.CompositeRegistration
import SQLean.PLpgSQL.PolymorphicEntry
import SQLean.PLpgSQL.PolymorphicReturn
import SQLean.PLpgSQL.PolymorphicConstruction
import SQLean.PLpgSQL.PolymorphicProjection
import SQLean.PLpgSQL.PolymorphicOperator
import SQLean.PLpgSQL.ClosedQuery
import SQLean.SchemaJson
import SQLean.SelectContract.ProfileJson
import SQLean.SelectContract.SearchObject
import SQLean.RoutineContract.TriggerJson
import SQLean.BackendEffectContract.Checker
import SQLean.PgCatalogContract.Checker
import SQLean.OrderedAggregateContract
import SQLean.PgCatalogContract.Json
import SQLean.SystemViewContract.Checker
import SQLean.SystemViewContract.Json
import SQLean.AggregateContract.Checker
import SQLean.GroupingContract
import SQLean.GucContract.Json
import SQLean.SessionGucContract.Checker
import SQLean.DestinationPrerequisites
import SQLean.DestinationLookup
import SQLean.DestinationRegistration
import SQLean.DestinationExecution
import SQLean.DestinationSources
import SQLean.TransactionPrerequisites
import SQLean.TransactionControl.Actions
import SQLean.TransactionControl.LockActions
import SQLean.SessionGucContract.Stock
import SQLean.SessionGucContract.ModePlan
import SQLean.SessionGucContract.IdentityActions
import SQLean.SchemaPrerequisites
import SQLean.SchemaOuterChildren
import SQLean.SchemaExclusions
import SQLean.SchemaCreation.Checker
import SQLean.SchemaRelationTargets
import SQLean.PreparedContract.Report
import SQLean.TruncateContract.SchemaJson
import SQLean.TransactionReport
import SQLean.TransactionModes
import SQLean.TransactionControl.Json
import SQLean.CursorContract.Report
import SQLean.CursorContract.Portals
import SQLean.CursorContract.ScanJson
import SQLean.CursorContract.Session
import SQLean.CursorContract.DependencyLookup
import SQLean.IndexInferenceContract.Json
import SQLean.IndexDefinitionContract.Json
import SQLean.StoredItemJson
import SQLean.IndexContract.Lookup
import SQLean.StoredTarget.Checker
import SQLean.IndexContract.Json
import SQLean.IndexContract.Checker
import SQLean.RoutineDropContract.Prerequisites
import SQLean.RoutineDropContract.Actions
import SQLean.ObjectDropContract.Lookup
import SQLean.ObjectDropContract.GraphReuse
import SQLean.ObjectDropContract.EffectJson
import SQLean.ClosedDrop.Checker
import SQLean.CatalogObjectContract.Lookup
import SQLean.CatalogObjectContract.Conversion
import SQLean.CatalogObjectContract.Dependencies
import SQLean.SchemaMoveContract.Relocation
import SQLean.EnumContract.Prerequisites
import SQLean.EnumContract.Actions
import SQLean.StructuredTypeContract.Prerequisites
import SQLean.SystemConfigContract.Prerequisites
import SQLean.CopyContract.Prerequisites
import SQLean.CopyContract.FieldChecker
import SQLean.PLMutationRows.Checker
import SQLean.PLLoopRows.Checker
import SQLean.PLQualifiedRows.Checker
import SQLean.PLScopedDestinations.Checker
import SQLean.CopyContract.TargetLookup
import SQLean.CallContract.RemovalJson
import SQLean.CallContract.Prerequisites
import SQLean.CallContract.Json
import SQLean.RuleContract.Prerequisites
import SQLean.RulePolicyTarget.Checker
import SQLean.CallContract.Checker
import SQLean.SearchDefinitionContract.Prerequisites
import SQLean.TextSearchContract.Prerequisites
import SQLean.OperatorObjectContract.Json
import SQLean.OperatorObjectContract.Prerequisites
import SQLean.RowPolicyContract.Prerequisites
import SQLean.OpFamilyContract.Json
import SQLean.OperatorFamilyDefinitionContract.PrerequisiteJson
import SQLean.ForeignTableContract.Json
import SQLean.ForeignTableContract.Prerequisites
import SQLean.ForeignTableContract.Creation
import SQLean.RelationAlterContract.Json
import SQLean.RelationRuleLookup
import SQLean.RelationIdentityLookup
import SQLean.RenameContract.Lookup
import SQLean.ClosedObjectTarget.Checker
import SQLean.RelationAlterContract.RequirementJson
import SQLean.ClosedAlter.Checker
import SQLean.MutationTreeContract.Checker
import SQLean.MergeFieldContract.Checker
import SQLean.WrittenDomainContract.Json
import SQLean.TypeDefinitionContract.Json
import SQLean.TypeDefinitionContract.CompositeCreation
import SQLean.MaterializationContract.Json
import SQLean.ConversionContract.Json
import SQLean.ConversionContract.RequirementJson
import SQLean.ExtensionContract.Json
import SQLean.ExtensionContract.Placement
import SQLean.ExtensionContract.Addresses
import SQLean.ExtensionContract.PrerequisiteJson
import SQLean.TablespaceContract.Json
import SQLean.TablespaceContract.PrerequisiteJson
import SQLean.CommentContract.Json
import SQLean.CommentContract.PrerequisiteJson
import SQLean.DefaultPrivilegeContract.Json
import SQLean.SequenceContract.Json
import SQLean.SequenceContract.PrerequisiteJson
import SQLean.SequenceContract.TargetLookup
import SQLean.SequenceContract.Lookup
import SQLean.SequenceContract.CreationJson
import SQLean.StatisticsContract.Json
import SQLean.RowPolicyContract.Json
import SQLean.CompositeContract.Json
import SQLean.CollationVersionContract.Json
import SQLean.LibraryLoadContract.Prerequisites
import SQLean.CollationPrerequisiteJson
import SQLean.LibraryLoadContract.Json
import SQLean.LanguageRoutineContract.PLBindings
import SQLean.LanguageRoutineContract.Prerequisites
import SQLean.LanguageRoutineContract.Json
import SQLean.RoutinePropertyContract.Prerequisites
import SQLean.RoutinePropertyContract.Projection
import SQLean.RoutinePropertyContract.Owners
import SQLean.RoutinePropertyContract.PlannerFacts
import SQLean.RoutinePropertyContract.Json
import SQLean.AlterObjectContract.Prerequisites
import SQLean.AlterObjectContract.Json
import SQLean.OwnershipContract.Json
import SQLean.OwnershipContract.PrerequisiteJson
import SQLean.PrivilegeContract.Json
import SQLean.RoleContract.Json
import SQLean.RoleContract.PrerequisiteJson
import SQLean.RoleContract.Owners
import SQLean.RoleContract.CatalogIdentities
import SQLean.RoleContract.DatabaseActions
import SQLean.RoleContract.MembershipActions
import SQLean.RoleContract.SessionAccess
import SQLean.RoleContract.CreationJson
import SQLean.RoleContract.RemovalJson
import SQLean.PrivilegeContract.Partial
import SQLean.PrivilegeContract.OwnerRevocations
import SQLean.PrivilegeContract.Authority
import SQLean.PrivilegeContract.Symbolic
import SQLean.PrivilegeContract.DirectActions
import SQLean.PrivilegeContract.Scope
import SQLean.PrivilegeContract.ColumnAuthority
import SQLean.UtilityAccess
import SQLean.DatabaseContract.PrerequisiteJson
import SQLean.SchemaContract.Json
import SQLean.SchemaContract.Checker
import SQLean.ViewContract.Json
import SQLean.ViewDefinitionContract.Json
import SQLean.PostgresGrammar.Report
import Lean.Data.Json

open SQLean
open Lean (toJson)

private def usage : String :=
  "Usage: sqlean [--ast] [--schema schema.json] [--param-types int,text] [--postgres] [--assurance contract|checked|syntax] [--render-assurance identity|postgres|sqlite] [--max-depth N] [--file query.sql | SQL]\n\
   Parse one SELECT, INSERT, UPDATE, or DELETE, or CREATE/ALTER/DROP TABLE.\n\
   With no SQL or --file, read stdin.\n\
   --ast                  Print the public Lean AST\n\
   --schema schema.json   Also certify table/column resolution and types\n\
   --guc-state FILE        Effective Boolean GUC settings and reset values for standalone commands\n\
   --tablespace-state FILE  Cluster tablespaces and storage clearance for tablespace DDL\n\
   --comment-state FILE    Object addresses, physical columns and comments for COMMENT ON\n\
   --sequence-state FILE   Sequence counters, ownership dependencies and effective schema privileges\n\
   --prepared-state FILE   Prepared statement registry for contract or checked (default empty)\n\
   --transaction-state FILE  Session state for transaction contract/checked reports (default idle)\n\
   --param-types TYPES    Parameter types in position order (int,text,bool,real; suffix ? permits NULL)\n\
   --postgres             Render anonymous ? parameters as PostgreSQL $n\n\
   --postgres-typed       Emit a typed PostgreSQL script or fragment report\n\
   --postgres-grammar     Emit a pinned PostgreSQL 16 grammar certificate report\n\
   --mode NAME            Grammar mode: default, type-name, plpgsql-expr, plpgsql-assign1/2/3\n\
   --max-transitions N    PostgreSQL grammar LR transition budget (default 1000000)\n\
   --assurance LEVEL      Emit a JSON assurance report (contract, checked, or syntax)\n\
   --render-assurance MODE  Emit checked SELECT serialization and parameter-map JSON\n\
   --max-depth N          SELECT assurance depth budget (default 1024; zero is inconclusive)\n\
   --help                 Show this help\n"

private structure Options where
  ast : Bool := false
  schemaFile : Option String := none
  transactionState : Option String := none
  gucState : Option String := none
  preparedState : Option String := none
  sequenceState : Option String := none
  commentState : Option String := none
  tablespaceState : Option String := none
  queryFile : Option String := none
  source : Option String := none
  help : Bool := false
  parameterTypes : Option String := none
  postgres : Bool := false
  assurance : Option Assurance.Level := none
  renderAssurance : Option RenderContract.Profile := none
  maxDepth : Option Nat := none
  postgresTyped : Bool := false
  postgresGrammar : Bool := false
  grammarMode : Option PostgresGrammar.RawParseMode := none
  maxTransitions : Option Nat := none

private def parseArgs : List String → Options → Except String Options
  | [], options => pure options
  | "--help" :: rest, options => parseArgs rest { options with help := true }
  | "--ast" :: rest, options => parseArgs rest { options with ast := true }
  | "--postgres" :: rest, options => parseArgs rest { options with postgres := true }
  | "--postgres-typed" :: rest, options => parseArgs rest {options with postgresTyped := true}
  | "--postgres-grammar" :: rest, options => parseArgs rest { options with postgresGrammar := true }
  | "--mode" :: name :: rest, options => do
      if options.grammarMode.isSome then throw "--mode may only be specified once"
      let some mode := PostgresGrammar.RawParseMode.ofString? name | throw s!"unknown grammar mode: {name}"
      parseArgs rest { options with grammarMode := some mode }
  | "--max-transitions" :: value :: rest, options => do
      if options.maxTransitions.isSome then throw "--max-transitions may only be specified once"
      let some fuel := value.toNat? | throw "--max-transitions requires a nonnegative integer"
      parseArgs rest { options with maxTransitions := some fuel }
  | "--render-assurance" :: mode :: rest, options => do
      if options.renderAssurance.isSome then throw "--render-assurance may only be specified once"
      let profile ← match mode with
        | "identity" => pure RenderContract.Profile.identityV01
        | "postgres" => pure .postgres16V01
        | "sqlite" => pure .sqliteV01
        | _ => throw "--render-assurance requires identity, postgres, or sqlite"
      parseArgs rest { options with renderAssurance := some profile }
  | "--assurance" :: level :: rest, options => do
      if options.assurance.isSome then throw "--assurance may only be specified once"
      let level ← match level with
        | "contract" => pure Assurance.Level.declarative
        | "checked" => pure .executable
        | "syntax" => pure .syntax
        | _ => throw "--assurance requires contract, checked, or syntax"
      parseArgs rest { options with assurance := some level }
  | "--max-depth" :: value :: rest, options => do
      if options.maxDepth.isSome then throw "--max-depth may only be specified once"
      let some depth := value.toNat? | throw "--max-depth requires a nonnegative integer"
      parseArgs rest { options with maxDepth := some depth }
  | "--param-types" :: types :: rest, options =>
      if options.parameterTypes.isSome then throw "--param-types may only be specified once"
      else parseArgs rest { options with parameterTypes := some types }
  | "--guc-state" :: path :: rest, options =>
      if options.gucState.isSome then throw "--guc-state may only be specified once"
      else parseArgs rest {options with gucState := some path}
  | "--guc-state" :: [], _ => throw "--guc-state requires a path"
  | "--tablespace-state" :: path :: rest, options =>
      if options.tablespaceState.isSome then throw "--tablespace-state may only be specified once"
      else parseArgs rest {options with tablespaceState := some path}
  | "--tablespace-state" :: [], _ => throw "--tablespace-state requires a path"
  | "--comment-state" :: path :: rest, options =>
      if options.commentState.isSome then throw "--comment-state may only be specified once"
      else parseArgs rest {options with commentState := some path}
  | "--comment-state" :: [], _ => throw "--comment-state requires a path"
  | "--sequence-state" :: path :: rest, options =>
      if options.sequenceState.isSome then throw "--sequence-state may only be specified once"
      else parseArgs rest {options with sequenceState := some path}
  | "--sequence-state" :: [], _ => throw "--sequence-state requires a path"
  | "--prepared-state" :: path :: rest, options =>
      if options.preparedState.isSome then throw "--prepared-state may only be specified once"
      else parseArgs rest { options with preparedState := some path }
  | "--prepared-state" :: [], _ => throw "--prepared-state requires a path"
  | "--transaction-state" :: path :: rest, options =>
      if options.transactionState.isSome then throw "--transaction-state may only be specified once"
      else parseArgs rest { options with transactionState := some path }
  | "--transaction-state" :: [], _ => throw "--transaction-state requires a path"
  | "--schema" :: path :: rest, options =>
      if options.schemaFile.isSome then throw "--schema may only be specified once"
      else parseArgs rest { options with schemaFile := some path }
  | "--file" :: path :: rest, options =>
      if options.queryFile.isSome || options.source.isSome then
        throw "supply exactly one SQL argument or --file"
      else parseArgs rest { options with queryFile := some path }
  | "--schema" :: [], _ => throw "--schema requires a path"
  | "--assurance" :: [], _ => throw "--assurance requires contract, checked, or syntax"
  | "--render-assurance" :: [], _ => throw "--render-assurance requires identity, postgres, or sqlite"
  | "--max-depth" :: [], _ => throw "--max-depth requires a nonnegative integer"
  | "--max-transitions" :: [], _ => throw "--max-transitions requires a nonnegative integer"
  | "--mode" :: [], _ => throw "--mode requires a grammar mode name"
  | "--param-types" :: [], _ => throw "--param-types requires comma-separated types"
  | "--file" :: [], _ => throw "--file requires a path"
  | arg :: rest, options =>
      if arg.startsWith "--" then throw s!"unknown option: {arg}"
      else if options.source.isSome || options.queryFile.isSome then
        throw "supply one quoted SQL argument or --file"
      else parseArgs rest { options with source := some arg }

private def validateOptions (options : Options) : Except String Options := do
  if options.postgresTyped && (options.postgresGrammar || options.ast || options.postgres ||
      options.assurance.isSome || options.renderAssurance.isSome) then
    throw "--postgres-typed is its own typed syntax and static report"
  if options.postgresGrammar &&
      (options.ast || options.postgres || options.assurance.isSome || options.renderAssurance.isSome ||
       options.schemaFile.isSome || options.parameterTypes.isSome || options.maxDepth.isSome) then
    throw "--postgres-grammar is a separate grammar/source report; incompatible validation/output option"
  if options.tablespaceState.isSome && !(options.assurance == some .declarative || options.assurance == some .executable) then
    throw "--tablespace-state requires --assurance contract or checked"
  if options.commentState.isSome && !(options.assurance == some .declarative || options.assurance == some .executable) then
    throw "--comment-state requires --assurance contract or checked"
  if options.sequenceState.isSome && !(options.assurance == some .declarative || options.assurance == some .executable) then
    throw "--sequence-state requires --assurance contract or checked"
  if options.gucState.isSome && options.assurance != some .declarative then
    throw "--guc-state requires --assurance contract"
  if options.preparedState.isSome && !(options.assurance == some .declarative || options.assurance == some .executable) then
    throw "--prepared-state requires --assurance contract or checked"
  if options.transactionState.isSome && !(options.assurance == some .declarative || options.assurance == some .executable) then
    throw "--transaction-state requires --assurance contract or checked"
  if options.maxTransitions.isSome && !(options.postgresGrammar || options.postgresTyped) then
    throw "--max-transitions requires --postgres-grammar"
  if options.grammarMode.isSome && !(options.postgresGrammar || options.postgresTyped) then
    throw "--mode requires --postgres-grammar"
  if options.renderAssurance.isSome &&
      (options.assurance.isSome || options.ast || options.postgres ||
       options.schemaFile.isSome || options.parameterTypes.isSome) then
    throw "--render-assurance cannot be combined with validation or other output modes"
  if options.assurance.isSome && (options.ast || options.postgres) then
    throw "--assurance emits JSON and cannot be combined with --ast or --postgres"
  if options.maxDepth.isSome && options.renderAssurance.isNone && !options.postgresTyped &&
      (options.assurance.isNone || options.assurance == some .syntax) then
    throw "--max-depth requires --assurance contract/checked or --render-assurance"
  pure options

private def bindingMapJson (entry : RenderContract.BindingMapEntry) : Lean.Json :=
  let (style, index) := match entry.source with
    | .numbered n => ("numbered", n) | .anonymous n => ("anonymous", n)
  Lean.Json.mkObj [
    ("source", Lean.Json.mkObj [("style", toJson style), ("index", toJson index)]),
    ("target", toJson entry.target)]

private inductive RenderFamily where
  | query | utility | transaction | twoPhase
  deriving BEq

private def reportRender (profile : RenderContract.Profile) (status : String)
    (sql : Option String := none) (parameterMap : List RenderContract.BindingMapEntry := [])
    (diagnostic : Option RenderContract.Diagnostic := none) (family : RenderFamily := .query) : IO UInt32 := do
  let utility := family == .utility
  let transaction := family == .transaction || family == .twoPhase
  let mut fields := [
    ("assurance", toJson "checked-roundtrip"),
    ("profile", toJson (if utility then "sqlean-pg16-utility-render-v0.1" else if transaction then "sqlean-pg16-transaction-render-v0.1" else profile.name)),
    ("mode", toJson profile.mode), ("status", toJson status),
    ("evidence", toJson (if status == "rendered" then "checked-instance" else "none")),
    ("rendererVersion", toJson "0.2"),
    ("semanticPreservation", toJson false),
    ("assumptions", toJson (if utility || transaction then ["PostgreSQL 16, UTF-8, standard_conforming_strings=on, NAMEDATALEN=64"]
      else profile.assumptions)),
    ("trustedFoundations", toJson ["Lean kernel", "propext", "Classical.choice", "Quot.sound",
      "Lean compiler/runtime for executable reports"]),
    ("scope", toJson (if utility then "PostgreSQL utility AST serialization" else if transaction then "PostgreSQL transaction AST serialization"
      else "SELECT AST serialization; independent target semantics not established"))]
  if let some sql := sql then
    fields := fields ++ [
      ("sql", toJson sql), ("parameterMap", .arr (parameterMap.map bindingMapJson).toArray),
      ("theorems", toJson (if utility then ["SQLean.UtilityRendering.Certificate.roundTrip",
        "SQLean.UtilityRendering.Certificate.canonical", "SQLean.UtilityRendering.postgres_eq_identity"]
        else if family == .twoPhase then ["SQLean.TransactionRendering.TwoPhase.Certificate.roundTrip",
          "SQLean.TransactionRendering.TwoPhase.Certificate.canonical", "SQLean.TransactionRendering.TwoPhase.postgres_eq_identity"]
        else if transaction then ["SQLean.TransactionRendering.Certificate.roundTrip",
          "SQLean.TransactionRendering.Certificate.canonical", "SQLean.TransactionRendering.postgres_eq_identity"]
        else ["SQLean.RenderContract.check_roundTrip",
        "SQLean.RenderContract.check_admissible", "SQLean.RenderContract.check_canonical",
        "SQLean.RenderContract.render_expected_stable",
        "SQLean.RenderContract.Certificate.parameter_slots_injective",
        "SQLean.RenderContract.Certificate.parameter_map_complete",
        "SQLean.RenderContract.Certificate.transport_preserves"]))]
  if let some diagnostic := diagnostic then
    fields := fields ++ [("diagnostic", Lean.Json.mkObj [
      ("code", toJson diagnostic.code), ("message", toJson diagnostic.message)])]
  IO.println (Lean.Json.mkObj fields).compress
  pure (match status with
    | "rendered" => 0 | "unsupported" => 3 | "inconclusive" => 4 | _ => 1)

private def runRenderAssurance (options : Options) (profile : RenderContract.Profile)
    (source : String) : IO UInt32 := do
  let parsed := if profile == .sqliteV01 then Advanced.parseSQLite source else Advanced.parse source
  let statement ← match parsed with
    | .ok statement => pure statement
    | .error error =>
        return ← reportRender profile "invalid" none [] (some ⟨"input.parse", toString error⟩)
  match statement with
  | .utility command =>
    if options.maxDepth == some 0 then
      return ← reportRender profile "inconclusive" none [] (some ⟨"resource.depth", "zero statement budget"⟩) .utility
    match UtilityRendering.check command with
    | .error message => reportRender profile "invalid" none [] (some ⟨"utility.render", message⟩) .utility
    | .ok certificate => reportRender profile "rendered" (some certificate.sql) [] none .utility
  | .transaction command =>
    if options.maxDepth == some 0 then
      return ← reportRender profile "inconclusive" none [] (some ⟨"resource.depth", "zero statement budget"⟩) .transaction
    match TransactionRendering.check command with
    | .error message => reportRender profile "invalid" none [] (some ⟨"transaction.render", message⟩) .transaction
    | .ok certificate => reportRender profile "rendered" (some certificate.sql) [] none .transaction
  | .twoPhase command =>
    if options.maxDepth == some 0 then
      return ← reportRender profile "inconclusive" none [] (some ⟨"resource.depth", "zero statement budget"⟩) .twoPhase
    match TransactionRendering.TwoPhase.check command with
    | .error message => reportRender profile "invalid" none [] (some ⟨"transaction.render", message⟩) .twoPhase
    | .ok certificate => reportRender profile "rendered" (some certificate.sql) [] none .twoPhase
  | .query query =>
    match RenderContract.check profile query (options.maxDepth.getD 1024) with
    | .ok certificate => reportRender profile "rendered" (some certificate.sql) certificate.parameterMap
    | .error failure => reportRender profile failure.status none [] (some failure.diagnostic)
  | _ => reportRender profile "unsupported" none [] (some ⟨"coverage.statement", "the rendering contract covers SELECT statements"⟩)

private def diagnosticJson (diagnostic : SelectContract.Diagnostic) : Lean.Json :=
  Lean.Json.mkObj [("code", toJson diagnostic.code), ("message", toJson diagnostic.message)]

-- Unmodified bpchar is different from the declaration CHAR (which implies
-- length one). Output metadata must preserve that distinction recursively.
private def contractSqlTypeName : SelectContract.ScalarType → String
  | .char [] => "bpchar"
  | .catalogAtom .internalChar => "\"char\""
  | .catalogAtom atom => atom.name
  | .array element => contractSqlTypeName element ++ "[]"
  | type => type.dataType.toSql.toLower.replace ", " ","

private def contractColumnJson (column : SelectContract.OutputColumn) : Lean.Json :=
  let name := match column.type.base with
    | .int32 => "int32" | .text => "text" | .bool => "bool"
    | type => contractSqlTypeName type
  Lean.Json.mkObj [("name", toJson column.name), ("type", toJson name),
    ("nullable", toJson column.type.nullable)]

private def expandedTypeName : SqlType → String
  | .int => "int" | .text => "text" | .bool => "bool" | .real => "real"
  | .opaque name => name.name
  | .nullable base => expandedTypeName base
  | .array element => expandedTypeName element ++ "[]"

private def expandedColumnJson (column : ColumnDef) : Lean.Json :=
  let name := expandedTypeName column.type.base
  Lean.Json.mkObj [("name", toJson column.name), ("type", toJson name),
    ("nullable", toJson column.type.isNullable)]

private def ddlTableJson (table : Advanced.CatalogTable) : Lean.Json :=
  let columns := table.columns.map fun column =>
    Lean.Json.mkObj ([("name", toJson column.name), ("type", toJson column.type.toSql),
      ("nullable", toJson (column.nullable.getD true)), ("primaryKey", toJson column.primaryKey),
      ("unique", toJson column.unique)] ++ column.defaultValue.toList.map
        (fun value => ("default", toJson value.toSql)))
  Lean.Json.mkObj [("name", toJson table.name), ("schema", toJson table.schema),
    ("exposeUnqualified", toJson table.exposeUnqualified), ("columns", toJson columns),
    ("primaryKey", toJson table.primaryKey), ("uniqueKeys", toJson table.uniqueKeys),
    ("namedKeys", Lean.Json.mkObj (table.namedKeys.map (fun (name, keys) => (name, toJson keys)))),
    ("columnCollations", toJson (table.columnCollations.map (fun (col, id) =>
      Lean.Json.mkObj [("column", toJson col), ("collation", toJson id.label)])))]

private def ddlCatalogJson (catalog : Advanced.Catalog) (schemaSource : String) : Lean.Json :=
  let collations := ((Lean.Json.parse schemaSource).bind (·.getObjVal? "collations")).toOption
  Lean.Json.mkObj ([("tables", toJson (catalog.map ddlTableJson))] ++
    collations.toList.map (fun snapshot => ("collations", snapshot)))

private structure AssuranceReply where
  result : Lean.Json
  exitCode : UInt32
  /-- Carry the inline compiler's chosen context through the typed script
  wrapper, including successful compilation followed by a body decision. -/
  initialInline : Bool := false

private def optionError (message : String) : AssuranceReply :=
  {result := Lean.Json.mkObj [("status","option-error"),("message",toJson message)],exitCode := 2}

private def report (level : Assurance.Level) (status : String)
    (columns : Option (List Lean.Json) := none) (diagnostic : Option SelectContract.Diagnostic := none)
    (catalogUnchanged : Bool := false)
    (collations : Option (List (Option String)) := none) (profileName : Option String := none)
    (externalConditions : List String := []) (outputCatalog : Option Lean.Json := none)
    (extraFields : List (String × Lean.Json) := []) : IO AssuranceReply := do
  let profile := match level with
    | .declarative => SelectContract.Profile.basicV37.name
    | .executable => "sqlean-expanded-v0"
    | .syntax => "sqlean-syntax-v0"
  let evidence := match status with
    | "valid" => "declarative-derivation" | "checked" => "checker-acceptance"
    | "parsed" => "parsed-ast" | _ => "none"
  let mut fields := [("assurance", toJson level.name), ("status", toJson status),
    ("profile", toJson (profileName.getD profile)), ("evidence", toJson evidence)]
  if let some columns := columns then
    fields := fields ++ [("outputColumns", .arr columns.toArray),
      ("typePrecision", toJson (if level == .declarative then "exact" else "family"))]
  if let some collations := collations then
    fields := fields ++ [("outputCollations", toJson collations)]
  if let some diagnostic := diagnostic then fields := fields ++ [("diagnostic", diagnosticJson diagnostic)]
  fields := fields ++ extraFields
  if !externalConditions.isEmpty then fields := fields ++ [("externalConditions", toJson externalConditions)]
  if let some after := outputCatalog then
    fields := fields ++ [("catalogUnchanged", toJson catalogUnchanged), ("outputCatalog", after)]
  else if catalogUnchanged then fields := fields ++ [("catalogUnchanged", toJson true)]
  let exitCode : UInt32 := match status with
    | "valid" | "checked" | "parsed" => 0
    | "unsupported" => 3 | "inconclusive" => 4 | _ => 1
  return {result := Lean.Json.mkObj fields,exitCode}

private def reportCteRows? (level : Assurance.Level) (profile : SelectContract.Profile) (cat : Advanced.Catalog)
    (params : SelectContract.ParameterEnv) (snap : Option NominalContract.Snapshot) (q : Advanced.Query) (fuel : Nat) : IO (Option AssuranceReply) := do
  let .ok c := CTERowsContract.check profile cat params snap q fuel | return none
  some <$> report level "valid" (some (c.output.map contractColumnJson)) none true
    (some (c.output.map (fun col => col.collation.map CollationId.label))) CTERowsContract.profileName
    ["WITH names are bound in lexical order. Built-in array expansion, grouped row descriptors and effective relation visibility use the supplied catalogs. Runtime row counts and privileges are external."]

private def registeredFieldJson : CatalogStatementContract.Rows.Field → Lean.Json
  | .ordinary c => contractColumnJson c
  | .named c => NominalContract.Column.toJson c
  | .void name nullable => Lean.Json.mkObj [("name",toJson name),("type",toJson "void"),("nullable",toJson nullable)]

private def nominalFallback? (level : Assurance.Level) (profile : SelectContract.Profile)
    (catalog : Advanced.Catalog) (params : SelectContract.ParameterEnv) (schema : String)
    (snapshot : NominalContract.Snapshot) (stmt : Advanced.Statement) (fuel : Nat)
    (name : Option String) : IO (Option AssuranceReply) := do
  unless params.isEmpty do return none
  let .ok fields := (Lean.Json.parse schema).bind Lean.Json.getObj? | return none
  unless fields.toList.all (fun f => ["tables","typeCatalog"].contains f.1) do return none
  let state ← match stmt with
    | .query q =>
      match WithContract.Nominal.checkReadOnly? profile snapshot catalog q fuel with
      | some (.accepted _ c) =>
        return some (← report level "valid" (some (c.output.map registeredFieldJson)) none true
          (some (c.output.map (fun col => col.collation.map CollationId.label))) name NominalContract.reportConditions)
      | some (.refused _ code _) => pure code
      | none => return none
    | _ =>
      let some cert := WithContract.Nominal.Refusal.check? profile snapshot catalog stmt fuel | return none
      pure cert.val
  some <$> report level (if level == .declarative then "invalid" else "rejected") none
    (some (WithContract.Nominal.Refusal.diagnostic state))
    (profileName := name) (externalConditions :=
      "The supplied base tables are complete and mutation targets are writable. Function, operator and cast lookup uses stock PostgreSQL 16 definitions."
        :: NominalContract.reportConditions)

private def reportCatalogStatement? (level : Assurance.Level) (profile : SelectContract.Profile)
    (catalog : Advanced.Catalog) (params : SelectContract.ParameterEnv) (schemaSource : String)
    (stmt : Advanced.Statement) (fuel : Nat) : IO (Option AssuranceReply) := do
  unless CatalogStatementContract.applies catalog params do return none
  let p := CatalogStatementContract.profileName
  match NominalContract.decode? schemaSource with
  | .ok none => return none
  | .error err => some <$> report level "invalid" none (some ⟨"environment.type_catalog", err⟩) (profileName := p)
  | .ok (some snapshot) =>
    if let .query q := stmt then
      if CatalogStatementContract.Rows.handles catalog q then
        match CatalogStatementContract.Rows.check profile snapshot catalog params q fuel with
        | .ok cert =>
          let fields := cert.output.map registeredFieldJson
          return some (← report level "valid" (some fields) none true
            (some (cert.output.map (fun c => c.collation.map CollationId.label))) p NominalContract.reportConditions)
        | .error (.invalid d) => return some (← report level "invalid" none (some d) (profileName := p))
        | .error (.unsupported d) => return some (← report level "unsupported" none (some d) (profileName := p))
        | .error (.inconclusive d) => return some (← report level "inconclusive" none (some d) (profileName := p))
    if stmt matches .insert _ then
      match IndexInferenceContract.decode schemaSource with
      | .error err => return some (← report level "invalid" none (some ⟨"environment.index_inference",err⟩) (profileName := IndexInferenceContract.profileName))
      | .ok (some indexes) =>
        if let .ok _ := IndexInferenceContract.check profile snapshot catalog params indexes stmt then
          return some (← report level "valid" (some []) none true (some []) IndexInferenceContract.profileName
            ["Array elements are projected in lockstep with NULL padding. Function identities and eligible unique index predicates come from the supplied PostgreSQL catalog. Stored values, permissions, triggers and row constraints are external."])
      | .ok none => pure ()
    if WithContract.Nominal.handlesStandalone catalog stmt then
      if let .ok cert := WithContract.Nominal.checkStandalone profile snapshot catalog params stmt fuel then
        let fields := cert.output.map registeredFieldJson
        return some (← report level "valid" (some fields) none true
          (some (cert.output.map (fun c => c.collation.map CollationId.label))) p
          ("Targets are writable base tables without generated or identity columns. Stored values, assignment overflow, constraints, permissions, triggers and execution are external." :: NominalContract.reportConditions))
    match CatalogStatementContract.check profile snapshot catalog params stmt fuel with
    | .ok cert =>
      let conditions := if stmt matches .query _ then NominalContract.reportConditions else
        "Mutations target writable base tables. Immediate unconditional unique keys, stored rows, privileges, triggers and execution are external conditions." :: NominalContract.reportConditions
      some <$> report level "valid" (some (cert.output.map contractColumnJson)) none true
        (some (cert.output.map (fun c => c.collation.map CollationId.label))) p conditions
    | .error (.invalid d) => some <$> report level "invalid" none (some d) (profileName := p)
    | .error (.unsupported d) =>
      if let .query q := stmt then
        if let some code ← reportCteRows? level profile catalog params (some snapshot) q fuel then return some code
      if d.code == "column_type" then
        if let some result ← nominalFallback? level profile catalog params schemaSource snapshot stmt fuel p then
          return some result
      some <$> report level "unsupported" none (some d) (profileName := p)
    | .error (.inconclusive d) => some <$> report level "inconclusive" none (some d) (profileName := p)

private def reportNestedAggregate? (level : Assurance.Level) (profile : SelectContract.Profile)
    (catalog : Advanced.Catalog) (params : SelectContract.ParameterEnv) (query : Advanced.Query) (fuel : Nat) : IO (Option AssuranceReply) := do
  if params.isEmpty then
    if let some failure := NestedAggregateContract.refute? profile catalog query fuel then
      return some (← report level (if level == .declarative then "invalid" else "rejected") none
        (some ⟨"postgresql." ++ failure.val,"The nested aggregate comparison fails namespace, width or grouping checks"⟩)
        (profileName := some NestedAggregateContract.profileName)
        (externalConditions := ["The supplied table namespaces and stock aggregate signatures determine the comparison."])
        (extraFields := [("refutation",toJson "nested-aggregate-comparison")]))
  let .ok c := NestedAggregateContract.check profile catalog params query fuel | return none
  some <$> report level (if level == .declarative then "valid" else "checked") (some (c.output.map contractColumnJson)) none true
    (some (c.output.map (fun col => col.collation.map CollationId.label))) NestedAggregateContract.profileName
    ["Built-in scalar aggregates use the supplied relation types and collations. Lexical scopes determine correlated predicate bindings. Runtime scalar-subquery cardinality, arithmetic overflow and data values are external."]

private def reportWindow (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
    (params : SelectContract.ParameterEnv) (query : Advanced.Query) (fuel : Nat) : IO AssuranceReply := do
  let name := some WindowContract.profileName
  match WindowContract.check profile catalog params query fuel with
  | .ok cert =>
    report level (if level == .declarative then "valid" else "checked") (some (cert.output.map contractColumnJson)) none true
      (some (cert.output.map (fun c => c.collation.map CollationId.label))) name
      ["Window and aggregate names, comparisons and in_range support functions resolve to their stock pg_catalog definitions. Peer order and evaluated frame offsets depend on input values."]
  | .error (.invalid d) => report level (if level == .declarative then "invalid" else "rejected") none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportAggregate (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
    (params : SelectContract.ParameterEnv) (query : Advanced.Query) (fuel : Nat) : IO AssuranceReply := do
  let p := AggregateContract.profileName
  match AggregateContract.check profile catalog params query fuel with
  | .ok cert =>
    return ← report level (if level == .declarative then "valid" else "checked") (some (cert.output.map contractColumnJson)) none true
      (some (cert.output.map (fun c => c.collation.map CollationId.label))) p
      ["Aggregate names resolve to the PostgreSQL built-ins. Runtime overflow and expression evaluation depend on actual input values."]
  | .error f =>
    if level == .declarative then
      if let some code ← reportNestedAggregate? level profile catalog params query fuel then return code
    match f with
    | .invalid d => report level (if level == .declarative then "invalid" else "rejected") none (some d) (profileName := p)
    | .unsupported d => report level "unsupported" none (some d) (profileName := p)
    | .inconclusive d => report level "inconclusive" none (some d) (profileName := p)

private def reportCycleType? (level : Assurance.Level) (catalog : Advanced.Catalog)
    (schema : String) (query : Advanced.Query) (diagnostic : SelectContract.Diagnostic) :
    IO (Option AssuranceReply) := do
  unless diagnostic.code == "cycle_mark" do return none
  let .ok (some registry) := NominalContract.decode? schema | return none
  let some missing := NominalContract.Cycle.missing? registry catalog query | return none
  let status := if level == .declarative then "invalid" else "rejected"
  some <$> report level status none
    (some ⟨"postgresql.42704",s!"CYCLE constant type '{missing.name}' is not in the effective search path"⟩)
    (profileName := some NominalContract.Cycle.profileName)
    (externalConditions := ["The typeCatalog search path is effective and all listed namespaces are complete, including user-defined types and table row types."])

/-- This bridge takes the ordinary-table snapshot only. Do not erase
relation-kind annotations, view definitions or search-path overrides
when validating implicit columns and built-in return types. -/
private def ordinaryTablesOnly (schema : String) : Bool := Id.run do
  let .ok obj := (Lean.Json.parse schema).bind Lean.Json.getObj? | return false
  unless obj.toList.all (fun x => ["tables","collations"].contains x.1) do return false
  let some tables := obj.get? "tables" | return false
  let .ok rows := tables.getArr? | return false
  for row in rows do
    let .ok fields := row.getObj? | return false
    unless fields.toList.all (fun x => ["name","schema","exposeUnqualified","columns","uniqueKeys",
        "primaryKey","namedKeys","columnCollations"].contains x.1) do return false
    let .ok cols := (row.getObjVal? "columns").bind Lean.Json.getArr? | return false
    for column in cols do
      let .ok info := column.getObj? | return false
      unless info.toList.all (fun x => ["name","type","nullable","modifiers","default"].contains x.1) do return false
  return true

private def physicalConditions := [
  "The supplied tables are ordinary physical tables. Each schema-qualified table identity also names its own PostgreSQL composite type. Visible operators, casts and built-in types have stock PostgreSQL 16 identities."]

private def physicalCandidate (q : Advanced.Query) : Bool :=
  (SystemAttributeContract.plain? q).any (fun s =>
    s.source.isSome && s.items.any (fun i => i matches .expression (.column ..) _))

private def physicalColumn : SystemAttributeContract.Field → Lean.Json
  | .regular column => contractColumnJson column
  | .system _ label _ type nullable =>
    Lean.Json.mkObj [("name",toJson label),("type",toJson type.name),("nullable",toJson nullable)]
  | .composite schema table label nullable =>
    Lean.Json.mkObj [("name",toJson label),("type",toJson (quoteIdent schema ++ "." ++ quoteIdent table)),
      ("nullable",toJson nullable),("typeIdentity",Lean.Json.mkObj [("schema",toJson schema),
        ("name",toJson table),("array",toJson false)])]

private def reportPhysical? (level : Assurance.Level) (profile : SelectContract.Profile)
    (cat : Advanced.Catalog) (params : SelectContract.ParameterEnv) (schema : String)
    (q : Advanced.Query) (fuel : Nat) (d : SelectContract.Diagnostic) : IO (Option AssuranceReply) := do
  unless ["whole_row_reference","whole_row_function","system_column","relation_source"].contains d.code do
    return none
  unless ordinaryTablesOnly schema do
    -- In a bare projection over one table there are no function
    -- arguments or predicates. The physical checker accepts only an
    -- actual column, a system attribute or the relation itself.
    let ⟨.select ⟨[.expression (.column ..) _],some (.table ..),none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ := q | return none
    unless (VisibleScalar.decode schema).isSome do return none
    let .ok tables := Lean.Json.parse schema >>= (·.getObjVal? "tables") | return none
    unless ordinaryTablesOnly (Lean.Json.mkObj [("tables",tables)]).compress do return none
  let some c := SystemAttributeContract.check? fuel profile cat params q | return none
  let name := some "sqlean-pg16-base-projection-v0.1"
  match c.outcome with
  | .predicate state =>
    -- SQL routine arity is closed. A standalone query may still receive a bind signature.
    if state == "42P02" then return none
    let message := if state == "22P02" then "Invalid input syntax for type boolean" else "WHERE requires a Boolean expression"
    some <$> report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql." ++ state,message⟩) (profileName := name) (externalConditions := physicalConditions)
  | .hidden =>
    some <$> report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql.42703","The JOIN row has no such unqualified system column"⟩)
      (profileName := name) (externalConditions := physicalConditions)
  | .typed fields =>
    let collations := fields.map fun f => match f with
      | .regular col => col.collation.map CollationId.label
      | _ => none
    let attributes := fields.zipIdx.filterMap fun (f,i) => match f with
      | .system table _ attr t _ => some (Lean.Json.mkObj [("position",toJson (i+1)),
        ("schema",toJson table.schema),("table",toJson table.name),("name",toJson attr),("typeOid",toJson t.oidNumber)])
      | _ => none
    some <$> report level (if level == .declarative then "valid" else "checked")
      (some (fields.map physicalColumn)) none true (some collations) name physicalConditions
      (extraFields := if attributes.isEmpty then [] else [("systemAttributes",toJson attributes)])

private def reportDerivedQuery? (level : Assurance.Level) (profile : SelectContract.Profile)
    (catalog : Advanced.Catalog) (params : SelectContract.ParameterEnv) (schema : String)
    (q : Advanced.Query) (fuel : Nat) (diagnostic : SelectContract.Diagnostic) :
    IO (Option AssuranceReply) := do
  unless DerivedQuery.applies diagnostic.code q do return none
  let .ok fields := (Lean.Json.parse schema).bind Lean.Json.getObj? | return none
  unless fields.toList.all (fun x => ["tables","collations"].contains x.1) do return none
  let name := some "sqlean-pg16-derived-query-v0.1"
  let rejected := if level == .declarative then "invalid" else "rejected"
  match DerivedQuery.check? fuel profile catalog params q with
  | none => return none
  | some (.forbidden ..) =>
    some <$> report level rejected none (some DerivedQuery.lockDiagnostic) (profileName := name)
  | some (.binding _ state _) =>
    some <$> report level rejected none (some (DerivedQuery.bindingDiagnostic state)) (profileName := name)
  | some (.typed out _ plan _) =>
    let (conditions,extra) : List String × List (String × Lean.Json) := match plan with
      | .conditional =>
        (["A row mark reaches a nullable input. Planning depends on outer join reduction and may fail with SQLSTATE 0A000."],
         [("lockingPlan",Lean.Json.mkObj [("status","conditional"),("possibleSqlstate","0A000")])])
      | .nullable =>
        (["Parse and Describe succeed. Planning fails with SQLSTATE 0A000 because a row lock reaches the nullable side of an outer join."],
         [("lockingPlan",Lean.Json.mkObj [("status","blocked"),("sqlstate","0A000")])])
      | .unreferenced =>
        (["The unused read-only CTE is analyzed but omitted during planning. Its nullable-side row lock is never planned."],
         [("lockingPlan",Lean.Json.mkObj [("status","unreferenced"),("sqlstate","00000")])])
      | _ => ([],[])
    some <$> report level (if level == .declarative then "valid" else "checked")
      (some (out.map contractColumnJson)) none true
      (some (out.map (fun col => col.collation.map CollationId.label))) name
      (conditions ++ ["The supplied relations and stock operators determine the row descriptor. Privileges, row effects and lock acquisition are external."])
      (extraFields := extra)

private def reportQueryContract (level : Assurance.Level) (profile : SelectContract.Profile)
    (catalog : Advanced.Catalog) (params : SelectContract.ParameterEnv) (schemaSource : String)
    (query : Advanced.Query) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let failure (p : String) (f : SelectContract.Failure) := match f with
    | .invalid d => report level "invalid" none (some d) (profileName := p)
    | .unsupported d => report level "unsupported" none (some d) (profileName := p)
    | .inconclusive d => report level "inconclusive" none (some d) (profileName := p)
  if BackendEffectContract.handles query then
    let p := BackendEffectContract.profileName
    if ((Lean.Json.parse schemaSource).bind (·.getObjVal? "postgresSystemCatalog")).isOk then
      if let .error err := PgCatalogContract.decode schemaSource then return ← failure p err
    match BackendEffectContract.check fuel profile params query with
    | .error err => return ← failure p err
    | .ok c =>
      let col := Lean.Json.mkObj [("name",toJson c.label),("type",toJson "void"),("nullable",toJson true)]
      return ← report level "valid" (some [col]) none true (some [none]) p
        ["Function names resolve to the built-in pg_catalog signatures. The result has PostgreSQL pseudo-type void. Parameter values, lock acquisition, notification delivery and privileges are outside static analysis."]
  if PgCatalogContract.handles [] query then
    if let .ok registry := PgCatalogContract.decode schemaSource then
      if !PgCatalogContract.compatible registry catalog then
        return ← failure PgCatalogContract.profileName (SelectContract.unsupported "catalog_visibility"
          "Application and stock relation visibility declarations conflict")
  if PgCatalogContract.handles catalog query then
    let p := PgCatalogContract.profileName
    match PgCatalogContract.decode schemaSource with
    | .error err => return ← failure p err
    | .ok registry =>
      match PgCatalogContract.check profile registry catalog params query fuel with
      | .error err =>
        if PgCatalogContract.compatible registry catalog then
          if let some code ← reportCteRows? level profile registry.catalog params none query fuel then return code
        return ← failure p err
      | .ok cert =>
        return ← report level "valid" (some (cert.output.map contractColumnJson)) none true
          (some (cert.output.map fun col => col.collation.map CollationId.label)) p
          ["Relation metadata and effective visibility match the supplied PostgreSQL 16 snapshot. Privileges, backend state and execution are external."]
  if SystemViewContract.handles query then
    let p := SystemViewContract.profileName
    let checked : Except SelectContract.Failure (List SelectContract.OutputColumn × List String) := do
      if SystemViewContract.conflicts catalog then
        throw (SelectContract.unsupported "system_view_snapshot" "Application tables overlap the system view registry")
      let registry ← SystemViewContract.decode schemaSource
      let c ← SystemViewContract.check profile registry params query fuel
      let sqlTypes := (c.domains.zip c.output).map fun (pair : Option SystemViewContract.Domain × SelectContract.OutputColumn) =>
        match pair.1 with
        | some d => "information_schema." ++ d.name
        | none => contractSqlTypeName pair.2.type.base
      pure (c.output,sqlTypes)
    match checked with
    | .error f => return ← failure p f
    | .ok (output,sqlTypes) =>
      return ← report level "valid" (some (output.map contractColumnJson)) none true
        (some (output.map (fun c => c.collation.map CollationId.label))) p
        ["The stock information_schema views and domains match the supplied complete snapshot. Built-in operators apply to domain base values. Row visibility depends on server privileges."]
        (extraFields := [("sqlOutputTypes",toJson sqlTypes)])
  if SetReturningContract.handles query then
    let p := SetReturningContract.profileName
    match SetReturningContract.check fuel profile catalog params query with
    | .ok cert =>
      return ← report level "valid" (some (cert.output.map contractColumnJson)) none true
        (some (cert.output.map (fun c => c.collation.map CollationId.label))) p
        ["Built-in set-returning functions resolve in pg_catalog. The actual inputs determine the row count."]
    | .error f => return ← failure p f
  if CatalogStatementContract.Rows.handles catalog query then
    if let some code ← reportCatalogStatement? level profile catalog params schemaSource (.query query) fuel then return code
  if AggregateContract.handles query then return ← reportAggregate level profile catalog params query fuel
  if WindowContract.routes profile catalog params query fuel then
    return ← reportWindow level profile catalog params query fuel
  if NominalContract.applies query then
    let p := NominalContract.profileName
    match NominalContract.decode? schemaSource with
    | .error err => return ← failure p (.invalid ⟨"environment.type_catalog", err⟩)
    | .ok none =>
      if NominalContract.appliesIn none query then
        return ← failure p (.unsupported ⟨"type_catalog_missing", "Named casts require a declared type catalog"⟩)
    | .ok (some s) =>
      if NominalContract.appliesIn (some s) query then
        match NominalContract.check s params query fuel with
        | .error f => return ← failure p f
        | .ok cert =>
          return ← report level "valid" (some (cert.output.map NominalContract.Column.toJson)) none true
            (some (cert.output.map (fun _ => none))) p NominalContract.reportConditions
  if let some code ← reportCatalogStatement? level profile catalog params schemaSource (.query query) fuel then return code
  match Assurance.checkContract profile catalog params query fuel with
  | .valid certificate =>
    report level "valid" (some (certificate.output.map contractColumnJson)) none true
      (some (certificate.output.map (fun column => column.collation.map CollationId.label)))
  | .invalid diagnostic => report level "invalid" none (some diagnostic)
  | .unsupported diagnostic =>
    if ["aggregate","group_by"].contains diagnostic.code then
      if let some code ← reportNestedAggregate? level profile catalog params query fuel then return code
    if supplied then
      if let some reply ← reportCycleType? level catalog schemaSource query diagnostic then return reply
      if let some reply ← reportPhysical? level profile catalog params schemaSource query fuel diagnostic then
        return reply
      if let some reply ← reportDerivedQuery? level profile catalog params schemaSource query fuel diagnostic then
        return reply
    if CorrelatedContract.handles query && diagnostic.code == "subquery_correlation" then
      match CorrelatedContract.check profile catalog params query fuel with
      | .ok cert =>
        report level "valid" (some (cert.output.map contractColumnJson)) none true
          (some (cert.output.map (fun c => c.collation.map CollationId.label))) CorrelatedContract.profileName
          ["EXISTS checks its local SELECT target and searches the nearest lexical namespace for each correlated predicate reference."]
      | .error err => failure CorrelatedContract.profileName err
    else report level "unsupported" none (some diagnostic)
  | .inconclusive diagnostic => report level "inconclusive" none (some diagnostic)

private def reportUtility (level : Assurance.Level) (command : Advanced.UtilityStatement)
    (fuel : Nat) : IO AssuranceReply := do
  let profile := if level == .declarative then some UtilityContract.profileName else none
  if fuel == 0 then
    return ← report level "inconclusive" none (some ⟨"resource.depth", "zero statement budget"⟩) (profileName := profile)
  match UtilityContract.check command with
  | .error message =>
      report level (if level == .declarative then "invalid" else "rejected")
        none (some ⟨"utility.operands", message⟩) (profileName := profile)
  | .ok _ =>
      report level (if level == .declarative then "valid" else "checked") (some []) none false (some [])
        profile ["PostgreSQL 16, UTF-8, standard_conforming_strings=on, NAMEDATALEN=64, BLCKSZ=8192",
          "Privileges, transaction and session state, command effects and execution remain external."]

deriving instance Lean.FromJson, Lean.ToJson for PLpgSQL.ArrayAttribute
deriving instance Lean.FromJson, Lean.ToJson for PLpgSQL.ArrayInvocation

deriving instance Lean.FromJson, Lean.ToJson for PLpgSQL.HeapRelation

private def decodePLHeaps (schema : String) : Except String (List PLpgSQL.HeapRelation) := do
  let some raw := (← (← Lean.Json.parse schema).getObj?).get? "plpgsqlHeaps" | return []
  let heaps ← Lean.fromJson? raw
  unless toJson heaps == raw do throw "Unexpected PL/pgSQL heap inventory fields"
  return heaps

private def decodePLArrayInvocation (schema : String) : Except String (Option PLpgSQL.ArrayInvocation) := do
  let some raw := (← (← Lean.Json.parse schema).getObj?).get? "plpgsqlArrayInvocation" | return none
  let array ← Lean.fromJson? raw
  unless toJson array == raw do throw "Unexpected PL/pgSQL array invocation fields"
  return some array

private def decodeRoutineInvocation (schema : String) :
    Except String (Option (List SelectContract.ScalarType) × Option (NominalContract.Snapshot × Advanced.DataType)) := do
  let some raw := (← (← Lean.Json.parse schema).getObj?).get? "routineInvocationTypes" | return (none,none)
  let names : List String ← Lean.fromJson? raw
  let types ← names.mapM fun name => do
    let t ← (Advanced.parseDataType name).mapError toString
    unless decide (SelectContract.DataTypeWellFormed t) do throw "Invalid type modifier in routineInvocationTypes"
    return t
  if let [t] := types then
    if (RoutineContract.routineType t).isNone then
      if let some s ← NominalContract.decode? schema then
        unless decide (NominalContract.WellFormed s) do throw "Invalid typeCatalog for routine invocation"
        if let some ⟨.enumeration _,false⟩ := NominalContract.resolve s t then return (none,some (s,t))
  let oids ← types.mapM fun t => do
    let some oid := RoutineContract.routineType t | throw "Unrepresented invocation type"
    return oid.unmodified
  return (some oids,none)

private def decodePLCompositeRows (rows : Lean.Json) : Except String Advanced.Catalog := do
  for row in (← rows.getArr?) do
    let fields ← row.getObj?
    unless fields.contains "schema" && fields.toList.all (fun (k,_) =>
      ["schema","name","exposeUnqualified","columns"].contains k) do
      throw "Expected a schema-qualified composite type with its ordered attributes"
    for column in (← (← row.getObjVal? "columns").getArr?) do
      let props ← column.getObj?
      unless props.toList.all (fun (k,_) => ["name","type","modifiers","collation","nullable"].contains k) do
        throw "Unexpected composite attribute metadata"
      if let some value := props.get? "nullable" then
        unless ← value.getBool? do throw "Standalone composite attributes are nullable"
  let composites ← Advanced.parseCatalogJson (Lean.Json.mkObj [("tables", rows)]).compress
  unless composites.all (fun t => t.schema.isSome && t.columns.length ≤ 1600 &&
    (t.columns.map (·.name)).eraseDups.length == t.columns.length) &&
      (composites.map fun t => (t.schema,t.name)).eraseDups.length == composites.length do
    throw "Expected distinct composite type identities and nullable attributes"
  return composites

private def decodePLRowContext (source : String) : Except String (Advanced.Catalog × Option (List SelectContract.OutputColumn)) := do
  let obj ← (← Lean.Json.parse source).getObj?
  let types ← decodePLCompositeRows ((obj.get? "plpgsqlCompositeTypes").getD (.arr #[]))
  let some columns := obj.get? "plpgsqlExpectedRecord" | return (types,none)
  let row := Lean.Json.mkObj [("name","record"),("schema","pg_catalog"),("columns",columns)]
  let table ← decodePLCompositeRows (.arr #[row])
  let some fields := PLpgSQL.tableRow? table (some "pg_catalog") "record"
    | throw "Expected ordered record attributes with concrete PostgreSQL types"
  return (types,some fields)

private def plCaller (schema : String) (transactionPath : Option String) : IO (Except SelectContract.Failure PLpgSQL.Caller) := do
  let state : Except String TransactionContract.Environment ← match transactionPath with
    | none => pure (.ok default)
    | some path => do
      try pure (TransactionContract.Environment.decode (← IO.FS.readFile path))
      catch e => pure (.error e.toString)
  return do
    let env ← state.mapError (SelectContract.invalid "environment.transaction-state")
    let reg ← (CallContract.decodeRegistry schema).mapError fun
      | .metadata msg => SelectContract.invalid "environment.routineRegistry" msg
      | .unsupported msg => SelectContract.unsupported "routine_registry" msg
    let privileges ← (PrivilegeContract.decode schema).mapError (SelectContract.invalid "privilege.catalog")
    let objects ← (CatalogObjectContract.decode schema).mapError (SelectContract.invalid "object_address.catalog")
    let (compositeTypes,expectedRecord) ← (decodePLRowContext schema).mapError (SelectContract.invalid "plpgsql_composite_types")
    let array ← (decodePLArrayInvocation schema).mapError (SelectContract.invalid "plpgsql_array_invocation")
    let (routineInvocationTypes,enumInvocation) ← (decodeRoutineInvocation schema).mapError (SelectContract.invalid "environment.routineInvocationTypes")
    let heaps ← (decodePLHeaps schema).mapError (SelectContract.invalid "plpgsql_heaps")
    let foreign ← (ForeignContract.decode schema).mapError (SelectContract.invalid "foreign.catalog")
    let foreignTables ← (ForeignTableContract.decode schema).mapError (SelectContract.invalid "foreign_table.catalog")
    let extensions ← (ExtensionContract.decode schema).mapError (SelectContract.invalid "extension.catalog")
    let callables ← (CallableDefinitionContract.decode schema).mapError (SelectContract.invalid "callable.catalog")
    let routineCreation ← (CallContract.decodeCreation schema).mapError (SelectContract.invalid "routine_creation.catalog")
    let indexes ← (IndexContract.decodeState schema).mapError (SelectContract.invalid "index.catalog")
    let tableNamespace ← (DDLContract.SchemaCreate.decode schema).mapError (SelectContract.invalid "table_namespace.catalog")
    let views ← (ViewDefinitionContract.decode schema).mapError (SelectContract.invalid "view.catalog")
    let materialization ← (MaterializationContract.decode schema).mapError (SelectContract.invalid "materialization.catalog")
    let placement ← (PreparedMaterialization.decode schema).mapError (SelectContract.invalid "query_materialization.catalog")
    let settings ← (SessionGucContract.decode schema).mapError (SelectContract.invalid "guc.catalog")
    let strictMultiAssignment ← (do
      let obj ← (← Lean.Json.parse schema).getObj?
      if let some value := obj.get? "plpgsqlStrictMultiAssignment" then value.getBool? else pure false
      : Except String Bool).mapError (SelectContract.invalid "plpgsql_strict_multi_assignment")
    return {privileges, registry := reg, atomic := env.state != .idle, catalogObjects := objects, arrayInvocation := array, routineInvocationTypes, enumInvocation, heaps, settings, materialization, placement, indexes, foreign, foreignTables, extensions, callables, routineCreation, tableNamespace, views, strictMultiAssignment, compositeTypes, expectedRecord}

private def plCatalogStable (ctx : PLpgSQL.Caller) (body : Advanced.PLProgram) :=
  ctx.registry.isNone && ctx.catalogObjects.isNone && !PLpgSQL.containsTableEffect body.core

private def plExecutionConditions := "The compiled strict_multi_assignment error flag is supplied by plpgsqlStrictMultiAssignment (default false). Unqualified refcursor resolves to pg_catalog.refcursor. Portal names and scrollability are transaction-local execution inputs. Transaction termination requires a non-atomic DO or CALL chain outside an explicit transaction block. The supplied routineRegistry includes every visible candidate for referenced user functions and procedures, including any competing built-ins in the effective path. Callee privileges, body execution and side effects are external."

private def boundCommandConditions :=
  ["The supplied routineInvocationArguments, when used, are the complete evaluated inputs. The command uses those values and literal locals at its first execution.",
   "Stock format, text concatenation and conversions, quote_all_identifiers off, standard_conforming_strings on and no shadowing. Only the static contract of the expanded SQL and the enclosing body is checked.",
   plExecutionConditions]

private def transactionEnvironment (path : Option String) : IO (Except String TransactionContract.Environment) := do
  match path with
  | none => pure (.ok default)
  | some file => do
    try pure (TransactionContract.Environment.decode (← IO.FS.readFile file))
    catch e => pure (.error e.toString)

private def reportRunningModes (level : Assurance.Level) (req : TransactionContract.Modes.Request)
    (env : TransactionContract.Environment) (fuel : Nat) : IO AssuranceReply := do
  let profile := some TransactionContract.Modes.profileName
  if fuel == 0 then
    return ← report level "inconclusive" none (some ⟨"resource.depth","zero statement budget"⟩)
      (profileName := profile)
  let cert := TransactionContract.Modes.check env req
  let conditions := TransactionContract.Modes.conditions
  match cert.result with
  | .ok _ =>
    report level (if level == .declarative then "valid" else "checked") (some []) none false
      (some []) profile conditions (extraFields := cert.fields)
  | .error code =>
    report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql." ++ code,"Running transaction setting rejected"⟩)
      (profileName := profile) (externalConditions := conditions)
      (extraFields := ("refutation",toJson "running-transaction-modes") :: cert.fields)

private def reportTransaction (level : Assurance.Level) (cmd : Advanced.TransactionStatement)
    (path : Option String) (fuel : Nat) : IO AssuranceReply := do
  let profile := some TransactionContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  let decoded ← transactionEnvironment path
  let env ← match decoded with
    | .ok env => pure env
    | .error msg => return ← report level bad none (some ⟨"environment.transaction-state", msg⟩) (profileName := profile)
  let inputFields := [("inputTransactionState", env.toJson)]
  if fuel == 0 then
    return ← report level "inconclusive" none (some ⟨"resource.depth", "zero statement budget"⟩)
      (profileName := profile) (extraFields := inputFields)
  match TransactionContract.check env.defaults env.state cmd with
  | .error msg =>
    report level bad none (some ⟨"transaction.precondition", msg⟩)
      (profileName := profile) (extraFields := inputFields)
  | .ok certificate =>
      report level (if level == .declarative then "valid" else "checked") (some []) none false (some [])
        profile ["One top-level client command in a UTF-8 PostgreSQL 16 primary session with the supplied effective state.",
          "The transition assumes completion. Privileges, deferred checks, catalog and data effects, locks and durability are external."]
        (extraFields := inputFields ++ [("outputTransactionState", {env with state := certificate.after}.toJson),
          ("commandTag", toJson certificate.tag)])

deriving instance Lean.FromJson, Lean.ToJson for TwoPhaseContract.Entry
deriving instance Lean.FromJson for TwoPhaseContract.Site

private def reportTwoPhase (level : Assurance.Level) (cmd : Advanced.TwoPhaseCommand)
    (source : String) (path : Option String) (fuel : Nat) : IO AssuranceReply := do
  let name := some TwoPhaseContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if fuel == 0 then return ← report level "inconclusive" none (some ⟨"resource.depth","zero statement budget"⟩) (profileName := name)
  let env ← match ← transactionEnvironment path with
    | .ok env => pure env
    | .error msg => return ← report level bad none (some ⟨"environment.transaction-state",msg⟩) (profileName := name)
  let decoded : Except String (Option TwoPhaseContract.Site) := do
    let obj ← (← Lean.Json.parse source).getObj?
    (obj.get? "twoPhaseTransactions").mapM Lean.fromJson?
  let site ← match decoded with
    | .ok x => pure x
    | .error msg => return ← report level bad none (some ⟨"two_phase.inventory",msg⟩) (profileName := name)
  match TwoPhaseContract.check env.state site cmd with
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none false (some []) name
      ["Standalone command on a primary with stable prepared transactions, available locks, and completed deferred triggers and callbacks."]
      (extraFields := [("outputTransactionState",{env with state := .idle}.toJson),("commandTag",toJson c.tag)] ++
        c.entries.toList.map (fun es => ("outputPreparedTransactions",toJson es)))

private def reportControl (level : Assurance.Level) (catalog : Advanced.Catalog) (source : String)
    (cmd : Advanced.TransactionControl) (fuel : Nat) : IO AssuranceReply := do
  let name := some TransactionControlContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  let state ← match TransactionControlContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"environment.transactionControl", e⟩) (profileName := name)
  match TransactionControlContract.check catalog state cmd fuel with
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)
  | .ok c =>
    let warnings := if (cmd matches .setConstraints ..) && c.before.transaction == .idle then
      ["SET CONSTRAINTS can only be used in transaction blocks"] else []
    report level (if level == .declarative then "valid" else "checked") (some []) none true (some []) name
      ["Single backend on a primary. Closed namespace of ordinary standalone tables without inheritance or partitions. The effective search path, schema USAGE, table-level privileges and granted lock modes are supplied.",
       "No queued waiters, concurrent state changes, special triggers or unlisted constraints. Pending retroactive checks require data and trigger evidence."]
      (extraFields := [("outputTransactionControl", toJson c.after), ("warnings", toJson warnings)])

private def reportCursor (supplied : Bool) (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
    (params : SelectContract.ParameterEnv) (metadata sql parameterTypes : String) (cmd : Advanced.CursorCommand)
    (fuel : Nat) : IO AssuranceReply := do
  let name := some CursorContract.profileName
  let checked : Except SelectContract.Failure (List SelectContract.OutputColumn × Lean.Json) := do
    let snapshot ← CursorContract.decode profile catalog metadata fuel contractColumnJson
    let cert ← CursorContract.check profile catalog params (snapshot.map CursorContract.Snapshot.state) cmd fuel
    let saved := (snapshot.map CursorContract.Snapshot.sources).getD []
    let sources := match cmd with
      | .declare d => (d.name, sql, parameterTypes) :: saved
      | _ => saved
    return (cert.output, ← CursorContract.encode cert.after sources contractColumnJson)
  match checked with
  | .ok (output, state) =>
    report level (if level == .declarative then "valid" else "checked") (some (output.map contractColumnJson)) none true
      (some (output.map (fun c => c.collation.map CollationId.label))) name
      ["Complete inventory of ready named SQL cursors in one backend session. Ordinary permanent base tables, stable query descriptors and supplied parameter declarations.",
       "Top-level client commands outside security-restricted operations, with declared transaction and portal state. Data, fetched row count, planner choices and query execution are external."]
      (extraFields := [("outputCursorState", state)])
  | .error (.invalid d) => report level (if level == .declarative then "invalid" else "rejected") none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if d.code == "cursor_environment" then
      if let some session := CursorContract.Session.inspect? metadata profile catalog params cmd fuel then
        let conditions := CursorContract.Session.conditions
        let extra := [("staticContract",session.json)]
        if let some code := session.action.issue then
          let message := if code == "25P02" then "Aborted transaction requires rollback"
            else "A non-holdable cursor requires a transaction block"
          return ← report level (if level == .declarative then "invalid" else "rejected")
            none (some ⟨"postgresql." ++ code,message⟩) (profileName := name)
            (externalConditions := conditions) (extraFields := extra)
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none true
          (some []) name conditions (extraFields := extra)
      if let some contract := CursorContract.Requirements.derive? profile catalog params fuel cmd then
        let fields := [("staticContract",contract.val.report contractColumnJson)]
        if let .impossible code := contract.val then
          return ← report level (if level == .declarative then "invalid" else "rejected")
            none (some ⟨"postgresql." ++ code,"The cursor declaration is excluded in every live session"⟩)
            (profileName := name) (extraFields := fields)
        if let some value := CursorContract.Portals.input? metadata then
          let good := if level == .declarative then "valid" else "checked"
          let bad := if level == .declarative then "invalid" else "rejected"
          let explain := CursorContract.Portals.conditions
          if let some data := value then
            let some portals := CursorContract.Portals.read? data
              | return ← report level bad none (some ⟨"environment.cursorPortals","Malformed or duplicate cursor registry"⟩)
                  (profileName := name)
            match CursorContract.Portals.decide? portals contract.val with
            | some (.accept _) =>
              let fetch := contract.val matches .scan _ false _
              return ← report level good (if fetch then none else some []) none true
                (if fetch then none else some []) name explain (extraFields := fields)
            | some (.reject code _) =>
              return ← report level bad none (some ⟨"postgresql." ++ code,"The portal inventory excludes this cursor operation"⟩)
                (profileName := name) (externalConditions := explain) (extraFields := fields)
            | none => pure ()
          else if let .close none := contract.val then
            return ← report level good (some []) none true (some []) name explain (extraFields := fields)
          else if supplied then
            if let some plan := CursorContract.Scan.check? profile catalog params fuel cmd then
              return ← report level good (if plan.fetch then none else some []) none true
                (if plan.fetch then none else some []) CursorContract.Scan.profileName CursorContract.Scan.conditions
                (extraFields := ("cursorEffect",plan.json) :: fields)
        return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
      if supplied then
        if let .declare decl := cmd then
          if let some refusal := CursorContract.DependencyLookup.exclude? metadata decl fuel then
            return ← report level (if level == .declarative then "invalid" else "rejected") none
              (some ⟨"cursor.missing_relation","A required relation of the cursor query is absent"⟩)
              (profileName := name) (externalConditions := CursorContract.DependencyLookup.conditions)
              (extraFields := [("refutation",toJson "cursor-query-source"),("staticContract",refusal.json)])
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportIndexDefinition (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
    (source : String) (cmd : Advanced.CreateIndexDefinition) (fuel : Nat) : IO AssuranceReply := do
  let name := some IndexDefinitionContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  let env := do return (← IndexContract.decodeState source, ← IndexDefinitionContract.decode source, ← StoredItems.decodeNames source)
  let .ok (state,layout,more) := env | return ← report level bad none (some ⟨"index_definition.environment","Malformed index or tablespace inventory"⟩) (profileName := name)
  match IndexDefinitionContract.check profile catalog state layout cmd fuel more with
  | .ok c =>
    let catalogOut := IndexContract.successorJson source (ddlCatalogJson c.afterTables source) c.afterState
    report level (if level == .declarative then "valid" else "checked") (some []) none (!c.created) (some []) name
      ["Complete ordinary standalone base tables with physical columns in catalog order and no dropped attributes or descendants. The target owner can create in its schema. Built-in scalar, access-method, operator-class and collation identities resolve as supplied. Tablespace permissions and defaults are supplied. Existing row values, concurrent changes, event hooks, execution and locks are external."]
      (some catalogOut) (extraFields := [("indexCreated",toJson c.created),("requestedIndex",toJson c.entry),
        ("indexExpressions",toJson ((cmd.keys.zip c.entry.keys).filterMap fun (k,r) =>
          if r.attnum == 0 then some ((IndexDefinitionContract.keyExpr k).toSql true) else none)),
        ("indexPredicate",toJson (cmd.predicate.map (·.toSql true)))])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportStoredTarget {stmt : Advanced.Statement} (level : Assurance.Level)
    (name : Option String) (c : StoredTarget.Certificate stmt) : IO AssuranceReply :=
  report level (if level == .declarative then "invalid" else "rejected") none
    (some ⟨c.why.code,c.why.message⟩) (profileName := name)
    (externalConditions := StoredTarget.conditions)
    (extraFields := [("refutation",toJson "closed-table-binding"),("staticContract",c.report)])

private def reportCreateIndex (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
    (source : String) (cmd : Advanced.CreateIndex) (fuel : Nat)
    (supplied txProvided : Bool) : IO AssuranceReply := do
  let name := some IndexContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  let state ← match IndexContract.decodeState source with
    | .ok s => pure s
    | .error msg => return ← report level bad none (some ⟨"environment.indexState", msg⟩) (profileName := name)
  if supplied && fuel == 1024 && IndexContract.Lookup.compact source then
    let fields := [("staticContract",IndexContract.Lookup.report cmd)]
    if blocked : IndexContract.Lookup.selfConflict cmd = true then
      have _ := IndexContract.Lookup.noCertificate blocked profile catalog state
      return ← report level bad none (some ⟨"index.table_name","The table already occupies this relation name"⟩)
        (profileName := name) (externalConditions := IndexContract.Lookup.conditions)
        (extraFields := ("refutation",toJson "all-column-index-catalogs") :: fields)
    if let some cert := StoredTarget.check? source (.createIndex cmd) then
      return ← reportStoredTarget level name cert
    return ← report level "unsupported" none (some ⟨"index_environment","Supply indexState with indexes and otherRelations"⟩)
      (profileName := name) (extraFields := fields)
  match IndexContract.Lookup.decode source with
  | .error msg => return ← report level bad none (some ⟨"environment.indexLookup",msg⟩) (profileName := name)
  | .ok none => pure ()
  | .ok (some facts) =>
    let some st := state |
      return ← report level "unsupported" none (some ⟨"index_lookup","Supply indexState"⟩) (profileName := name)
    let names ← match StoredItems.decodeNames source with
      | .ok (some ns) => pure ns
      | .ok none => return ← report level "unsupported" none (some ⟨"index_lookup","Supply storedNames"⟩) (profileName := name)
      | .error msg => return ← report level bad none (some ⟨"environment.storedNames",msg⟩) (profileName := name)
    match IndexContract.Lookup.check profile catalog st names facts txProvided cmd fuel with
    | .ok admission =>
      let cert := admission.definition
      let good := if level == .declarative then "valid" else "checked"
      if cmd.concurrently || admission.resolved.isSome then
        let stage := if cmd.concurrently then "concurrent-definition" else "named-int4-definition"
        return ← report level good (some []) none (!cert.created) (some []) name IndexContract.Lookup.conditions
          (extraFields := [("indexAdmission",toJson stage),("wouldCreate",toJson cert.created),
            ("requestedIndex",toJson admission.requested)])
      let next := IndexContract.successorJson source (ddlCatalogJson cert.afterTables source) cert.after
      return ← report level good (some []) none (!cert.created) (some []) name IndexContract.Lookup.conditions
        (some (IndexContract.Lookup.successor names cert.created cert.requested next))
        (extraFields := [("indexCreated",toJson cert.created),("requestedIndex",toJson cert.requested)])
    | .error (.invalid d) => return ← report level bad none (some d) (profileName := name)
    | .error (.unsupported d) => return ← report level "unsupported" none (some d) (profileName := name)
    | .error (.inconclusive d) => return ← report level "inconclusive" none (some d) (profileName := name)
  match IndexContract.check profile catalog state cmd fuel with
  | .ok cert =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (!cert.created) (some []) name
      ["Complete relation and constraint-index names; ordinary standalone tables without inheritance or partition descendants; legacy schema-less records denote public.",
       "B-tree and its built-in operator classes resolve in pg_catalog. Standalone indexes are ready, valid and immediate. Privileges, uniqueness of existing row values, locks and execution are external."]
      (some (IndexContract.successorJson source (ddlCatalogJson cert.afterTables source) cert.after))
      (extraFields := [("indexCreated", toJson cert.created), ("requestedIndex", toJson cert.requested)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportObjectRemoval (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.ObjectRemoval) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some ObjectDropContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"object_drop.parameters","DROP has no parameter slots"⟩) (profileName := name)
  let state ← match ObjectDropContract.GraphReuse.objects source cmd with
    | .ok s => pure s
    | .error err => return ← report level bad none (some ⟨"object_drop.catalog",err⟩) (profileName := name)
  if supplied && state.isNone && fuel > 0 then
    if (ObjectDropContract.concurrent? cmd).isSome then
      if let .ok (some settings) := SessionGucContract.decode source then
        if let some _ := ObjectDropContract.blockedIndex? settings cmd then
          return ← report level bad none (some ObjectDropContract.blockError) (profileName := name)
            (externalConditions := ["The validated active, writable transaction describes this command at entry."])
            (extraFields := [("refutation",toJson "concurrent-index-transaction")])
    if let some c := ObjectDropContract.Lookup.inspect? source cmd then
      let assumptions := ObjectDropContract.Lookup.conditions
      match c.result with
      | .refused code =>
        return ← report level bad none
          (some ⟨"postgresql." ++ code,"Object lookup or system protection precludes DROP"⟩)
          (profileName := name) (externalConditions := assumptions)
          (extraFields := [("refutation",toJson "object-drop-lookup")])
      | .skipped targets =>
        return ← report level (if level == .declarative then "valid" else "checked")
          (some []) none true (some []) name assumptions
          (extraFields := [("resolvedObjectAddresses",toJson targets),("removedAddresses",.arr #[])])
    if let some proof := ClosedDrop.inspect? source cmd then
      let fields := [("staticContract", proof.json)]
      if cmd.ifExists then
        let targets := Lean.Json.arr (Array.replicate (ObjectDropContract.relationPaths cmd).length Lean.Json.null)
        return ← report level (if level == .declarative then "valid" else "checked")
          (some []) none true (some []) name ClosedDrop.conditions
          (extraFields := fields ++ [("skipped",toJson true),("resolvedObjectAddresses",targets),
            ("removedAddresses",.arr #[])])
      return ← report level bad none
        (some ⟨"object_drop.missing_relation","A required relation or parent is absent from the supplied names."⟩)
        (profileName := name) (externalConditions := ClosedDrop.conditions)
        (extraFields := ("refutation",toJson "closed-drop-target") :: fields)
    if let some proof := ClosedDrop.qualified? source cmd then
      return ← report level (if level == .declarative then "valid" else "checked")
        (some []) none false (some []) name ClosedDrop.qualifiedConditions
        (extraFields := [("staticContract",proof.json),("objectEffect",proof.effect)])
    if let some proof := ObjectDropContract.Nominal.inspect? source cmd then
      let fields := [("staticContract",proof.json)]
      if cmd.ifExists then
        let targets := Lean.Json.arr (Array.replicate proof.paths.length Lean.Json.null)
        return ← report level (if level == .declarative then "valid" else "checked")
          (some []) none true (some []) name ObjectDropContract.Nominal.conditions
          (extraFields := fields ++ [("skipped",toJson true),("resolvedObjectAddresses",targets),
            ("removedAddresses",.arr #[])])
      return ← report level bad none (some ObjectDropContract.Effect.missingType)
        (profileName := name) (externalConditions := ObjectDropContract.Nominal.conditions)
        (extraFields := ("refutation",toJson "closed-drop-type") :: fields)
    if ObjectDropContract.Effect.compact source then
      if let some proof := ObjectDropContract.Effect.check? cmd then
        return ← report level (if level == .declarative then "valid" else "checked")
          (some []) none false (some []) name ObjectDropContract.Effect.conditions
          (extraFields := [("staticContract",ObjectDropContract.requirements cmd),("objectEffect",proof.json)])
  match ObjectDropContract.check state cmd fuel supplied with
  | .ok c =>
    let result := c.output
    report level (if level == .declarative then "valid" else "checked") (some []) none result.removed.isEmpty (some []) name
      ["The supplied catalog names, schema visibility, ownership, protected objects and complete deletion dependencies describe this database. Event triggers, concurrent catalog changes and execution locks are external."]
      (extraFields := (if result.removed.isEmpty then [] else [("catalogUnchanged", toJson false)]) ++
                       [("resolvedObjectAddresses",toJson result.targets),("removedAddresses",toJson result.removed),
                       ("outputObjectDropState",toJson result.after)])
  | .error (.invalid d) =>
    if supplied && state.isNone then
      report level bad none (some d) (profileName := name)
        (externalConditions := ObjectDropContract.conditions)
        (extraFields := [("refutation",toJson "object-removal"),
          ("staticContract",ObjectDropContract.requirements cmd)])
    else report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    let extra := if supplied && state.isNone then [("staticContract",ObjectDropContract.requirements cmd)] else []
    report level "unsupported" none (some d) (profileName := name) (extraFields := extra)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportRoutineRemoval (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.RoutineRemoval) (fuel : Nat) (supplied : Bool := false) : IO AssuranceReply := do
  let name := some RoutineDropContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"routine_drop.parameters","DROP has no parameter slots"⟩) (profileName := name)
  let state ← match ObjectDropContract.GraphReuse.routines source with
    | .ok s => pure s
    | .error err => return ← report level bad none (some ⟨"routine_drop.catalog",err⟩) (profileName := name)
  if state.isNone && supplied && fuel == 1024 && RoutineDropContract.Prerequisites.compact source then
    if let some c := RoutineDropContract.Actions.check? source cmd then
      let plan := (RoutineDropContract.Prerequisites.targets cmd).toList.map
        (fun ts => ("staticContract",RoutineDropContract.Prerequisites.report cmd ts))
      return ← report level (if level == .declarative then "valid" else "checked") (some []) none
        false (some []) name RoutineDropContract.Actions.conditions
        (extraFields := ("routineDropAction",c.json) :: plan)
    if let some ts := RoutineDropContract.Prerequisites.targets cmd then
      let claim := RoutineDropContract.Prerequisites.report cmd ts
      let conditions := RoutineDropContract.Prerequisites.conditions
      match CallContract.decodeState source with
      | .error (.metadata msg) =>
        return ← report level bad none (some ⟨"environment.routineRegistry",msg⟩) (profileName := name)
      | .ok (some (reg,sql)) =>
        match RoutineDropContract.Prerequisites.check reg cmd with
        | some (.valid out hits _) =>
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none
            hits.isEmpty (some []) name conditions
            (extraFields := [("routineDropped",toJson (!hits.isEmpty)),
              ("outputRoutineRegistry",CallContract.registryJson out reg sql)])
        | some (.invalid code _) =>
          return ← report level bad none
            (some ⟨"postgresql." ++ code,"Routine lookup, kind or pinned dependency check failed"⟩)
            (profileName := name) (externalConditions := conditions)
        | none => pure ()
      | _ => pure ()
      return ← report level "unsupported" none
        (some ⟨"routine_drop.catalog","Supply routine identities, ownership and deletion dependencies"⟩)
        (profileName := name) (extraFields := [("staticContract",claim)])
  if supplied && state.isNone && fuel > 0 then
    if let some c := RoutineDropContract.Lookup.inspect? source cmd then
      let assumptions := ObjectDropContract.Lookup.conditions
      match c.result with
      | .refused code =>
        return ← report level bad none
          (some ⟨"postgresql." ++ code,"Routine lookup or system protection precludes DROP"⟩)
          (profileName := name) (externalConditions := assumptions)
          (extraFields := [("refutation",toJson "routine-drop-lookup")])
      | .skipped targets =>
        return ← report level (if level == .declarative then "valid" else "checked")
          (some []) none true (some []) name assumptions
          (extraFields := [("resolvedRoutineOids",toJson targets),("removedAddresses",.arr #[])])
  match RoutineDropContract.checkRegistered state cmd fuel with
  | .ok c =>
    let result := c.certificate.output
    report level (if level == .declarative then "valid" else "checked") (some []) none result.removed.isEmpty (some []) name
      ["The supplied object names, argument OIDs, schema visibility, ownership and complete deletion dependencies describe this database. Event triggers, concurrent catalog changes and execution locks are external."]
      (extraFields := [("resolvedRoutineOids",toJson result.targets),("removedAddresses",toJson result.removed),
                       ("outputRoutineDropState",toJson result.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportDropRoutine (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
    (source : String) (cmd : Advanced.DropRoutine) (fuel : Nat) (params := false) (supplied : Bool := false) : IO AssuranceReply := do
  match ObjectDropContract.GraphReuse.routines source with
  | .ok none => pure ()
  | _ => return ← reportRoutineRemoval level source params cmd.asRemoval fuel
  -- A single routine with explicit input types also has the standard
  -- DROP identity. Keep the ordinary registry diagnostic for an open lookup.
  if supplied && !params && fuel > 0 && ObjectDropContract.Lookup.requested source then
    let projected ← reportRoutineRemoval level source params cmd.asRemoval fuel true
    if projected.exitCode != 3 then return projected
  let name := some CallContract.dropProfileName
  let bad := if level == .declarative then "invalid" else "rejected"
  let state ← match CallContract.decodeState source with
    | .ok state => pure state
    | .error (.metadata msg) => return ← report level bad none (some ⟨"environment.routineRegistry", msg⟩) (profileName := name)
    | .error (.unsupported msg) => return ← report level "unsupported" none (some ⟨"call_signature", msg⟩) (profileName := name)
  match CallContract.checkDrop profile catalog (state.map Prod.fst) cmd fuel with
  | .ok cert =>
    report level (if level == .declarative then "valid" else "checked") (some []) none false (some []) name
      ["The registry accounts for ordinary routines visible by the effective search path. For removal, the caller is authorized for all registered routines and no registered routine has dependent objects.",
       "Catalog, role and dependency facts are stable; extension membership, concurrency, event triggers and execution are external."]
      (extraFields := [("routineDropped", toJson cert.removed.isSome), ("outputRoutineRegistry",
        CallContract.registryJson cert.after cert.before ((state.map Prod.snd).getD []))])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && fuel == 1024 && state.isNone && CallContract.Prerequisites.compact source then
      if !params && catalog.isEmpty then
        if let some plan := CallContract.Removal.check? profile catalog cmd then
          return ← report level (if level == .declarative then "valid" else "checked")
            (some []) none false (some []) name CallContract.Removal.conditions
            (extraFields := [("routineEffect",plan.report),("staticContract",CallContract.Prerequisites.dropRequest cmd)])
        if let some c := CallContract.Transitions.drop? source cmd then
          return ← report level (if level == .declarative then "valid" else "checked")
            (some []) none false (some []) name CallContract.Transitions.dropConditions
            (extraFields := [("procedureTransition",c.json),("staticContract",CallContract.Prerequisites.dropRequest cmd)])
      return ← report level "unsupported" none (some d) (profileName := name)
        (extraFields := [("staticContract",CallContract.Prerequisites.dropRequest cmd)])
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportProcedureCall (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
    (params : SelectContract.ParameterEnv) (source : String) (cmd : Advanced.ProcedureCall) (fuel : Nat) (supplied : Bool := false) : IO AssuranceReply := do
  let name := some CallContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  let reg ← match CallContract.decodeRegistry source with
    | .ok reg => pure reg
    | .error (.metadata msg) => return ← report level bad none (some ⟨"environment.routineRegistry", msg⟩) (profileName := name)
    | .error (.unsupported msg) => return ← report level "unsupported" none (some ⟨"call_signature", msg⟩) (profileName := name)
  match CallContract.check profile catalog params reg cmd fuel with
  | .ok cert =>
    let signature := Lean.Json.mkObj [("schema", toJson cert.definition.schema), ("name", toJson cert.definition.name),
      ("inputTypes", toJson ((RoutineContract.inputArgs cert.definition).map (fun a => a.type.toSql)))]
    report level (if level == .declarative then "valid" else "checked") (some (cert.output.map contractColumnJson)) none false
      (some (cert.output.map (fun c => c.collation.map CollationId.label))) name
      ["The registry and effective search path cover all competing ordinary routines. PostgreSQL 16 stock implicit casts, input functions, type categories and preferred types apply. Omitted arguments use checked defaults.",
       "Namespace USAGE, routine EXECUTE privilege, dependencies, input values, body effects and execution are external."]
      (extraFields := [("resolvedProcedure", signature)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && fuel == 1024 && reg.isNone && CallContract.Prerequisites.compact source then
      let fields := [("staticContract",CallContract.Prerequisites.callRequest cmd)]
      if blocked : CallContract.ordinaryCall cmd = false then
        have _ := CallContract.Prerequisites.noCall blocked profile catalog params reg
        return ← report level bad none
          (some ⟨"call.aggregate_form","A procedure cannot be called using aggregate syntax"⟩)
          (profileName := name) (externalConditions := CallContract.Prerequisites.conditions)
          (extraFields := ("refutation",toJson "all-call-registries") :: fields)
      if params.isEmpty && catalog.isEmpty then
        if let some c := CallContract.Transitions.call? source cmd then
          let fields := ("procedureTransition",c.json) :: fields
          let conditions := CallContract.Transitions.callConditions
          if let some state := c.issue then
            return ← report level bad none (some ⟨"postgresql." ++ state,
                if state == "42809" then "CALL requires a procedure" else "No matching procedure"⟩)
              (profileName := name) (externalConditions := conditions) (extraFields := fields)
          return ← report level (if level == .declarative then "valid" else "checked")
            (some c.columns) none false (some (c.columns.map fun _ => (none : Option String)))
            name conditions (extraFields := fields)
      return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def catalogObjectProfile : Advanced.CatalogObjectCommand → String
  | .comment .. => CommentContract.profileName
  | .extensionMember .. => ExtensionContract.profileName

private def reportProjectedMove (level : Assurance.Level) (name : Option String)
    (c : SchemaMoveContract.Partial.Checked source cmd) : IO AssuranceReply := do
  let conditions := SchemaMoveContract.Partial.conditions ++ SchemaMoveContract.sessionConditions cmd
  match c.result with
  | .refused first code =>
    let message := if first then "The source of the schema move could not be resolved"
      else if cmd.destination == "pg_temp" then "A temporary schema move failed a privilege, type or namespace check"
      else "The destination schema is missing or the actor lacks CREATE there"
    let reason := if first then "schema-move-lookup" else "schema-move-destination"
    report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql." ++ code,message⟩) (profileName := name) (externalConditions := conditions)
      (extraFields := [("refutation",toJson reason)])
  | .unchanged b _ _ =>
    report level (if level == .declarative then "valid" else "checked")
      (some []) none true (some []) name conditions
      (extraFields := [("address",toJson b.address)])

private def reportRelocation (level : Assurance.Level) (name : Option String)
    (c : SchemaMoveContract.Relocation.Checked source cmd) : IO AssuranceReply := do
  let conditions := SchemaMoveContract.Relocation.conditions
  match c with
  | .refused _ code _ =>
    report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql." ++ code,"The object cannot be moved to the destination schema"⟩)
      (profileName := name) (externalConditions := conditions)
      (extraFields := [("refutation",toJson "schema-move-object")])
  | .changed r _ _ =>
    report level (if level == .declarative then "valid" else "checked")
      (some []) none false (some []) name conditions
      (extraFields := [("catalogUnchanged",toJson false),("address",toJson r.b.address),("namespaceChange",Lean.Json.mkObj [
        ("schemaOid",toJson r.dst.oid),("updateNormalDependency",toJson true)])])

private def reportMoveTransition (level : Assurance.Level) (name : Option String)
    (c : SchemaMoveContract.Transitions.Report) (req : Lean.Json) : IO AssuranceReply := do
  let fields := [("staticContract",req),("moveTransition",c.json)]
  if let some code := c.issue then
    return ← report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql." ++ code, "The catalog change failed under the displayed namespace assumptions"⟩)
      (profileName := name) (externalConditions := c.conditions) (extraFields := fields)
  report level (if level == .declarative then "valid" else "checked")
    (some []) none c.unchanged (some []) name c.conditions (extraFields := fields)

private def reportCatalogMove (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.SchemaMove) (fuel : Nat) : IO AssuranceReply := do
  let name := some SchemaMoveContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"schema_move.parameters","Schema relocation has no parameter slots"⟩) (profileName := name)
  let snapshot ← match SchemaMoveContract.decode source with
    | .ok x => pure x
    | .error e => return ← report level bad none (some ⟨"schema_move.catalog",e⟩) (profileName := name)
  if snapshot.isNone && fuel > 0 then
    if let some c := ExtensionContract.Placement.inspect? source cmd then
      let conditions := ExtensionContract.Placement.conditions
      match h : c.result with
      | .refuse code =>
        return ← report level bad none
          (some ⟨"postgresql." ++ code,"The extension or its destination failed a namespace prerequisite"⟩)
          (profileName := name) (externalConditions := conditions)
          (extraFields := [("refutation",toJson "extension-placement")])
      | .unchanged =>
        return ← report level (if level == .declarative then "valid" else "checked")
          (some []) none true (some []) name conditions
      | .relocate => nomatch c.known h
    if let some c := CatalogObjectContract.Lookup.inspectMove? source cmd then
      return ← report level bad none
        (some ⟨"postgresql." ++ c.code,"The source of the schema move could not be resolved"⟩)
        (profileName := name)
        (externalConditions := ["Stable PostgreSQL 16.15 closed catalog names, overloads, schema visibility and effective ownership."] ++
          SchemaMoveContract.sessionConditions cmd)
        (extraFields := [("refutation",toJson "schema-move-lookup")])
    if let some c := SchemaMoveContract.Partial.inspect? source cmd then
      return ← reportProjectedMove level name c
    if let some c := SchemaMoveContract.Relocation.inspect? source cmd then
      return ← reportRelocation level name c
  match SchemaMoveContract.check snapshot cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none
      (c.after == SchemaMoveContract.project c.before) (some []) name
      ["The supplied rows enumerate candidates for each closed name, encoding-compatible collations, type satellites, extension members, ordinary namespace dependencies and effective privileges. Catalogs, extension control files and object access hooks stay stable."]
      (extraFields := [("address",toJson c.target.address),("outputNamespaces",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

/-- PostgreSQL 16 CommentObject uses per-database descriptions for
subscriptions even though their security labels are shared. -/
private def descriptionCatalog (catalog : String) : String :=
  if ["pg_database","pg_tablespace","pg_authid"].contains catalog then "pg_shdescription" else "pg_description"

private def reportCatalogObject (level : Assurance.Level) (source : String) (path : Option String)
    (params : Bool) (cmd : Advanced.CatalogObjectCommand) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some (catalogObjectProfile cmd)
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"object_address.parameters","Catalog object commands have no parameter slots"⟩) (profileName := name)
  let explicit ← path.mapM IO.FS.readFile
  let decoded := match explicit with
    | none => CatalogObjectContract.decode source
    | some raw => CatalogObjectContract.decode ("{\"catalogObjects\":" ++ raw ++ "}")
  let inventory ← match decoded with
    | .ok x => pure x
    | .error e => return ← report level bad none (some ⟨"object_address.catalog",e⟩) (profileName := name)
  if supplied && path.isNone && inventory.isNone && fuel > 0 then
    if let some c := ExtensionContract.Addresses.inspect? source cmd then
      let conditions := ["PostgreSQL 16.15 with complete extension registrations, stable names and effective ownership.",
        "The extension name identifies its installed row. Member lookup follows extension lookup and authorization."]
      match c.result with
      | .refusal code =>
        return ← report level bad none
          (some ⟨"postgresql." ++ code,"Extension lookup or ownership failed"⟩)
          (profileName := name) (externalConditions := conditions)
          (extraFields := [("refutation",toJson "extension-address")])
      | .arrayDomain =>
        return ← report level bad none
          (some ⟨"object_address.array_domain","An implicit array cannot be a domain."⟩)
          (profileName := name) (externalConditions := conditions)
          (extraFields := [("refutation",toJson "object-address")])
      | .description ext value after =>
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none
          (c.input.state == after) (some []) name conditions
          (extraFields := [("extensionName",toJson ext),("commentCatalog",toJson "pg_description"),
            ("descriptionChange",toJson (value.filter (!·.isEmpty))),("outputExtensionState",toJson after)])
    let lookup := (CatalogObjectContract.Lookup.inspect? source cmd).map (fun c => (c.result,[])) <|>
      (ObjectOwnerContract.TypePath.comment? source cmd).map (fun c =>
        (c.checked.result,ObjectOwnerContract.TypePath.conditions))
    let response := lookup.map (fun (d,extra) => (d,CatalogObjectContract.Lookup.conditions ++ extra)) <|>
      (CatalogObjectContract.Conversion.inspect? source cmd).map (fun c =>
        (c.result,CatalogObjectContract.Conversion.conditions))
    let simple := response.map fun (d,conditions) =>
      let action : CatalogObjectContract.Dependencies.Decision := match d with
        | .refused code => .refused code
        | .comment a v => .comment a v
      (action,conditions)
    let projected := simple <|> (CatalogObjectContract.Dependencies.inspect? source cmd).map
      (fun c => (c.decision,CatalogObjectContract.Dependencies.conditions))
    if let some (decision,conditions) := projected then
      match decision with
      | .member a ext add =>
        let change := Lean.Json.mkObj [
          ("extension",toJson (if add then some ext else none)),
          ("initialPrivileges",toJson (if add then "copyCurrentAcl" else "clear"))]
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none false
          (some []) name conditions
          (extraFields := [("memberAddress",toJson a),("membershipChange",change)])
      | .refused code =>
        return ← report level bad none
          (some ⟨"postgresql." ++ code,"The PostgreSQL object lookup or ownership precondition failed"⟩)
          (profileName := name) (externalConditions := conditions)
          (extraFields := [("refutation",toJson "object-address-lookup")])
      | .comment addr value =>
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none false
          (some []) name conditions
          (extraFields := [("commentAddress",toJson addr),
            ("commentCatalog",toJson (descriptionCatalog addr.catalog)),
            ("descriptionChange",toJson (value.filter (!·.isEmpty)))])
  match CatalogObjectContract.check inventory cmd fuel supplied with
  | .ok c =>
    let projection := CatalogObjectContract.project c.before
    let fields := match cmd with
      | .comment .. =>
        [("commentAddress",toJson c.address),("commentCatalog",toJson (descriptionCatalog c.address.catalog)),
          ("outputDescriptions",toJson c.after.descriptions)]
      | .extensionMember .. => [("memberAddress",toJson c.address),("outputMembership",toJson c.after.membership)]
    report level (if level == .declarative then "valid" else "checked") (some []) none (projection == c.after) (some []) name
      ["The supplied catalog includes all candidates for the registered names, encoding-compatible collations, typed object signatures, members of each registered parent, and effective ownership. The successor projects descriptions or extension dependencies and initial ACLs for registered objects."]
      (extraFields := fields)
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && path.isNone && inventory.isNone && d.code == "object_address.catalog" then
      if let some result := ObjectPrerequisites.address? source cmd then
        let fields := [("staticContract",result.json)]
        if result.invalid then
          return ← report level bad none
            (some ⟨"object_address.array_domain","An implicit array cannot be a domain."⟩)
            (profileName := name) (externalConditions := ObjectPrerequisites.conditions)
            (extraFields := ("refutation",toJson "object-address") :: fields)
        if let some miss := ClosedObjectTarget.parent? source cmd then
          return ← report level bad none
            (some ⟨"object_address.missing_relation","The relation owning the addressed member is absent"⟩)
            (profileName := name) (externalConditions := ClosedObjectTarget.conditions)
            (extraFields := [("refutation",toJson "closed-object-parent"),("staticContract",miss.json result)])
        if fuel == 1024 then
          if let some c := CatalogObjectContract.Transitions.check? source cmd then
            let assumptions := CatalogObjectContract.Transitions.conditions
            let details := ("addressTransition",c.json) :: fields
            if let some state := c.issue then
              return ← report level bad none
                (some ⟨"postgresql." ++ state,"Object lookup or extension membership failed under the displayed catalog assumptions"⟩)
                (profileName := name) (externalConditions := assumptions) (extraFields := details)
            return ← report level (if level == .declarative then "valid" else "checked")
              (some []) none c.unchanged (some []) name assumptions (extraFields := details)
        return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportSecurityLabel (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.SecurityLabel) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some SecurityLabelContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"security_label.parameters","Security labels have no parameter slots"⟩) (profileName := name)
  let state ← match SecurityLabelContract.decode source with
    | .ok x => pure x
    | .error e => return ← report level bad none (some ⟨"security_label.catalog",e⟩) (profileName := name)
  match SecurityLabelContract.check state cmd fuel supplied with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.after == c.inventory.labels) (some []) name
      ["The backend provider registry and accessible catalog objects are supplied. Positive label writes use the pinned PostgreSQL dummy provider policy and the effective ownership of the addressed object."]
      (extraFields := [("labelAddress",toJson c.address),("outputSecurityLabels",toJson c.after)])
  | .error (.invalid d) =>
    if supplied && state.isNone then
      report level bad none (some d) (profileName := name)
        (externalConditions := SecurityLabelContract.catalogConditions)
        (extraFields := [("refutation",toJson "security-label-target"),
          ("staticContract",SecurityLabelContract.requirements cmd)])
    else report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && state.isNone then
      if let some miss := ClosedObjectTarget.label? source cmd then
        return ← report level bad none
          (some ⟨"security_label.missing_relation","The relation required by SECURITY LABEL is absent"⟩)
          (profileName := name) (externalConditions := ClosedObjectTarget.conditions)
          (extraFields := [("refutation",toJson "closed-label-target"),("staticContract",miss.json)])
      if fuel == 1024 then
        if let some c := CatalogObjectContract.Transitions.label? source cmd then
          let assumptions := CatalogObjectContract.Transitions.labelConditions
          let details := ("addressTransition",c.json) :: [("staticContract",SecurityLabelContract.requirements cmd)]
          if let some state := c.issue then
            return ← report level bad none
              (some ⟨"postgresql." ++ state,"Security label provider or target validation failed under the displayed catalog assumptions"⟩)
              (profileName := name) (externalConditions := assumptions) (extraFields := details)
          return ← report level (if level == .declarative then "valid" else "checked")
            (some []) none c.unchanged (some []) name assumptions (extraFields := details)
    let extra := if supplied && state.isNone then [("staticContract",SecurityLabelContract.requirements cmd)] else []
    report level "unsupported" none (some d) (profileName := name) (extraFields := extra)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportClosedAlter (level : Assurance.Level) (profile : Option String)
    (cert : ClosedAlter.Result source cmd) (requirements : Lean.Json) : IO AssuranceReply := do
  let fields := [("staticContract",cert.json requirements)]
  if cert.skipped then
    report level (if level == .declarative then "valid" else "checked")
      (some []) none true (some []) profile ClosedAlter.conditions
      (extraFields := ("skipped",toJson true) :: fields)
  else
    report level (if level == .declarative then "invalid" else "rejected") none
      (if ClosedAlter.tableCommand cmd then
        some ⟨"alter.missing_table","The closed standalone table inventory has no such ALTER TABLE target."⟩
       else some ⟨"alter.missing_relation","A required ALTER target is absent from the supplied inventory."⟩)
      (profileName := profile) (externalConditions := ClosedAlter.conditions)
      (extraFields := ("refutation",toJson "closed-alter-target") :: fields)

private def reportRelationSettings (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.AlterRelationSettings) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some RelationSettingsContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"relation_settings.parameters","Relation settings have no parameter slots"⟩) (profileName := name)
  let state ← match RelationSettingsContract.decode source with
    | .ok x => pure x
    | .error e => return ← report level bad none (some ⟨"relation_settings.catalog",e⟩) (profileName := name)
  if supplied && state.isNone && fuel > 0 && !RelationSettingsContract.impossible cmd then
    if let some cert := RelationRuleLookup.settings? source cmd then
      let conditions := cert.conditions
      let good := if level == .declarative then "valid" else "checked"
      match cert.result with
      | .failed e =>
        let code := match e with
          | .missing => some "42P01" | .kind => some "42809" | .privilege => some "42501"
          | .column => some "42703" | .feature => some "0A000" | .unknown => some "42704"
          | _ => none
        if let some c := code then
          return ← report level bad none
            (some ⟨"postgresql." ++ c,"The relation lookup or initial setting checks failed"⟩)
            (profileName := name) (externalConditions := conditions)
            (extraFields := [("refutation",toJson "relation-settings-lookup")])
      | .skipped | .edited .unchanged =>
        return ← report level good (some []) none true (some []) name conditions
          (extraFields := [("skipped",toJson (match cert.result with | .skipped => true | _ => false))])
      | .edited edit =>
        if let some t := cert.hit then
          let fields := match edit with
            | .rowSecurity force enabled => [(if force then "forceSecurity" else "rowSecurity",toJson enabled)]
            | .stats n ordinal value =>
              [("column",toJson n),("ordinal",toJson ordinal),("statistics",toJson value)]
            | .reset n ordinal storage =>
              [("column",toJson n),("ordinal",toJson ordinal),
                ("reset",toJson (if storage then "storage" else "compression")),
                ("propagateToIndexes",toJson true)]
            | .identity code => [("identity",toJson code),("clearReplicaIndexes",toJson true)]
            | .triggers sel enabled =>
              let key := match sel with
                | .named n => ("triggerName",toJson n)
                | .all => ("triggerSelection",toJson "all")
                | .user => ("triggerSelection",toJson "user")
              [key,("triggerMode",toJson (RelationSettingsContract.mode enabled))]
            | .rule n enabled =>
              [("ruleName",toJson n),("ruleMode",toJson (RelationSettingsContract.mode enabled))]
            | .unchanged => []
          let patch := Lean.Json.mkObj ([("schema",toJson t.schema),("name",toJson t.name)] ++ fields)
          return ← report level good (some []) none false (some []) name conditions
            (extraFields := [("relationSettingChange",patch)] ++
              cert.outputRules.toList.map (fun rows => ("outputRules",toJson rows)))
    if let some cert := ClosedAlter.settings? source cmd then
      return ← reportClosedAlter level name cert (RelationSettingsContract.requirements cmd)
  match RelationSettingsContract.check state cmd fuel supplied with
  | .ok c =>
    let extra := if c.before.sequenceLinks.isSome then
      ["The supplied sequenceLinks exhaust automatic and identity sequence ownership edges for the registered tables. A table persistence rewrite updates these sequences and the registered plain indexes."]
      else []
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.after == c.before) (some []) name
      (["The supplied catalog identifies owners, loaded compression support, physical columns, trigger and rule modes, indexes and persistence dependencies. The successor projects settings on registered relations. File rewrites and concurrent operations are external."] ++ extra)
      (extraFields := [("outputRelationSettings",toJson c.after)])
  | .error (.invalid d) =>
    if supplied && state.isNone && !RelationSettingsContract.invalidOrdinal cmd then
      report level bad none (some d) (profileName := name)
        (externalConditions := RelationSettingsContract.catalogConditions)
        (extraFields := [("refutation",toJson "relation-settings"),
          ("staticContract",RelationSettingsContract.requirements cmd)])
    else report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    let extra := if supplied && state.isNone then [("staticContract",RelationSettingsContract.requirements cmd)] else []
    report level "unsupported" none (some d) (profileName := name) (extraFields := extra)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportRename (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.RenameCommand) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some RenameContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"rename.parameters","Rename commands have no parameter slots"⟩) (profileName := name)
  let state ← match RenameContract.decode source with
    | .ok x => pure x
    | .error e => return ← report level bad none (some ⟨"rename.catalog",e⟩) (profileName := name)
  match RenameContract.check state cmd fuel supplied with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.after == (RenameContract.project c.before)) (some []) name
      ["The closed catalog records visible objects, effective privileges and relation dependencies. The successor projects object and member names by PostgreSQL address. Concurrent catalog changes and hooks are external."]
      (extraFields := [("outputRenameCatalog",toJson c.after)])
  | .error (.invalid d) =>
    if supplied && state.isNone && (RenameContract.actionError cmd).isNone then
      if let some slot := RenameContract.slot? cmd then
        return ← report level bad none (some d) (profileName := name)
          (externalConditions := RenameContract.slotConditions)
          (extraFields := [("refutation",toJson "rename-collision"),
            ("staticContract",RenameContract.slotRequirements cmd slot)])
    report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && state.isNone then
      if let some c := RenameContract.Lookup.inspect? source cmd then
        let conditions := [
          "Stable PostgreSQL 16.15 relation names and effective search path with schema USAGE. No concurrent DDL or event triggers."]
        match c.decision with
        | .skipped =>
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none true
            (some []) name conditions (extraFields := [("skipped",toJson true)])
        | .missing =>
          return ← report level bad none
            (some ⟨"postgresql.42P01","The relation required by RENAME is absent"⟩)
            (profileName := name) (externalConditions := conditions)
            (extraFields := [("refutation",toJson "rename-lookup")])
        | .collision =>
          return ← report level bad none
            (some ⟨"rename.collision","The parent exists and the rename has no free destination"⟩)
            (profileName := name) (externalConditions := conditions ++ RenameContract.slotConditions)
            (extraFields := [("refutation",toJson "rename-lookup")])
      if let some slot := RenameContract.slot? cmd then
        if let some result := ClosedObjectTarget.rename? source cmd then
          let fields := [("staticContract",result.json slot)]
          if result.skipped then
            return ← report level (if level == .declarative then "valid" else "checked")
              (some []) none true (some []) name ClosedObjectTarget.conditions
              (extraFields := ("skipped",toJson true) :: fields)
          return ← report level bad none
            (some ⟨"rename.missing_relation","The relation required by RENAME is absent"⟩)
            (profileName := name) (externalConditions := ClosedObjectTarget.conditions)
            (extraFields := ("refutation",toJson "closed-rename-target") :: fields)
    let extra := if supplied && state.isNone then
        (RenameContract.slot? cmd).toList.map fun slot => ("staticContract",RenameContract.slotRequirements cmd slot)
      else []
    if supplied && state.isNone && d.code == "rename.catalog" then
      if let some c := ObjectOwnerContract.Transitions.rename? source cmd then
        let fields := ("objectTransition",c.json) :: extra
        let conditions := ObjectOwnerContract.Transitions.conditions
        if let some issue := c.issue then
          return ← report level bad none (some issue) (profileName := name)
            (externalConditions := conditions) (extraFields := fields)
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none true
          (some []) name conditions (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name) (extraFields := extra)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportObjectOwner (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.AlterOwner) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some ObjectOwnerContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"object_owner.parameters","Ownership transfers have no parameter slots"⟩) (profileName := name)
  let state ← match ObjectOwnerContract.decode source with
    | .ok x => pure x
    | .error e => return ← report level bad none (some ⟨"object_owner.catalog",e⟩) (profileName := name)
  let scopedOwner := if supplied then ObjectOwnerContract.TypePath.forCommand? source cmd else none
  let state := scopedOwner <|> state <|> (if supplied then CatalogObjectContract.Lookup.projectedOwner? source else none)
  match ObjectOwnerContract.check state cmd fuel supplied with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.after == c.before.objects) (some []) name
      (["The role and object inventories cover visible overloads, type identities, effective privileges and ACL grants. The catalog transition records implicit array owners for supported base types and domains."] ++
        if scopedOwner.isSome then ObjectOwnerContract.TypePath.conditions else [])
      (extraFields := [("outputObjectOwners",toJson c.after)])
  | .error (.invalid d) =>
    report level bad none (some d) (profileName := name)
      (externalConditions := if scopedOwner.isSome then ObjectOwnerContract.TypePath.conditions else [])
  | .error (.unsupported d) =>
    if supplied && state.isNone && d.code == "object_owner.catalog" then
      if let some result := ObjectPrerequisites.owner? source cmd then
        let fields := [("staticContract",result.json)]
        if result.oidFailure.isSome then
          return ← report level bad none
            (some ⟨"object_owner.identifier","The large object identifier is outside the PostgreSQL OID syntax or range."⟩)
            (profileName := name) (externalConditions := ObjectPrerequisites.conditions)
            (extraFields := ("refutation",toJson "object-owner") :: fields)
        if let some c := ObjectOwnerContract.Transitions.owner? source cmd then
          let extra := ("objectTransition",c.json) :: fields
          let conditions := ObjectOwnerContract.Transitions.conditions
          if let some issue := c.issue then
            return ← report level bad none (some issue) (profileName := name)
              (externalConditions := conditions) (extraFields := extra)
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none true
            (some []) name conditions (extraFields := extra)
        return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportHandler (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.HandlerDDL) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some HandlerContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"handler.parameters","Handler declarations has no parameter slots"⟩) (profileName := name)
  let state ← match HandlerContract.decode source with
    | .ok x => pure x
    | .error e => return ← report level bad none (some ⟨"handler.catalog",e⟩) (profileName := name)
  match HandlerContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.after == c.before) (some []) name
      ["Handler names and exact function signatures are closed on the effective search path. Encoding converters use registered stock implementations. Dependencies include the resolved handlers. Hook behavior, shared libraries and concurrent changes are external."]
      (extraFields := [("outputHandlerState",HandlerContract.reportState c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && fuel == 1024 && state.isNone && HandlerContract.Prerequisites.compact source then
      let fields := [("staticContract",HandlerContract.Prerequisites.report cmd)]
      if let some exclusion := HandlerContract.Prerequisites.exclude? cmd then
        return ← report level bad none (some ⟨exclusion.code,exclusion.message⟩) (profileName := name)
          (externalConditions := HandlerContract.Prerequisites.conditions)
          (extraFields := ("refutation",toJson "all-handler-catalogs") :: fields)
      if let some c := HandlerContract.Bootstrap.inspect? source cmd then
        let items := ("handlerRegistration",c.json) :: fields
        if let some issue := c.issue then
          return ← report level bad none (some issue) (profileName := name)
            (externalConditions := HandlerContract.Bootstrap.conditions) (extraFields := items)
        return ← report level (if level == .declarative then "valid" else "checked")
          (some []) none false (some []) name HandlerContract.Bootstrap.conditions (extraFields := items)
      return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportSearchBinding (level : Assurance.Level) (name : Option String)
    (c : SearchDefinitionContract.Bindings.Result) (prerequisites : Lean.Json) : IO AssuranceReply := do
  let conditions := SearchDefinitionContract.Bindings.conditions
  let fields := [("staticContract",prerequisites),("searchBinding",c.json)]
  if let some state := c.issue then
    return ← report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql." ++ state,"Text search declaration or edit failed under the reported catalog assumptions."⟩)
      (profileName := name) (externalConditions := conditions) (extraFields := fields)
  report level (if level == .declarative then "valid" else "checked")
    (some []) none false (some []) name conditions (extraFields := fields)

private def reportTextSearch (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.TextSearchEdit) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some TextSearchContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"textsearch.parameters","Text search DDL has no parameter slots"⟩) (profileName := name)
  let state ← match TextSearchContract.decode source with
    | .ok x => pure x
    | .error e => return ← report level bad none (some ⟨"textsearch.catalog",e⟩) (profileName := name)
  match TextSearchContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.after == c.before) (some []) name
      ["Registered namespaces have USAGE. The inventory covers all dictionary and configuration names under the effective search path, parser token types, dictionary templates, and readable configuration files. Tokenization and stemming depend on the parser and dictionaries."]
      (extraFields := [("outputTextSearchState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && state.isNone && d.code == "textsearch.catalog" then
      if let some inspected := TextSearchContract.inspect? source cmd then
        if fuel == 1024 then
          if let some c := SearchDefinitionContract.Bindings.edit? source cmd then
            return ← reportSearchBinding level name c inspected.json
        return ← report level "unsupported" none (some d) (profileName := name)
          (extraFields := [("staticContract",inspected.json)])
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportRule (level : Assurance.Level) (catalog : Advanced.Catalog) (source : String)
    (params : Bool) (cmd : RuleContract.Definition) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some RuleContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"rule.parameters","CREATE RULE has no external parameter slots"⟩) (profileName := name)
  let parsed := do return (← Advanced.decodeCollationEnvJson source, ← RuleContract.decode source)
  let (collations,state) ← match parsed with
    | .ok x => pure x
    | .error msg => return ← report level bad none (some ⟨"rule.catalog",msg⟩) (profileName := name)
  match RuleContract.check (SelectContract.Profile.basicV37.withCollations collations) catalog state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.inventory.rules == c.after) (some []) name
      ["The target and existing rules are complete for the selected relation. Rule actions and predicates are type-checked against the catalog and applicable OLD/NEW rows. Further rule expansion, dependencies and runtime effects require the installed rewrite system."]
      (extraFields := [("outputRules",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && state.isNone && d.code == "rule.catalog" then
      if let some inspected := RuleContract.inspect? source cmd then
        let fields := [("staticContract",inspected.json)]
        if !inspected.possible then
          return ← report level bad none (some ⟨"rule.return_rule","ON SELECT requires a single unconditional _RETURN query with INSTEAD, and that name is reserved"⟩) (profileName := name)
            (extraFields := ("refutation",toJson "return-rule") :: fields)
        if let some miss := RulePolicyTarget.rule? source cmd then
          return ← report level bad none
            (some ⟨"rule.missing_relation","The rule target is absent from the supplied relation inventory"⟩)
            (profileName := name) (externalConditions := RulePolicyTarget.conditions)
            (extraFields := [("refutation",toJson "closed-rule-target"),("staticContract",miss.json inspected)])
        return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    if supplied && state.isSome && d.code == "rule.scope" && !RuleContract.admissible cmd then
      return ← report level bad none (some ⟨"rule.return_rule","ON SELECT requires a single unconditional _RETURN query with INSTEAD, and that name is reserved"⟩) (profileName := name)
        (extraFields := [("refutation",toJson "return-rule")])
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportTrigger (level : Assurance.Level) (catalog : Advanced.Catalog) (source : String)
    (params : Bool) (cmd : Advanced.TriggerDefinition) (fuel : Nat) (supplied : Bool := false) : IO AssuranceReply := do
  let name := some TriggerContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"trigger.parameters","CREATE TRIGGER has no external parameter slots"⟩) (profileName := name)
  let parsed := do return (← Advanced.decodeCollationEnvJson source, ← TriggerContract.decode source, ← DDLContract.SchemaCreate.decode source)
  let (collations,state,namespaceState) ← match parsed with
    | .ok x => pure x
    | .error msg => return ← report level bad none (some ⟨"trigger.catalog",msg⟩) (profileName := name)
  match TriggerContract.check (SelectContract.Profile.basicV37.withCollations collations) catalog state cmd fuel namespaceState with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none false (some []) name
      ["The inventory supplies accessible relations, trigger and handler privileges, physical attributes, and trigger identities. The descriptor projects the resulting catalog row. The WHEN derivation binds OLD and NEW. Handler effects depend on its invocation."]
      (extraFields := [("triggerDescriptor",toJson c.descriptor)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && fuel == 1024 && d.code == "trigger.catalog" && TriggerContract.Prerequisites.compact source then
      let fields := [("staticContract",TriggerContract.Prerequisites.report cmd)]
      if let some exclusion := TriggerContract.Prerequisites.exclude? cmd then
        return ← report level bad none
          (some ⟨"trigger." ++ exclusion.why.tag,exclusion.why.message⟩)
          (profileName := name) (externalConditions := TriggerContract.Prerequisites.conditions)
          (extraFields := ("refutation",toJson "all-trigger-catalogs") :: fields)
      if let some miss := TriggerContract.TargetLookup.exclude? source cmd then
        return ← report level bad none
          (some ⟨"trigger.missing_relation","A required trigger relation is absent from the supplied inventory"⟩)
          (profileName := name) (externalConditions := TriggerContract.TargetLookup.conditions)
          (extraFields := [("refutation",toJson "closed-trigger-target"),("staticContract",miss.json)])
      return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportCopy (level : Assurance.Level) (catalog : Advanced.Catalog) (source : String)
    (params : Bool) (cmd : Advanced.CopyCommand) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some CopyContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"copy.parameters","COPY has no external parameter slots"⟩) (profileName := name)
  let parsed := do return (← Advanced.decodeCollationEnvJson source, ← CopyContract.decode source)
  let (collations,state) ← match parsed with
    | .ok x => pure x
    | .error msg => return ← report level bad none (some ⟨"copy.catalog",msg⟩) (profileName := name)
  let profile := SelectContract.Profile.basicV37.withCollations collations
  if let some grants := state then
    if (CopyContract.Field.written? cmd.subject).isSome &&
        catalog.any (fun t => t.columns.any (fun c => c.type.name.scalarBase matches .named ..)) then
      let rows ← match decodePLRowContext source with
        | .ok (rows,_) => pure rows
        | .error e => return ← report level bad none (some ⟨"environment.composite_types",e⟩) (profileName := name)
      match CopyContract.Field.check profile catalog rows grants cmd fuel with
      | .ok c =>
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none true
          (some []) name CopyContract.Field.conditions
          (extraFields := [("copyColumns",toJson (c.columns.map contractColumnJson)), ("copyOptions",toJson c.format)])
      | .error (.invalid d) => return ← report level bad none (some d) (profileName := name)
      | .error (.unsupported d) => return ← report level "unsupported" none (some d) (profileName := name)
      | .error (.inconclusive d) => return ← report level "inconclusive" none (some d) (profileName := name)
  match CopyContract.check profile catalog state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none true (some []) name
      (["Registered ordinary tables with complete column privileges and generated-column metadata. Query inputs require access to their underlying relations. Transfer data, external I/O, execution-time constraints and triggers are external."] ++
        (if cmd.subject matches .mutation _ then
          ["All visible base tables are declared and writable without identity columns or rewrite rules. Declared conflict keys denote immediate unconditional unique indexes. Cursor state and inheritance expansion remain external."]
        else []) ++
        if c.inventory.lookup?.isSome then
          ["COPY absence facts cover the effective search path. Heap creation, truncation and active snapshot facts match the current subtransaction."]
        else [])
      (extraFields := [("copyColumns",toJson (c.columns.map contractColumnJson)), ("copyOptions",toJson c.format)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && state.isNone && d.code == "copy.catalog" then
      if let some inspected := CopyContract.inspect? source cmd then
        let fields := [("staticContract",inspected.json)]
        if !inspected.possible then
          return ← report level bad none
            (some ⟨"copy.impossible","The COPY subject, destination or options preclude a transfer"⟩)
            (profileName := name) (externalConditions := CopyContract.conditions)
            (extraFields := ("refutation",toJson "copy-transfer") :: fields)
        if let some miss := CopyContract.TargetLookup.exclude? source cmd fuel then
          return ← report level bad none
            (some ⟨"copy.missing_relation","A relation required by COPY is absent from the supplied inventory"⟩)
            (profileName := name) (externalConditions := CopyContract.TargetLookup.conditions)
            (extraFields := [("refutation",toJson "closed-copy-target"),("staticContract",miss.json inspected)])
        if catalog.isEmpty then
          if let some proof := CopyContract.protocol? (SelectContract.Profile.basicV37.withCollations collations) cmd fuel then
            return ← report level (if level == .declarative then "valid" else "checked") (some []) none true (some []) name
              ["The query and protocol output require no relation privileges. Transfer data and execution remain external."]
              (extraFields := [("copyColumns",toJson (proof.witness.columns.map contractColumnJson)),
                ("copyOptions",toJson proof.witness.format)])
        return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportStatistics (level : Assurance.Level) (profile : SelectContract.Profile) (tables : Advanced.Catalog)
    (source : String) (params : Bool) (cmd : Advanced.StatisticsDDL) (fuel : Nat) : IO AssuranceReply := do
  let name := some StatisticsContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"statistics.parameters","Statistics definitions have no parameter slots"⟩) (profileName := name)
  let parsed := do return (← PrivilegeContract.decode source, ← StatisticsContract.decode source, ← StoredItems.decodeNames source)
  let (roles,stats,more) ← match parsed with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"statistics.catalog",e⟩) (profileName := name)
  match StatisticsContract.check profile tables roles stats cmd fuel more with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none false (some []) name
      ["Complete statistics inventory, ordinary user tables and direct ownership under the effective creation namespace and search path.",
       "User columns are supplied in physical order, with stock operators and types. ANALYZE samples and planner estimates depend on stored data."]
      (extraFields := [("outputStatisticsState",StatisticsContract.encode c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportPolicy (level : Assurance.Level) (profile : SelectContract.Profile) (tables : Advanced.Catalog)
    (source : String) (params : Bool) (cmd : Advanced.PolicyDDL) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some RowPolicyContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"policy.parameters","Stored row policies have no parameter slots"⟩) (profileName := name)
  let parsed := do return (← PrivilegeContract.decode source, ← RowPolicyContract.decode source, ← CompositeContract.decode source, ← DDLContract.SchemaCreate.decode source)
  let (roles,policies,composites,namespaceState) ← match parsed with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"policy.catalog",e⟩) (profileName := name)
  match RowPolicyContract.check profile tables roles policies cmd fuel composites namespaceState with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none false (some []) name
      ["Stable, directly owned ordinary table with complete user-column types, effective roles and current policy inventory. Supplied stored conditions describe the server's existing policies. Composite metadata lists actual pg_type_is_visible, effective schema usage, and ordered live int4 or default-collation text attributes under stock operator resolution.",
       "The definition checks Boolean predicates in the target row namespace. Effective row access also depends on role memberships, table settings, other policies and the execution context."]
      (extraFields := [("outputPolicyState",RowPolicyContract.encode c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && roles.isNone && d.code == "policy.catalog" then
      if let some inspected := RowPolicyContract.inspect? source cmd then
        let fields := [("staticContract",inspected.json)]
        if !inspected.admissible then
          return ← report level bad none
            (some ⟨"policy.decimal","A decimal literal is not a Boolean policy predicate"⟩)
            (profileName := name) (extraFields := ("refutation",toJson "policy-predicate") :: fields)
        if let some miss := RulePolicyTarget.policy? source cmd then
          return ← report level bad none
            (some ⟨"policy.missing_relation","The policy target is absent from the supplied relation inventory"⟩)
            (profileName := name) (externalConditions := RulePolicyTarget.conditions)
            (extraFields := [("refutation",toJson "closed-policy-target"),("staticContract",miss.json inspected)])
        return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportEventTrigger (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.EventTriggerDDL) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some EventTriggerContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"event_trigger.parameters","Event trigger DDL has no parameters"⟩) (profileName := name)
  let state ← match EventTriggerContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"event_trigger.catalog",e⟩) (profileName := name)
  match EventTriggerContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after) (some []) name
      ["Complete inventory of event triggers and ordinary zero-argument functions under the effective search path. The current user is the supplied superuser or direct owner, without inherited owner privileges.",
       "This checks catalog creation and enablement. Function bodies, later trigger firings, extension scripts, hooks and concurrent catalog changes are external."]
      (extraFields := [("outputEventTriggerState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && fuel == 1024 && state.isNone && EventTriggerContract.Prerequisites.compact source then
      let fields := [("staticContract",EventTriggerContract.Prerequisites.report cmd)]
      if let some exclusion := EventTriggerContract.Prerequisites.exclude? cmd then
        return ← report level bad none (some ⟨exclusion.code,exclusion.message⟩) (profileName := name)
          (externalConditions := EventTriggerContract.Prerequisites.conditions)
          (extraFields := ("refutation",toJson "all-event-catalogs") :: fields)
      if let some c := EventTriggerContract.Registration.inspect? source cmd then
        let additions := ("eventRegistration",c.json) :: fields
        let conditions := EventTriggerContract.Registration.conditions
        if let some issue := c.issue then
          return ← report level bad none (some issue) (profileName := name)
            (externalConditions := conditions) (extraFields := additions)
        return ← report level (if level == .declarative then "valid" else "checked")
          (some []) none c.unchanged (some []) name conditions (extraFields := additions)
      return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportReplication (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.ReplicationDDL) (fuel : Nat) (supplied : Bool := false) : IO AssuranceReply := do
  let name := some ReplicationContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"replication.parameters","Replication DDL has no query parameters"⟩) (profileName := name)
  let state ← match ReplicationContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"replication.catalog",e⟩) (profileName := name)
  match ReplicationContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after) (some []) name
      ["The supplied database-local publication and subscription inventory, ownership, table descriptors and effective privileges are complete. Search path lists accessible schemas in lookup order.",
       "Independent permanent ordinary tables have no inheritance, partitions or extension membership. Standalone autocommit DDL assumes no concurrent changes or event triggers. Subscription state describes local changes with replication workers inactive; remote data, remote slots and transport are outside this judgment."]
      (extraFields := [("outputReplicationState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && fuel == 1024 && d.code == "replication.catalog" && ReplicationContract.Prerequisites.compact source then
      let fields := [("staticContract",ReplicationContract.Prerequisites.report cmd)]
      if let some exclusion := ReplicationContract.Prerequisites.exclude? cmd then
        return ← report level bad none
          (some ⟨"replication." ++ ReplicationContract.Prerequisites.tag exclusion.why,
            ReplicationContract.Prerequisites.message exclusion.why⟩)
          (profileName := name) (externalConditions := ReplicationContract.Prerequisites.conditions)
          (extraFields := ("refutation",toJson "all-local-replication-catalogs") :: fields)
      if let some miss := ReplicationContract.PublicationTargets.missing? source cmd then
        return ← report level bad none
          (some ⟨ReplicationContract.PublicationTargets.code,"A required publication table does not resolve locally"⟩)
          (profileName := name) (externalConditions := ReplicationContract.PublicationTargets.conditions)
          (extraFields := [("refutation",toJson "closed-publication-table"),("staticContract",miss.json)])
      if let some c := ReplicationContract.Transitions.check? source cmd then
        let fields := ("replicationTransition", c.json) :: fields
        let assumptions := ReplicationContract.Transitions.conditions
        if let some state := c.issue then
          return ← report level bad none
            (some ⟨"postgresql." ++ state, "The local replication transition fails in the displayed catalog"⟩)
            (profileName := name) (externalConditions := assumptions) (extraFields := fields)
        return ← report level (if level == .declarative then "valid" else "checked")
          (some []) none c.unchanged (some []) name assumptions (extraFields := fields)
      return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportForeign (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.ForeignDDL) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some ForeignContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"foreign.parameters","Foreign DDL has no parameters"⟩) (profileName := name)
  let state ← match ForeignContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"foreign.catalog",e⟩) (profileName := name)
  match ForeignContract.Named.choose source state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after) (some []) name
      ["Complete foreign wrapper, server and user mapping inventory for the registered names, actual current and session roles, effective USAGE and direct ownership without inherited owner privileges.",
       "Standalone catalog DDL outside an extension script, with stable permissions and no event triggers. Named wrapper functions use closed pg_proc signatures and complete visible namespaces. Installed validator execution remains external."]
      (extraFields := [("outputForeignState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && state.isNone && d.code == "foreign.catalog" then
      if let some inspected := ForeignContract.inspect? source cmd then
        let fields := [("staticContract",inspected.json)]
        if !inspected.possible then
          return ← report level bad none
            (some ⟨"foreign.conflict","Conflicting wrapper clauses or incompatible option edits"⟩)
            (profileName := name) (externalConditions := ForeignContract.conditions)
            (extraFields := ("refutation",toJson "foreign-clauses") :: fields)
        if let some action := ForeignContract.MappingActions.plan? inspected then
          return ← report level (if level == .declarative then "valid" else "checked")
            (some []) none false (some []) name ForeignContract.MappingActions.conditions
            (extraFields := [("staticContract",action.json)])
        if let some plan := ForeignContract.ServerActions.plan? inspected then
          return ← report level (if level == .declarative then "valid" else "checked")
            (some []) none false (some []) name ForeignContract.ServerActions.conditions
            (extraFields := [("staticContract",plan.json)])
        if let some result := ForeignContract.WrapperTransitions.check? source cmd then
          let extra := ("wrapperTransition",result.json) :: fields
          let assumptions := ForeignContract.WrapperTransitions.conditions
          if let some code := result.issue then
            return ← report level bad none (some ⟨"postgresql." ++ code,"Wrapper function binding or option validation failed."⟩)
              (profileName := name) (externalConditions := assumptions) (extraFields := extra)
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none
            false (some []) name assumptions (extraFields := extra)
        return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def maintenanceSession (path : Option String) : IO (Except String TransactionContract.Environment) := do
  match path with
    | none => pure (.ok (default : TransactionContract.Environment))
    | some file => do
      try pure (TransactionContract.Environment.decode (← IO.FS.readFile file))
      catch e => pure (.error e.toString)

private def reportIndexMaintenance (level : Assurance.Level) (source : String) (path : Option String) (params : Bool)
    (cmd : Advanced.IndexMaintenance) (fuel : Nat) (supplied : Bool := false) : IO AssuranceReply := do
  let name := some MaintenanceContract.Indexes.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"maintenance.parameters","Index maintenance has no parameters"⟩) (profileName := name)
  let session ← maintenanceSession path
  let parsed := do return (← session, ← PrivilegeContract.decode source, ← MaintenanceContract.Indexes.decode source)
  let (tx,catalog,registry) ← match parsed with
    | .ok v => pure v
    | .error e => return ← report level bad none (some ⟨"maintenance.catalog",e⟩) (profileName := name)
  match MaintenanceContract.Indexes.check catalog registry (MaintenanceContract.phase tx.state) cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.result.after)
      (some []) name ["Registered indexes form a complete projection of ordinary persistent standalone user tables. Indexes are live, ready, non-exclusion indexes. Effective ownership is direct or superuser, with stable namespace lookup.",
        "Successful rebuild assumes heap data, uniqueness, storage, locks and callable expressions permit the operation. Physical files, transient or replacement OIDs and system indexes are outside the reported projection."]
      (extraFields := [("outputIndexMaintenance",toJson c.result.after),("selectedIndexes",toJson c.result.selected)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && fuel == 1024 && path.isNone && MaintenanceContract.Indexes.Prerequisites.compact source then
      if let some (miss,request) := MaintenanceContract.TargetLookup.indexFailure? source cmd then
        let code := "index_maintenance.missing_relation"
        return ← report level bad none
          (some ⟨code,"A required relation or index is absent from the supplied inventory"⟩)
          (profileName := name) (externalConditions := MaintenanceContract.TargetLookup.conditions)
          (extraFields := [("refutation",toJson "closed-index-maintenance-target"),
            ("staticContract",MaintenanceContract.TargetLookup.report miss.relation request code)])
      let request := MaintenanceContract.Indexes.Prerequisites.report? cmd
      if (MaintenanceContract.Indexes.Prerequisites.exclude? cmd).isNone then
        if let some c := MaintenanceContract.Catalog.check? source (.indexMaintenance cmd) then
          let assumptions := MaintenanceContract.Catalog.conditions
          let fields := ("catalogMaintenance",c.json) :: request.toList.map (fun r => ("staticContract",r))
          if let some state := c.plan.issue then
            return ← report level bad none
              (some ⟨"postgresql." ++ state,"Index maintenance failed under the reported system catalog assumptions"⟩)
              (profileName := name) (externalConditions := assumptions) (extraFields := fields)
          return ← report level (if level == .declarative then "valid" else "checked")
            (some []) none false (some []) name assumptions (extraFields := fields)
      if let some contract := MaintenanceContract.Indexes.Prerequisites.report? cmd then
        let fields := [("staticContract",contract)]
        if let some excluded := MaintenanceContract.Indexes.Prerequisites.exclude? cmd then
          return ← report level bad none
            (some ⟨"index_maintenance." ++ MaintenanceContract.Indexes.Prerequisites.tag excluded.why,
              MaintenanceContract.Indexes.Prerequisites.message excluded.why⟩)
            (profileName := name) (externalConditions := MaintenanceContract.Indexes.Prerequisites.conditions)
            (extraFields := ("refutation",toJson "all-index-maintenance-catalogs") :: fields)
        return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportSystemConfig (level : Assurance.Level) (source : String) (params : Bool)
    (path : Option String) (cmd : Advanced.SystemConfig) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some SystemConfigContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"alter_system.parameters","ALTER SYSTEM has no parameters"⟩) (profileName := name)
  let state ← match SystemConfigContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"alter_system.catalog",e⟩) (profileName := name)
  let tx ← match ← maintenanceSession path with
    | .ok t => pure t
    | .error e => return ← report level bad none (some ⟨"alter_system.session",e⟩) (profileName := name)
  match SystemConfigContract.check state (MaintenanceContract.phase tx.state) cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after) (some []) name
      ["Registered parameters have the supplied PostgreSQL setting domains, file eligibility and effective ALTER SYSTEM privileges. The current auto-configuration file is readable, writable and syntactically valid.",
       "The successor describes the ordered file entries. PostgreSQL applies eligible changes after a reload or restart."]
      (extraFields := [("outputSystemConfigState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && state.isNone && d.code == "alter_system.catalog" then
      let phase := MaintenanceContract.phase tx.state
      if let some inspected := SystemConfigContract.inspect? source phase cmd then
        let fields := [("staticContract",inspected.json)]
        if !inspected.possible then
          let code := if phase == .failed then "postgresql.25P02" else "postgresql.25001"
          return ← report level bad none (some ⟨code,"ALTER SYSTEM requires an idle session"⟩)
            (profileName := name) (extraFields := ("refutation",toJson "transaction") :: fields)
        if fuel == 1024 && path.isNone then
          if let some c := SystemConfigContract.FileActions.check? source cmd then
            let facts := ("fileAction",c.json) :: fields
            let conditions := SystemConfigContract.FileActions.conditions
            if let some sqlstate := c.issue then
              return ← report level bad none
                (some ⟨"postgresql." ++ sqlstate,"Parameter lookup or file-input validation failed."⟩)
                (profileName := name) (externalConditions := conditions) (extraFields := facts)
            return ← report level (if level == .declarative then "valid" else "checked")
              (some []) none false (some []) name conditions (extraFields := facts)
        return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)


private def reportMaintenance (level : Assurance.Level) (source : String) (path : Option String) (params : Bool)
    (cmd : Advanced.Maintenance) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some MaintenanceContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"maintenance.parameters","Maintenance commands have no parameters"⟩) (profileName := name)
  let session ← maintenanceSession path
  let env ← match session with
    | .ok env => pure env
    | .error e => return ← report level bad none (some ⟨"maintenance.session",e⟩) (profileName := name)
  let state ← match PrivilegeContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"maintenance.catalog",e⟩) (profileName := name)
  match MaintenanceContract.Targets.decode source cmd with
  | .error msg => return ← report level bad none (some ⟨"maintenance.access",msg⟩) (profileName := name)
  | .ok none => pure ()
  | .ok (some access) =>
    let some inventory := state |
      return ← report level "unsupported" none (some ⟨"maintenance.catalog","Supply privilegeState"⟩) (profileName := name)
    match MaintenanceContract.Targets.check inventory access (MaintenanceContract.phase env.state) cmd fuel with
    | .ok c =>
      return ← report level (if level == .declarative then "valid" else "checked") (some []) none true (some []) name
        MaintenanceContract.Targets.conditions (extraFields := MaintenanceContract.Targets.fields c.plan)
    | .error (.invalid d) => return ← report level bad none (some d) (profileName := name)
    | .error (.unsupported d) => return ← report level "unsupported" none (some d) (profileName := name)
    | .error (.inconclusive d) => return ← report level "inconclusive" none (some d) (profileName := name)
  match MaintenanceContract.check state (MaintenanceContract.phase env.state) cmd fuel with
  | .ok c =>
    let targets := match c.work with
      | .database => toJson "eligible database relations"
      | .databaseStats => toJson "database statistics only"
      | .relations rs => toJson (rs.map (fun (o,cols) => Lean.Json.mkObj [("relation",toJson o),("columns",toJson cols)]))
    report level (if level == .declarative then "valid" else "checked") (some []) none true (some []) name
      ["Top-level primary backend, ordinary standalone tables, owner-authorized explicit targets, and stable names and permissions. Database-wide commands schedule PostgreSQL's eligible relations.",
       "Table rewrites, sampled statistics, skipped locks, data, index expressions, storage and resource availability are external."]
      (extraFields := [("maintenanceWork", targets), ("analyze", toJson c.settings.analyze)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && fuel == 1024 && path.isNone && state.isNone && MaintenanceContract.Targets.compact source then
      if let some miss := MaintenanceContract.TargetLookup.absent? source cmd then
        let code := "maintenance.missing_relation"
        let request := MaintenanceContract.Targets.report cmd
        return ← report level bad none
          (some ⟨code,"A required maintenance target is absent from the supplied inventory"⟩)
          (profileName := name) (externalConditions := MaintenanceContract.TargetLookup.conditions)
          (extraFields := [("refutation",toJson "closed-maintenance-target"),
            ("staticContract",MaintenanceContract.TargetLookup.report miss.target.relation request code)])
      if let some c := MaintenanceContract.Catalog.check? source (.maintenance cmd) then
        let assumptions := MaintenanceContract.Catalog.conditions
        let fields := [("catalogMaintenance",c.json),("staticContract",MaintenanceContract.Targets.report cmd)]
        if let some state := c.plan.issue then
          return ← report level bad none
            (some ⟨"postgresql." ++ state,"Maintenance failed under the reported system catalog assumptions"⟩)
            (profileName := name) (externalConditions := assumptions) (extraFields := fields)
        return ← report level (if level == .declarative then "valid" else "checked")
          (some []) none false (some []) name assumptions (extraFields := fields)
      return ← report level "unsupported" none (some d) (profileName := name)
        (extraFields := [("staticContract",MaintenanceContract.Targets.report cmd)])
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportCollationVersion (level : Assurance.Level) (source : String) (params : Bool)
    (ref : Advanced.ConstraintRef) (fuel : Nat) : IO AssuranceReply := do
  let name := some CollationVersionContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"collation_version.parameters","Collation refresh has no parameter slots"⟩) (profileName := name)
  let state ← match CollationVersionContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"collation_version.state",e⟩) (profileName := name)
  match CollationVersionContract.check state ref fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after)
      (some []) name ["Complete visible collation identities for the connection encoding, with effective schema usage, ownership and stable provider version observations. Only the stored version is refreshed. Dependent indexes and data require separate handling."]
      (extraFields := [("outputCollationVersionState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportLanguageRoutine (level : Assurance.Level) (source : String) (params : Bool)
    (catalog : Advanced.Catalog) (transaction : Option String)
    (cmd : Advanced.RoutineDeclaration ⊕ List Advanced.DoOption) (fuel : Nat)
    (registered : Option (Except SelectContract.Failure LanguageRoutineContract.ProcRow) := none)
    (supplied : Bool := false) : IO AssuranceReply := do
  let name := some LanguageRoutineContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"language_routine.parameters","External parameters are unavailable in a routine declaration or DO"⟩) (profileName := name)
  let state ← match LanguageRoutineContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"language_routine.catalog",e⟩) (profileName := name)
  let result : Except SelectContract.Failure (List (String × Lean.Json)) ← match cmd with
    | .inl r => pure do
      if let some row := registered then return [("outputRoutine",(← row).reportJson)]
      let cert ← LanguageRoutineContract.check state r [] fuel
      let transformed := cert.certificate.transformOids
      return [("outputRoutine",cert.certificate.row.reportJson)] ++
        (if transformed.isEmpty then [] else [("routineTransformTypes",toJson transformed)])
    | .inr opts => do
      let caller ← plCaller source transaction
      pure do
        let coll ← (Advanced.decodeCollationEnvJson source).mapError (SelectContract.invalid "environment.collations.decode")
        let _ ← LanguageRoutineContract.checkDo state opts (SelectContract.Profile.basicV37.withCollations coll) catalog (← caller) [] fuel
        return []
  match result with
  | .ok fields =>
    report level (if level == .declarative then "valid" else "checked") (some []) none false (some []) name
      ["Effective privileges, type and routine identities, installed language handlers, and loader observations describe the same backend. A created routine is checked at declaration time. Calls and library initialization can have additional effects."] (extraFields := fields)
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && fuel == 1024 && transaction.isNone && state.isNone &&
        LanguageRoutineContract.Prerequisites.compact source && LanguageRoutineContract.Prerequisites.requested cmd then
      let fields := [("staticContract",LanguageRoutineContract.Prerequisites.report cmd)]
      if let some excluded := LanguageRoutineContract.Prerequisites.exclude? cmd then
        return ← report level bad none (some ⟨excluded.code,excluded.message⟩) (profileName := name)
          (externalConditions := LanguageRoutineContract.Prerequisites.conditions)
          (extraFields := ("refutation",toJson excluded.scope) :: fields)
      return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportLibraryLoad (level : Assurance.Level) (source : String) (params : Bool) (filename : String) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some LibraryLoadContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"load.parameters","LOAD has no parameter slots"⟩) (profileName := name)
  let state ← match LibraryLoadContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"load.session",e⟩) (profileName := name)
  match LibraryLoadContract.check state filename fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none false
      (some []) name ["One POSIX PostgreSQL backend with stable path expansion, file identities, ABI compatibility and successful initialization as supplied. The successor records loaded libraries. Module-specific hooks, settings and other effects are external."]
      (extraFields := [("outputLibraryLoadState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && fuel == 1024 && state.isNone && LibraryLoadContract.Prerequisites.compact source then
      return ← report level "unsupported" none (some d) (profileName := name)
        (extraFields := [("staticContract",LibraryLoadContract.Prerequisites.report filename)])
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportRoutineProperties (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.AlterRoutineProperties) (fuel : Nat) (supplied : Bool := false) : IO AssuranceReply := do
  let name := some RoutinePropertyContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"routine_property.parameters","Routine property commands have no parameter slots"⟩) (profileName := name)
  let parsed := do return (← AlterObjectContract.decode source, ← RoutinePropertyContract.decode source)
  let (objects,attrs) ← match parsed with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"routine_property.state",e⟩) (profileName := name)
  if supplied && fuel == 1024 && RoutinePropertyContract.Prerequisites.compact source then
    let claim := RoutinePropertyContract.Prerequisites.report cmd
    let fields := [("staticContract",claim)]
    if let some refutation := RoutinePropertyContract.Prerequisites.exclude? cmd then
      return ← report level bad none
        (some ⟨"routine_property." ++ refutation.why.tag,refutation.why.message⟩)
        (profileName := name) (externalConditions := RoutinePropertyContract.Prerequisites.conditions)
        (extraFields := ("refutation",toJson "all-routine-property-catalogs") :: fields)
    if let some c := RoutinePropertyContract.Standalone.inspect? source cmd then
      let additions := ("routineAttributes",c.json) :: fields
      let conditions := RoutinePropertyContract.Standalone.conditions
      if let some issue := c.issue then
        return ← report level bad none (some issue) (profileName := name)
          (externalConditions := conditions) (extraFields := additions)
      return ← report level (if level == .declarative then "valid" else "checked")
        (some []) none false (some []) name conditions (extraFields := additions)
    return ← report level "unsupported" none
      (some ⟨"routine_property.state","Supply the visible routine identities, ownership and stored attributes"⟩)
      (profileName := name) (extraFields := fields)
  if supplied && fuel == 1024 && attrs.isNone then
    let compact := RoutinePropertyContract.compactObjects source
    let planner := RoutinePropertyContract.PlannerFacts.inspect? source cmd
    let projected := planner <|> (do
      let inventory ← if compact then objects else
        (RoutinePropertyContract.Owners.inspect? source cmd).map (·.objects)
      return (RoutinePropertyContract.project inventory cmd).map RoutinePropertyContract.Projected.report)
    let conditions := if planner.isSome then RoutinePropertyContract.PlannerFacts.conditions
      else if compact then RoutinePropertyContract.projectionConditions else RoutinePropertyContract.Owners.conditions
    if let some result := projected then
      match result with
      | .ok update =>
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none
          false (some []) name conditions
          (extraFields := [("routinePropertyUpdate",update)])
      | .error (.invalid d) => return ← report level bad none (some d) (profileName := name)
      | .error (.unsupported d) => return ← report level "unsupported" none (some d) (profileName := name)
      | .error (.inconclusive d) => return ← report level "inconclusive" none (some d) (profileName := name)
  match RoutinePropertyContract.check objects attrs cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after)
      (some []) name ["The object inventory covers input-only routine identities, effective namespace lookup and ownership. Routine attributes include stored binary32 estimates. Support functions, pinning, stock PostgreSQL 16 setting definitions and supplied effective values reflect this session. Decimal conversion uses binary64 and round-to-nearest, ties-to-even. Hooks, concurrent changes and commit are external."]
      (extraFields := [("outputRoutinePropertyState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportAlterObject (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.AlterObject) (fuel : Nat) (supplied : Bool := false) : IO AssuranceReply := do
  let name := some AlterObjectContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"alter_object.parameters","ALTER object commands have no parameter slots"⟩) (profileName := name)
  let state ← match AlterObjectContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"alter_object.state",e⟩) (profileName := name)
  if supplied && state.isNone && fuel > 0 then
    if let some move := SchemaMoveContract.Partial.routine? cmd then
      if CatalogObjectContract.Lookup.single source "schemaMoveState" then
        return ← reportCatalogMove level source params move fuel
      if let some c := SchemaMoveContract.Partial.inspect? source move then
        return ← reportProjectedMove level name c
      if let some c := SchemaMoveContract.Relocation.inspect? source move then
        return ← reportRelocation level name c
  match AlterObjectContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after)
      (some []) name ["The inventory covers reachable user-object identities, search-path shadowing, same-name destination objects, installed extensions, auto-extension dependencies and effective session privileges. Registered routines have input-only signatures, and namespaces are ordinary permanent schemas.",
        "Tables have their row types, implicit arrays, indexes, owned sequences, attached constraints and triggers registered. Objects are ordinary permanent objects without partitions, external name collisions or concurrent changes. Hooks, locks and commit are external."]
      (extraFields := [("outputAlterObjectState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && fuel == 1024 && state.isNone && AlterObjectContract.Prerequisites.compact source then
      if let some decision := SchemaRelationTargets.Alter.check? source cmd then
        let fields := [("staticContract",decision.json)]
        if AlterObjectContract.skipOK cmd then
          return ← report level (if level == .declarative then "valid" else "checked")
            (some []) none true (some []) name SchemaRelationTargets.conditions
            (extraFields := ("skipped",toJson true) :: fields)
        return ← report level bad none
          (some ⟨SchemaRelationTargets.Alter.code,"A required ALTER relation is absent"⟩)
          (profileName := name) (externalConditions := SchemaRelationTargets.conditions)
          (extraFields := ("refutation",toJson "closed-alter-relation") :: fields)
      if let some c := SchemaMoveContract.Transitions.alter? source cmd then
        return ← reportMoveTransition level name c (AlterObjectContract.Prerequisites.report cmd)
      return ← report level "unsupported" none (some d) (profileName := name)
        (extraFields := [("staticContract",AlterObjectContract.Prerequisites.report cmd)])
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportSchemaMove (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.SchemaMove) (fuel : Nat) : IO AssuranceReply := do
  if CatalogObjectContract.Lookup.single source "alterObjectState" then
    if let some legacy := SchemaMoveContract.Relocation.inputOnly? cmd then
      return ← reportAlterObject level source params legacy fuel true
  reportCatalogMove level source params cmd fuel

private def reportOwnership (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.OwnedCommand) (fuel : Nat) : IO AssuranceReply := do
  let name := some OwnershipContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"ownership.parameters","Ownership commands have no parameter slots"⟩) (profileName := name)
  let state ← match OwnershipContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"ownership.state",e⟩) (profileName := name)
  match OwnershipContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after)
      (some []) name ["The inventory covers the selected roles' ordinary tables, schemas, shared databases and tablespaces, with complete expanded grants and schema containment. Effective role privileges and pinned status reflect the session.",
        "Outside this projection, selected roles have no affected objects, grants, policy references or membership-grantor dependencies. Dropped objects have no external dependents beyond automatically removed implementation objects. Event triggers, locks, concurrency and commit are external."]
      (extraFields := [("outputOwnershipState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportExtendedPrivileges (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.ExtendedPrivileges) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some ExtendedPrivilegeContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"extended_privilege.parameters","Object privileges have no parameter slots"⟩) (profileName := name)
  let env := do return (← ExtendedPrivilegeContract.decode source, ← RoutineDropContract.decode source)
  let .ok (st,cat) := env | return ← report level bad none (some ⟨"extended_privilege.catalog","Invalid routine, role, parameter or ACL inventory"⟩) (profileName := name)
  match ExtendedPrivilegeContract.check st cat cmd fuel supplied with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after && c.catalog == c.afterCatalog) (some []) name
      ["Complete registered routine overloads and type names, pg_proc rows in expanded schemas, large-object addresses for registered OIDs, session roles, system and custom parameter names and ACLs. Direct owner grants include superusers acting as the owner. Output projects stored routine, large object and parameter ACLs. Locks, event triggers, concurrent changes and shared dependencies are external."]
      (extraFields := [("outputExtendedPrivilegeState",toJson c.after),("outputRoutineDropState",toJson c.afterCatalog)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && st.isNone && cat.isNone && d.code == "extended_privilege.catalog" then
      if let some result := PrivilegePrerequisites.extended? source cmd then
        if let some plan := ExtendedPrivilegeContract.Actions.check? result then
          if plan.invalid then
            return ← report level bad none
              (some ⟨"extended_privilege.mask","The requested privilege is not available on this target kind"⟩)
              (profileName := name)
              (extraFields := [("refutation",toJson "extended-privilege-mask"),("staticContract",plan.json)])
          return ← report level (if level == .declarative then "valid" else "checked")
            (some []) none false (some []) name ExtendedPrivilegeContract.Actions.conditions
            (extraFields := [("staticContract",plan.json)])
        return ← report level "unsupported" none (some d) (profileName := name)
          (extraFields := [("staticContract",result.json)])
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportPrivileges (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.ObjectPrivileges) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some PrivilegeContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"acl.parameters", "Object privileges have no parameters"⟩) (profileName := name)
  let state ← match PrivilegeContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"acl.state",e⟩) (profileName := name)
  match PrivilegeContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after)
      (some []) name PrivilegePrerequisites.objectConditions
      (extraFields := [("outputPrivilegeState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && d.code == "acl.targets" then
      if let some s := state then
        if let some missing := PrivilegePrerequisites.missing? source s cmd then
          return ← report level bad none
            (some ⟨"postgresql." ++ missing.code, "Privilege target is absent"⟩)
            (profileName := name) (externalConditions := PrivilegePrerequisites.closedConditions)
    if supplied && state.isNone && d.code == "acl.state" then
      if let some answer := PrivilegeContract.Scope.check? source cmd fuel then
        let conditions := PrivilegeContract.Scope.conditions
        match answer.result with
        | .error code =>
          return ← report level bad none
            (some ⟨"postgresql." ++ code,"Privilege selection or authority failed under the supplied scope"⟩)
            (profileName := name) (externalConditions := conditions)
            (extraFields := [("refutation",toJson "privilege-scope")])
        | .ok result =>
          let fields := [("outputObjectOwners",toJson result.input.owners.objects),
            ("outputPrivilegeScope",toJson result.facts)] ++
            result.input.relations.toList.map (fun rs => ("outputRelationAclColumns",toJson rs))
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none
            (result == answer.before) (some []) name conditions (extraFields := fields)
      if let some failure := PrivilegeContract.Partial.inspect? source cmd then
        return ← report level bad none
          (some ⟨"postgresql." ++ failure.code,"Privilege lookup or privilege selection failed before ACL expansion"⟩)
          (profileName := name) (externalConditions := PrivilegeContract.Partial.conditions)
          (extraFields := [("refutation",toJson "privilege-lookup")])
      if let some g := PrivilegeContract.Partial.grant? source cmd fuel then
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none
          (g.output == g.owners.objects) (some []) name
          (PrivilegeContract.Partial.conditions ++ PrivilegeContract.Partial.grantConditions)
          (extraFields := [("outputObjectOwners",toJson g.output)])
      if let some input := PrivilegeContract.OwnerEdits.input? source then
        if let some problem := PrivilegeContract.OwnerEdits.reject? input cmd then
          let (code,reason) := problem.reason
          return ← report level bad none
            (some ⟨"postgresql." ++ code,"Privilege lookup, column selection or grant option failed"⟩)
            (profileName := name) (externalConditions := PrivilegeContract.OwnerEdits.conditions)
            (extraFields := [("refutation",toJson reason)])
        if let some proof := PrivilegeContract.OwnerEdits.check? source cmd fuel then
          let result := proof.output
          let fields := [("outputObjectOwners",toJson result.owners.objects)] ++
            result.relations.toList.map (fun rs => ("outputRelationAclColumns",toJson rs))
          if let some effect := proof.columnEffect? then
            return ← report level (if level == .declarative then "valid" else "checked") (some []) none
              false (some []) name PrivilegeContract.OwnerEdits.columnConditions
              (extraFields := fields ++ [("columnRevocation",toJson effect),
                ("objectOwnersUnchanged",toJson (result == proof.input))])
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none
            (result == proof.input) (some []) name PrivilegeContract.OwnerEdits.conditions
            (extraFields := fields)
      if let some answer := PrivilegeContract.Authority.check? source cmd then
        let conditions := PrivilegeContract.Authority.conditions
        match answer.decision with
        | .denied code _ =>
          return ← report level bad none
            (some ⟨"postgresql." ++ code,if code == "42501" then "Permission denied for privilege change"
              else "Grant options cannot be granted to PUBLIC"⟩)
            (profileName := name) (externalConditions := conditions)
            (extraFields := [("refutation",toJson "privilege-authority")])
        | .granted proof =>
          let out := proof.result
          let fields := [("outputObjectOwners",toJson out.owners.objects),
            ("effectiveGrantor",toJson proof.issuer),("permittedEdits",toJson proof.changes)] ++
            out.relations.toList.map (fun rs => ("outputRelationAclColumns",toJson rs))
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none
            (out == answer.input) (some []) name conditions (extraFields := fields)
      if let some answer := PrivilegeContract.ColumnAuthority.check? source cmd then
        let conditions := PrivilegeContract.ColumnAuthority.conditions
        match answer.result with
        | .error code =>
          return ← report level bad none
            (some ⟨"postgresql." ++ code,"Column selection or grant authority failed"⟩)
            (profileName := name) (externalConditions := conditions)
            (extraFields := [("refutation",toJson "column-authority")])
        | .ok (out,issuers,edits) =>
          let fields := [("outputObjectOwners",toJson out.input.owners.objects),
            ("columnGrantors",toJson issuers),("permittedEdits",toJson edits)] ++
            out.input.relations.toList.map (fun rs => ("outputRelationAclColumns",toJson rs)) ++
            (if answer.hasScope then [("outputPrivilegeScope",toJson out.facts)] else [])
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none
            (out == answer.before) (some []) name conditions (extraFields := fields)
      if let some _ := PrivilegeContract.Symbolic.badOption? source cmd then
        return ← report level bad none
          (some ⟨"postgresql.0LP01","Grant options cannot be granted to PUBLIC"⟩)
          (profileName := name) (externalConditions := PrivilegeContract.Partial.conditions)
          (extraFields := [("refutation",toJson "privilege-public")])
      if let some action := PrivilegeContract.Symbolic.check? source cmd fuel then
        let op := Lean.Json.mkObj [("edit",toJson cmd.edit),("requests",toJson action.requests)]
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none
          false (some []) name PrivilegeContract.Symbolic.conditions
          (extraFields := [("objectAclAction",op)])
      if let some result := PrivilegePrerequisites.object? source cmd then
        let fields := [("staticContract",result.json)]
        if result.issue.isSome then
          return ← report level bad none
            (some ⟨"acl.privilege","This object class cannot accept the requested privileges"⟩)
            (profileName := name) (externalConditions := PrivilegePrerequisites.objectConditions)
            (extraFields := ("refutation",toJson "object-privilege") :: fields)
        if let some miss := PrivilegeTarget.missing? source cmd then
          return ← report level bad none
            (some ⟨"acl.missing_relation","A required privilege target is absent from the supplied relation inventory"⟩)
            (profileName := name) (externalConditions := PrivilegeTarget.conditions)
            (extraFields := [("refutation",toJson "closed-privilege-target"),("staticContract",miss.json result)])
        if let some direct := PrivilegeContract.DirectActions.inspect? cmd then
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none
            (profileName := name) (externalConditions := PrivilegeContract.DirectActions.conditions)
            (extraFields := [("staticContract",direct.json result)])
        return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def withAssumptions (reply : AssuranceReply) (conditions : List String) : AssuranceReply :=
  let existing := (reply.result.getObjVal? "externalConditions" >>= Lean.Json.getArr?).toOption.getD #[]
  {reply with result := reply.result.setObjVal! "externalConditions" (.arr (existing ++ conditions.toArray.map toJson))}

private def reportRoleCatalog (level : Assurance.Level) (source : String) (parametersPresent : Bool)
    (domain profile condition : String)
    (check : Option SchemaContract.Context → Option RoleContract.Catalog →
      Except SelectContract.Failure (RoleContract.State × Bool)) : IO AssuranceReply := do
  let name := some profile
  let bad := if level == .declarative then "invalid" else "rejected"
  if parametersPresent then
    return ← report level "unsupported" none (some ⟨domain ++ ".parameters", "This DDL has no parameters"⟩) (profileName := name)
  let decoded := do return (← SchemaContract.decodeEnvironment source, ← RoleContract.decode? source)
  let (schema, roles) ← match decoded with
    | .ok v => pure v
    | .error msg => return ← report level bad none (some ⟨domain ++ ".catalog", msg⟩) (profileName := name)
  match check schema roles with
  | .ok (output,unchanged) =>
    let before := (Lean.Json.parse source).toOption.getD (Lean.Json.mkObj [])
    match DefaultPrivilegeContract.readRegistry source with
    | .error msg => return ← report level bad none (some ⟨"default_privileges.catalog",msg⟩) (profileName := name)
    | .ok (some templates) =>
      unless DefaultPrivilegeContract.legal output templates do
        return ← report level "unsupported" none (some ⟨"default_privileges.catalog","This DDL also changes default privilege template dependencies"⟩) (profileName := name)
    | .ok none => pure ()
    let after := (before.setObjVal! "schemaState" (RoleContract.schemaJson output.schema)).setObjVal!
      "roleCatalog" (RoleContract.catalogJson output.roles)
    report level (if level == .declarative then "valid" else "checked") (some []) none unchanged
      (some []) name [condition]
      (outputCatalog := some after)
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportRole (level : Assurance.Level) (source : String) (params : Bool) (cmd : Advanced.RoleDDL) (fuel : Nat) :=
  reportRoleCatalog level source params "role" RoleContract.profileName
    "Standalone session and current role, complete role names and effective privileges. DROP clearance accounts for all shared dependencies and memberships across the cluster. Locks, hooks, concurrent DDL and commit are external." fun schema roles =>
      (RoleContract.check schema roles cmd fuel).map (fun c => (c.output,c.output == c.before))

private def reportRoleAction (level : Assurance.Level) (before : Lean.Json) (conditions : List String)
    (answer : RoleContract.OwnerActions.Answer) : IO AssuranceReply := do
  let name := some RoleContract.profileName
  match answer with
  | .reject code =>
    return ← report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql." ++ code,"Role action failed under the observed catalog facts"⟩)
      (profileName := name) (externalConditions := conditions)
      (extraFields := [("refutation",toJson "role-action")])
  | .update effect =>
    let same := effect == .unchanged
    return ← report level (if level == .declarative then "valid" else "checked") (some []) none
      same (some []) name conditions
      (outputCatalog := if same then some before else none)
      (extraFields := [("roleAction",effect.json)])

/-- A missing role catalog does not imply an empty role set. Keep the
ordinary transition checker authoritative whenever a catalog was supplied.
Only discharge facts independent of its omitted entries. -/
private def roleResult (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.RoleDDL) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let prior ← reportRole level source params cmd fuel
  unless supplied && !params && prior.exitCode == 3 do return prior
  let .ok diagnostic := prior.result.getObjVal? "diagnostic" | return prior
  unless (diagnostic.getObjValAs? String "code").toOption == some "role.catalog" do return prior
  let .ok before := Lean.Json.parse source | return prior
  let .ok fields := before.getObj? | return prior
  if ["foreignState","ownershipState","relationAlterState"].any fields.contains then
    let some cert := RoleContract.CatalogIdentities.check? source cmd | return prior
    return ← reportRoleAction level before RoleContract.CatalogIdentities.conditions cert.result.val
  unless fields.contains "tables" && fields.toList.all (fun (key,_) =>
      ["tables","schemaState","sessionSettings","currentDatabase","objectOwners","renameState","catalogObjects","rawModeVariables"].contains key) &&
      (fields.get? "rawModeVariables").all (· == .arr #[]) do return prior
  let .ok schema := SchemaContract.decodeEnvironment source | return prior
  let some cert := RoleContract.Prerequisites.check? ⟨schema,none⟩ cmd | return prior
  let name := some RoleContract.profileName
  if fields.toList.all (fun (key,_) => ["tables","schemaState","rawModeVariables"].contains key) &&
      fields.get? "tables" == some (.arr #[]) && schema.isSome == fields.contains "schemaState" then
    if let some names := schema then
      if let some proof := RoleContract.Removal.exclude? names cmd then
        return ← report level (if level == .declarative then "invalid" else "rejected") none
          (some ⟨"role.no_transition","An active role or schema owner cannot be removed. The first error depends on the actor."⟩)
          (profileName := name) (externalConditions := RoleContract.Prerequisites.conditions)
          (extraFields := [("roleExclusion",toJson proof.reason),("staticContract",cert.report)])
    else if let some proof := RoleContract.Removal.check? cmd then
      return ← report level (if level == .declarative then "valid" else "checked") (some []) none
        false (some []) name RoleContract.Removal.externalConditions
        (extraFields := [("roleEffect",proof.json),("rolePrerequisites",cert.report)])
    if schema.isNone then
      if let some _ := RoleContract.MembershipActions.exclude? cmd then
        return ← report level (if level == .declarative then "invalid" else "rejected") none
          (some ⟨"role.no_transition","pg_database_owner has implicit membership only. The first error depends on the other roles and the issuer."⟩)
          (profileName := name) (externalConditions := RoleContract.Prerequisites.conditions)
          (extraFields := [("roleExclusion",toJson "implicit-database-owner"),("staticContract",cert.report)])
      if let some c := RoleContract.MembershipActions.check? cmd then
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none
          false (some []) name RoleContract.MembershipActions.conditions
          (extraFields := [("roleEffect",c.json),("rolePrerequisites",cert.report)])
    if let some decision := RoleContract.Creation.check? schema cmd then
      match decision with
      | .create _ proof =>
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none
          false (some []) name RoleContract.Creation.externalConditions
          (extraFields := [("roleEffect",proof.plan.json),("rolePrerequisites",cert.report)])
      | .impossible proof =>
        return ← report level (if level == .declarative then "invalid" else "rejected") none
          (some ⟨"role.no_transition","No role transition is possible. The first error depends on the actor."⟩)
          (profileName := name) (externalConditions := RoleContract.Prerequisites.conditions)
          (extraFields := [("roleExclusion",toJson proof.reason),("staticContract",cert.report)])
  let mut conditions := RoleContract.Prerequisites.conditions
  let mut result := cert.residual
  let current := (fields.get? "currentDatabase").bind (·.getStr?.toOption)
  if fields.contains "currentDatabase" && !current.any SchemaContract.catalogName then return prior
  if ["objectOwners","renameState","catalogObjects"].any fields.contains then
    if current.isSome then return prior
    if let some decision := RoleContract.OwnerActions.check? source cmd then
      return ← reportRoleAction level before RoleContract.OwnerActions.conditions decision.result.val
    if let some inventory := RoleContract.OwnerActions.inventory? source then
      if let some edit := RoleContract.DatabaseActions.check? inventory cmd cert.raw then
        return ← reportRoleAction level before RoleContract.DatabaseActions.ownerConditions edit.val
      if let some edit := RoleContract.SessionActions.bindSelf? inventory cmd cert.raw then
        return ← reportRoleAction level before RoleContract.OwnerActions.conditions edit.val
    let some resolved := RoleContract.Owners.lookup? source cmd | return prior
    result := resolved
    conditions := (if fields.contains "objectOwners" then
      "objectOwners supplies the actor, session user and observed role flags. Missing names require a closed pg_authid key."
    else "The embedded owners inventory supplies the actor, session user and observed role flags. Missing names require a closed pg_authid key.") :: conditions
  else
    if fields.contains "sessionSettings" then
      let .ok (some settings) := SessionGucContract.decode source | return prior
      if let some _ := RoleContract.SessionAccess.aborted? settings cmd cert.raw then
        return ← report level (if level == .declarative then "invalid" else "rejected") none
          (some ⟨"postgresql.25P02","Current transaction is aborted"⟩) (profileName := name)
          (externalConditions := ["The primary session is in a failed transaction at command entry."])
          (extraFields := [("refutation",toJson "transaction-aborted")])
      let some facts := RoleContract.Session.project? settings schema | return prior
      if let some names := schema then
        if let some decision := RoleContract.SessionAccess.check? names facts current cmd cert.raw then
          return ← reportRoleAction level before RoleContract.SessionAccess.conditions decision.val
      if let .declaration false ref [] := cmd.edit then
        result := RoleContract.Session.resolve facts ref result
      else if facts.readOnly then return prior
      else if let some action := RoleContract.SessionActions.check? schema facts cmd cert.raw then
        return ← reportRoleAction level before RoleContract.SessionActions.sessionConditions action.val
      else if let some db := current then
        if let some decision := RoleContract.DatabaseActions.session? facts db cmd cert.raw then
          return ← reportRoleAction level before RoleContract.DatabaseActions.connectedConditions decision.val
      conditions := RoleContract.SessionActions.sessionConditions ++ conditions
    else if let some bad := RoleContract.SessionActions.invalidSelfCode? current cmd cert.raw then
      let scope := if current.isSome then RoleContract.DatabaseActions.connectedConditions
        else RoleContract.SessionActions.selfConditions
      return ← reportRoleAction level before scope (.reject bad.val)
    else if let some edit := RoleContract.SessionActions.self? cmd cert.raw then
      return ← report level (if level == .declarative then "valid" else "checked") (some []) none
        false (some []) name RoleContract.SessionActions.selfConditions
        (extraFields := [("roleAction",edit.val.json)])
    else if let some db := current then
      if let some edit := RoleContract.DatabaseActions.personal? db cmd cert.raw then
        let effect := Lean.Json.mkObj [("kind",toJson "ownSettings"),("database",toJson db),
          ("change",toJson edit.val)]
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none
          false (some []) name RoleContract.DatabaseActions.connectedConditions
          (extraFields := [("roleAction",effect)])
  match result with
  | .unchanged =>
    report level (if level == .declarative then "valid" else "checked") (some []) none true
      (some []) name conditions (outputCatalog := some before)
  | .reject state =>
    report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql." ++ state, RoleContract.Prerequisites.detail state⟩)
      (profileName := name) (externalConditions := conditions)
  | _ =>
    if fields.contains "sessionSettings" then return prior
    let some _ := RoleContract.exclusion? cmd
      | return {prior with result := prior.result.setObjVal! "staticContract" cert.report}
    let excluded ← report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"role.no_transition", "The role command fails under every actor. The first error depends on the catalog."⟩)
      (profileName := name) (externalConditions := conditions)
    return {excluded with result := excluded.result.setObjVal! "staticContract" cert.report}

private def reportRoleWithPrerequisites (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.RoleDDL) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let reply ← roleResult level source params cmd fuel supplied
  if supplied && !params && fuel == 1024 && reply.exitCode == 3 &&
      (reply.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption == some "role.catalog" then
    if let .ok prior := reply.result.getObjVal? "staticContract" then
      if let some c := RoleContract.Transitions.check? source cmd then
        let name := some RoleContract.profileName
        let conditions := RoleContract.Transitions.conditions
        let facts := [("staticContract",prior),("roleTransition",c.json)]
        if let some issue := c.issue then
          return ← report level (if level == .declarative then "invalid" else "rejected") none
            (some issue) (profileName := name) (externalConditions := conditions) (extraFields := facts)
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none
          false (some []) name conditions (extraFields := facts)
  let .settings setting := cmd.edit | return reply
  let literal := match setting.edit with
    | .set name (some value) => some (name,value)
    | .configuration (.special .implicit (.timeZone (.value v))) => some ("timezone",RoleContract.zoneText v)
    | _ => none
  if let some (name,value) := literal then
    if (RoleContract.numericLiteral name value).isSome then
      let code := (reply.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption
      if reply.exitCode == 0 || code == some "postgresql.22023" then
        let condition := if name.toLower == "timezone" then TimeZoneOffset.condition else RoleContract.Numbers.condition
        return withAssumptions reply [condition]
  unless (RoleContract.encodingInput setting.edit).isSome do return reply
  let code := (reply.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption
  unless reply.exitCode == 0 || code == some "postgresql.0A000" || code == some "postgresql.22023" do
    return reply
  if let .ok (some s) := SessionGucContract.decode source then
    if s.entries.any (fun e => e.name.toLower == "server_encoding" && e.current.display != "UTF8") then
      return ← report level "unsupported" none
        (some ⟨"role.parameter","Client encoding requires the database conversion catalog"⟩)
        (profileName := some RoleContract.profileName)
  return withAssumptions reply [ClientEncoding.condition]

private def reportMaterialization (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.MaterializationDDL) (fuel : Nat) : IO AssuranceReply := do
  let name := some MaterializationContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"materialization.parameters","The profile accepts unparameterized queries"⟩) (profileName := name)
  let state ← match MaterializationContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"materialization.catalog",e⟩) (profileName := name)
  let colls ← match Advanced.decodeCollationEnvJson source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"materialization.collations",e⟩) (profileName := name)
  match MaterializationContract.check (SelectContract.Profile.basicV37.withCollations colls) state cmd fuel with
  | .ok c =>
    let visible := c.after.stores.filter fun r => MaterializationContract.visible c.after r.id.name == some r.id.schema
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after) (some []) name
      ["Persistent plain relations, complete source rows and catalog coverage for registered names, including relation/implicit-array type names. Stored queries represent their bound definitions. Default tablespace and built-in type privileges are available. Locks, hooks, defaults for ACLs, concurrent changes and physical allocation are external."]
      (extraFields := [("outputMaterializationState",MaterializationContract.encode c.after), ("visibleRelations",toJson (visible.map (·.id)))])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportOperatorObject (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : OperatorObjectContract.Cmd) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some OperatorObjectContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"operator_object.parameters","Operator and aggregate declarations have no parameters"⟩) (profileName := name)
  let state ← match OperatorObjectContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"operator_object.catalog",e⟩) (profileName := name)
  match OperatorObjectContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after) (some []) name
      ["Complete name, operand type, aggregate overload, role/namespace privilege, operator link and dependency catalogs for registered names. Selectivity routines are stock pinned PostgreSQL functions. Locks, hooks, concurrent catalog effects and runtime planner estimates are external."]
      (extraFields := [("outputOperatorObjectState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && state.isNone && d.code == "operator_object.catalog" then
      let inspection := OperatorObjectContract.inspect? source cmd
      let fields := inspection.toList.map fun r => ("staticContract",r.json)
      if inspection.any (·.blocked) then
        return ← report level bad none
          (some ⟨"operator_object.postfix","PostgreSQL 16 has no postfix operators"⟩)
          (profileName := name) (externalConditions := OperatorObjectContract.conditions)
          (extraFields := ("refutation",toJson "postfix-operator") :: fields)
      if fuel == 1024 then
        if let some c := OperatorObjectContract.Transitions.check? source cmd then
          let assumptions := OperatorObjectContract.Transitions.conditions
          let details := ("operatorTransition",c.json) :: fields
          if let some state := c.issue then
            return ← report level bad none
              (some ⟨"postgresql." ++ state,"Operator or aggregate validation failed under the displayed catalog assumptions"⟩)
              (profileName := name) (externalConditions := assumptions) (extraFields := details)
          return ← report level (if level == .declarative then "valid" else "checked")
            (some []) none c.unchanged (some []) name assumptions (extraFields := details)
      return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportOperatorFamilyDefinition (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.OperatorFamilyDefinition) (fuel : Nat) : IO AssuranceReply := do
  let name := some OperatorFamilyDefinitionContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"opfamily.parameters","Operator classes and families have no parameter slots"⟩) (profileName := name)
  let env := do return (← OperatorFamilyDefinitionContract.decode source, ← ConversionContract.decode source)
  let .ok (st,cat) := env | return ← report level bad none (some ⟨"opfamily.catalog","Invalid operator family or identity inventory"⟩) (profileName := name)
  if fuel != 0 && st.isNone && cat.isNone then
    if let .ok doc := Lean.Json.parse source then
      if OperatorFamilyDefinitionContract.accessOnly doc then
        let .ok inventory := OperatorFamilyDefinitionContract.readAccess doc
          | return ← report level bad none (some ⟨"opfamily.access","Malformed namespace or access method inventory"⟩) (profileName := name)
        let some evidence := inventory.decide? cmd
          | return ← report level "unsupported" none (some ⟨"opfamily.access","Supply complete operator family and conversion catalogs for further lookup"⟩) (profileName := name)
        let conditions := ["Complete namespace list and effective CREATE permissions. The method names marked closed account for every matching index or table access method in pg_am. No concurrent changes, event triggers or extensions affecting lookup."]
        match evidence.val with
        | .reject code =>
          return ← report level bad none (some ⟨"postgresql." ++ code,"The namespace or index access method check failed"⟩)
            (profileName := name) (externalConditions := conditions) (extraFields := [("refutation",toJson "operator-family-access")])
        | .skip =>
          return ← report level (if level == .declarative then "valid" else "checked")
            (some []) none true (some []) name conditions (some doc)
  match OperatorFamilyDefinitionContract.check st cat cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after) (some []) name
      ["Registered operator, type, function and family names, access method descriptors, class defaults and member dependencies. Physical output records family, class, callable and ordering identities. External hooks and concurrent catalog changes are outside this profile."]
      (extraFields := [("outputOperatorFamilyDefinitionState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportOpFamily (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : OpFamilyContract.Cmd) (fuel : Nat) : IO AssuranceReply := do
  if let some rich := OperatorFamilyDefinitionContract.ofLegacy cmd then
    if (Lean.Json.parse source).toOption.any (fun doc =>
        (doc.getObjVal? "operatorFamilyDefinitionState").isOk || OperatorFamilyDefinitionContract.accessOnly doc) then
      return ← reportOperatorFamilyDefinition level source params rich fuel
  let name := some OpFamilyContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"opfamily.parameters","Operator classes and families have no parameters"⟩) (profileName := name)
  let state ← match OpFamilyContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"opfamily.catalog",e⟩) (profileName := name)
  match OpFamilyContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after) (some []) name
      ["Closed inventories of the touched operator class/family names, effective role/schema privileges, default classes, dependent members/indexes and pg_catalog.integer_ops callable signatures. Stock btree/hash access methods and ordinary catalog objects. Locks, hooks and concurrent changes are external."]
      (extraFields := [("outputOperatorFamilyState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportForeignTable (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : ForeignTableContract.Cmd) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some ForeignTableContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"foreign_table.parameters","Foreign table statements have no parameters"⟩) (profileName := name)
  let state ← match ForeignTableContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"foreign_table.catalog",e⟩) (profileName := name)
  let foreignState ← match ForeignContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"foreign_table.foreign_catalog",e⟩) (profileName := name)
  match ForeignTableContract.check foreignState state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after) (some []) name
      ["Complete target namespaces and effective foreign-server catalogs. IMPORT uses the registered PostgreSQL 16 postgres_fdw implementation, a working connection through the effective mapping, and the supplied remote catalog from that connection. The transition describes local catalog definitions. Remote data and execution, locks, hooks and concurrent changes are external."]
      (extraFields := [("outputForeignTableState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && state.isNone && foreignState.isNone && d.code == "foreign_table.catalog" then
      if let some inspected := ForeignTableContract.inspect? source cmd then
        let fields := [("staticContract",inspected.json)]
        if inspected.blocked then
          return ← report level bad none
            (some ⟨"foreign_table.bound","DEFAULT is not a partition bound datum"⟩)
            (profileName := name) (extraFields := ("refutation",toJson "foreign-bound") :: fields)
        if IndexContract.Lookup.compact source && (SuppliedUtility.check? source (.foreignTable cmd)).isNone then
          if let some blocked := SchemaRelationTargets.Foreign.check? source cmd then
            let message := if blocked.missing.isSome then "A required foreign table parent is absent"
              else "A foreign table cannot have the specified local declaration"
            return ← report level bad none (some ⟨blocked.code,message⟩)
              (profileName := name) (externalConditions := SchemaRelationTargets.conditions)
              (extraFields := [("refutation",toJson "foreign-declaration"),("staticContract",blocked.json inspected)])
        if let some denied := ForeignTableContract.Creation.reject? inspected then
          return ← report level bad none
            (some ⟨"foreign_table.option_key","A foreign table option name contains an equals sign"⟩)
            (profileName := name)
            (extraFields := [("refutation",toJson "foreign-option-key"),("staticContract",denied.json)])
        if let some plan := ForeignTableContract.Creation.check? inspected then
          return ← report level (if level == .declarative then "valid" else "checked")
            (some []) none false (some []) name ForeignTableContract.Creation.conditions
            (extraFields := [("staticContract",plan.json)])
        if let some c := ForeignTableContract.ServerLookup.inspect? source (.foreignTable cmd) then
          return ← report level bad none (some c.issue) (profileName := name)
            (externalConditions := ForeignTableContract.ServerLookup.conditions)
            (extraFields := ("foreignServerLookup",c.json) :: fields)
        return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportCallableDefinition (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.CallableDefinition) (fuel : Nat) : IO AssuranceReply := do
  let name := some CallableDefinitionContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"callable_definition.parameters","DDL has no parameters"⟩) (profileName := name)
  let state ← match CallableDefinitionContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"callable_definition.catalog",e⟩) (profileName := name)
  match CallableDefinitionContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after) (some []) name
      ["Complete catalog names, selected function signatures, strictness, binary coercions, permissions, reciprocal operator links and fresh OIDs. Stock routine creation privileges for fresh aggregates. Function execution, concurrent DDL, extension hooks and dependency contexts outside the projected catalogs are external."]
      (extraFields := [("outputCallableDefinitionState",toJson c.after),
        ("changedCallableDependencies",toJson (CallableDefinitionContract.changedDependencies c.before c.after))])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportCreateCollation (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.CreateCollation) (fuel : Nat) : IO AssuranceReply := do
  let name := some CollationDefinitionContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"create_collation.parameters","DDL has no parameter slots"⟩) (profileName := name)
  let state ← match CollationDefinitionContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"create_collation.catalog",e⟩) (profileName := name)
  match CollationDefinitionContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after) (some []) name
      ["The namespace, privileges and collation identities are complete for the referenced names. Locale canonicalization, availability and actual versions are observations of the installed libc and ICU providers. The session is outside an extension script. Concurrent DDL and event triggers are external."]
      (extraFields := [("outputCollationDefinitionState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportSearchDefinition (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.SearchDefinition) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some SearchDefinitionContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"create_text_search.parameters","DDL has no parameter slots"⟩) (profileName := name)
  let state ← match SearchDefinitionContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"create_text_search.catalog",e⟩) (profileName := name)
  match SearchDefinitionContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after) (some []) name
      ["The supplied namespace, privileges, support-function signatures and text search identities are complete for the referenced names. Dictionary files and installed initialization methods are taken from the supplied environment. The session is outside an extension script. Concurrent DDL and event triggers are external."]
      (extraFields := [("outputSearchDefinitionState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    -- Keep the standalone public-namespace proof and its exact SQLSTATE
    -- when the later utility check can derive one.
    if supplied && fuel == 1024 && state.isNone && SearchDefinitionContract.Prerequisites.compact source &&
        (SuppliedUtility.check? source (.searchDefinition cmd)).isNone then
      let fields := [("staticContract",SearchDefinitionContract.Prerequisites.report cmd)]
      if let some exclusion := SearchDefinitionContract.Prerequisites.exclude? cmd then
        return ← report level bad none (some ⟨exclusion.code,exclusion.message⟩) (profileName := name)
          (externalConditions := SearchDefinitionContract.Prerequisites.conditions)
          (extraFields := ("refutation",toJson "all-search-definition-catalogs") :: fields)
      if let some c := SearchDefinitionContract.Bindings.create? source cmd then
        return ← reportSearchBinding level name c (SearchDefinitionContract.Prerequisites.report cmd)
      return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportStructuredType (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.StructuredTypeDDL) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some StructuredTypeContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"structured_type.parameters","DDL has no parameters"⟩) (profileName := name)
  let state ← match StructuredTypeContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"structured_type.catalog",e⟩) (profileName := name)
  match StructuredTypeContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after) (some []) name
      ["Complete type, relation, support-function, btree operator class and collation lookups. OID allocations and privileges come from the supplied catalog. Concurrent DDL, extension hooks and execution of user-defined support functions are external."]
      (extraFields := [("outputStructuredTypeState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && state.isNone && d.code == "structured_type.coverage" then
      if let some inspected := StructuredTypeContract.inspect? source cmd then
        let fields := [("staticContract",inspected.json)]
        if !inspected.possible then
          return ← report level bad none (some ⟨"structured_type.shape","Incompatible range options or composite attribute operations"⟩)
            (profileName := name) (extraFields := ("refutation",toJson "type-definition") :: fields)
        if let some t := TypeDefinitionContract.Transitions.structured? source cmd then
          let items := ("typeTransition",t.json) :: fields
          if let some state := t.issue then
            return ← report level bad none
              (some ⟨"postgresql." ++ state,"Type operation failed under the displayed catalog assumptions"⟩)
              (profileName := name) (externalConditions := t.conditions) (extraFields := items)
          return ← report level (if level == .declarative then "valid" else "checked")
            (some []) none false (some []) name t.conditions (extraFields := items)
        return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportBaseType (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.BaseTypeDDL) (fuel : Nat) : IO AssuranceReply := do
  let name := some BaseTypeContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"base_type.parameters","Type definitions have no parameters"⟩) (profileName := name)
  let state ← match BaseTypeContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"base_type.catalog",e⟩) (profileName := name)
  match BaseTypeContract.check state cmd fuel with
  | .ok c =>
    let changed := c.after.types.filter fun t => !c.before.types.contains t
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after) (some []) name
      ["PostgreSQL 16, 64-bit Datum, stock catalog hooks and no concurrent DDL. Complete type and support-function name resolution, domain descendants, owner privileges and reserved OIDs. Dependencies cover the projected namespace, pg_proc and pg_type edges. Type I/O invocation, extension membership, custom ACLs and default-expression dependencies are external."]
      (extraFields := [("outputBaseTypeState",toJson c.after),
        ("changedTypeDependencies",toJson (changed.flatMap (BaseTypeContract.dependencies c.after)))])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportRelationAlteration (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.RelationAlteration) (fuel : Nat) : IO AssuranceReply := do
  let name := some RelationAlterContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"relation_alter.parameters","Relation alterations has no parameters"⟩) (profileName := name)
  if fuel == 0 then return ← report level "inconclusive" none (some ⟨"relation_alter.budget","Transition budget exhausted"⟩) (profileName := name)
  let state ← match RelationAlterContract.decode source with
    | .ok (some s) => pure s
    | .ok none =>
      if let some (result,conditions) := RelationRuleLookup.alter? source cmd then
        match result with
        | .rejected code =>
          return ← report level bad none
            (some ⟨"postgresql." ++ code,"The PostgreSQL relation or tablespace lookup failed"⟩)
            (profileName := name) (externalConditions := conditions)
            (extraFields := [("refutation",toJson "relation-alter-lookup")])
        | .skipped | .unchanged =>
          return ← report level (if level == .declarative then "valid" else "checked")
            (some []) none true (some []) name conditions
            (extraFields := [("skipped",toJson (result == .skipped))])
      if let some cert := RelationIdentityLookup.inspect? source cmd then
        let conditions := RelationIdentityLookup.conditions
        let fields := [("relationIdentityCheck",cert.json)]
        if cert.plan.test.unchanged then
          return ← report level (if level == .declarative then "valid" else "checked")
            (some []) none true (some []) name conditions
            (extraFields := ("skipped",toJson false) :: fields)
        return ← report level bad none
          (some ⟨"postgresql.55000","The column lacks the required identity or generation expression"⟩)
          (profileName := name) (externalConditions := conditions)
          (extraFields := ("refutation",toJson "relation-identity") :: fields)
      return ← report level "unsupported" none (some ⟨"relation_alter.catalog","Supply the relation, schema and tablespace inventory"⟩) (profileName := name)
    | .error e => return ← report level bad none (some ⟨"relation_alter.catalog",e⟩) (profileName := name)
  match RelationAlterContract.check state cmd with
  | .ok c =>
    let slots := if (state.relationships.bind (·.identitySlots)).isSome then
      ["Identity slots close the generated sequence names in their table schemas. Unoccupied slots also exclude type-name collisions. Each owned permanent int4 sequence has only its internal dependency, the same owner as the table and no competing use or dependent objects."]
      else []
    let extra := if (state.relationships.bind (·.environment)).isSome then
      ["The alteration environment supplies exact heap owners, complete roles and visible collations for closed names. The independent heaps have no unlisted dependencies. Stock scalar casts apply when asserted. The successor compares projected catalog fields. A physical rewrite may still occur."]
      else []
    report level (if level == .declarative then "valid" else "checked") (some []) none (state == c.after) (some []) name
      (["The relation inventory closes the requested names across the search path. Local catalog transitions use the supplied ownership, storage, dependency and row metadata. Locks, event triggers and concurrent changes are external."] ++ extra ++ slots)
      (extraFields := [("outputRelationAlterState",toJson c.after)])
  | .error (.rejected sqlstate) => report level bad none (some ⟨"postgresql." ++ sqlstate,"PostgreSQL rejects this relation alteration in the supplied catalog"⟩) (profileName := name)
  | .error (.uncovered detail) => report level "unsupported" none (some ⟨"relation_alter.coverage",detail⟩) (profileName := name)

private def reportWrittenDomain (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.WrittenDomain) (fuel : Nat) : IO AssuranceReply := do
  let name := some WrittenDomainContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"domain.parameters","Domain DDL has no parameters"⟩) (profileName := name)
  if fuel == 0 then return ← report level "inconclusive" none (some ⟨"domain.budget","Transition budget exhausted"⟩) (profileName := name)
  let state ← match WrittenDomainContract.decode source with
    | .ok (some s) => pure s
    | .ok none => return ← report level "unsupported" none (some ⟨"domain.catalog","Supply the domain type, schema, collation and value inventory"⟩) (profileName := name)
    | .error e => return ← report level bad none (some ⟨"domain.catalog",e⟩) (profileName := name)
  match WrittenDomainContract.check state cmd with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (state == c.after) (some []) name
      ["The supplied inventory closes the referenced type and schema names, visible collations, roles and effective privileges. Stored-value scans cover every dependent column. Type or DDL hooks and concurrent changes are external."]
      (extraFields := [("outputDomainState",toJson c.after)])
  | .error (.rejected sqlstate) => report level bad none (some ⟨"postgresql." ++ sqlstate,"PostgreSQL rejects this domain definition in the supplied catalog"⟩) (profileName := name)
  | .error (.uncovered detail) => report level "unsupported" none (some ⟨"domain.coverage",detail⟩) (profileName := name)

private def reportTypeDefinition (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.TypeDefinition) (fuel : Nat) : IO AssuranceReply := do
  if let some bc := BaseTypeContract.storageCommand cmd then
    if ((Lean.Json.parse source).toOption.bind fun j => (j.getObjVal? "baseTypeState").toOption).isSome then
      return ← reportBaseType level source params bc fuel
  if let some d := WrittenDomainContract.ofTypeDefinition cmd then
    if ((Lean.Json.parse source).bind (·.getObjVal? "domainState")).isOk then
      return ← reportWrittenDomain level source params d fuel
  let name := some TypeDefinitionContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"type_definition.parameters","Type definition DDL has no parameters"⟩) (profileName := name)
  let state ← match TypeDefinitionContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"type_definition.catalog",e⟩) (profileName := name)
  match TypeDefinitionContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after) (some []) name
      ["Complete registered type, schema, ownership, base USAGE, and dependency metadata. Domain scans cover all stored direct/transitive domain cells or declare incomplete evidence. Composite edits require isolation from typed tables and containing columns. Hooks, locks and concurrent changes are external."]
      (extraFields := [("outputTypeDefinitionState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportConversion (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.ConversionDDL) (fuel : Nat) : IO AssuranceReply := do
  let name := some ConversionContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"conversion.parameters","Conversion DDL has no parameters"⟩) (profileName := name)
  let state ← match ConversionContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"conversion.catalog",e⟩) (profileName := name)
  match ConversionContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after) (some []) name
      ["Complete named type/function, language, conversion and dependency catalogs under the effective search path. This certifies DDL registration, signatures, privileges and catalog dependencies. Function behavior and representation semantics are external."]
      (extraFields := [("outputConversionState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportExtension (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.ExtensionDDL) (fuel : Nat) : IO AssuranceReply := do
  let name := some ExtensionContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"extension.parameters","Extension DDL has no parameters"⟩) (profileName := name)
  let state ← match ExtensionContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"extension.catalog",e⟩) (profileName := name)
  match ExtensionContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.evidence.after) (some []) name
      ["Stable database-local extension projection with exact effective control parameters, script bytes, namespace privileges, membership dependencies and initial ACLs. External event triggers, concurrent changes and file replacement are excluded."]
      (extraFields := [("outputExtensionState",toJson c.evidence.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportTablespace (level : Assurance.Level) (source : String) (path : Option String)
    (params : Bool) (cmd : Advanced.TablespaceDDL) (fuel : Nat) : IO AssuranceReply := do
  let name := some TablespaceContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"tablespace.parameters","Tablespace DDL has no parameters"⟩) (profileName := name)
  let src ← path.mapM IO.FS.readFile
  let decoded := do return (← SchemaContract.decodeEnvironment source, ← RoleContract.decode? source, ← TablespaceContract.decodeInventory source src)
  let (schema,roles,inventory) ← match decoded with
    | .ok data => pure data
    | .error e => return ← report level bad none (some ⟨"tablespace.catalog",e⟩) (profileName := name)
  match TablespaceContract.check schema roles inventory cmd fuel with
  | .ok c =>
    let raw := (Lean.Json.parse source).toOption.getD (Lean.Json.mkObj [])
    if c.before != c.after && ["privilegeState","defaultPrivilegeState"].any (fun key => (raw.getObjVal? key).isOk) then
      return ← report level "unsupported" none (some ⟨"tablespace.projection","Combined ACL registries require independent tablespace address and dependency updates"⟩) (profileName := name)
    if c.before != c.after && (raw.getObjVal? "databaseMove").isOk then
      return ← report level "unsupported" none (some ⟨"tablespace.projection","A saved database move requires refreshed tablespace destination facts"⟩) (profileName := name)
    let after := TablespaceContract.updatedRoles c.after c.ctx cmd
    let result := raw.setObjVal! "roleCatalog" (RoleContract.catalogJson after.roles)
    let result := if path.isNone then result.setObjVal! "tablespaceState" (toJson c.after) else result
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after)
      (some []) name ["PostgreSQL 16 standalone commands in a stable cluster, with complete tablespace/role inventories, physical occupancy and verified storage provisioning. Location effects, file ownership, locks, hooks and commit are external."]
      (some result) (extraFields := [("outputTablespaceState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportComment (level : Assurance.Level) (source : String) (path : Option String)
    (params : Bool) (cmd : Advanced.CommentOn) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some CommentContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"comment.parameters","Object comments have no parameters"⟩) (profileName := name)
  let src ← path.mapM IO.FS.readFile
  let decoded := do return (← SchemaContract.decodeEnvironment source, ← RoleContract.decode? source, ← CommentContract.decodeSource source src)
  let (schema,roles,inventory) ← match decoded with
    | .ok data => pure data
    | .error e => return ← report level bad none (some ⟨"comment.catalog",e⟩) (profileName := name)
  if supplied && path.isNone && inventory.isNone && fuel > 0 then
    if let some c := ExtensionContract.Addresses.Relation.inspect? source cmd then
      let conditions := ["PostgreSQL 16.15 with complete relation and schema addresses for each closed name, live physical user attributes, stable effective path, schema USAGE and ownership.",
        "Only the addressed description is written. The old description is unknown."]
      match c.verdict with
      | .reject code =>
        return ← report level bad none
          (some ⟨"postgresql." ++ code,"Object address, relation kind or ownership failed"⟩)
          (profileName := name) (externalConditions := conditions)
          (extraFields := [("refutation",toJson "extension-address")])
      | .write addr =>
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none false
          (some []) name conditions
          (extraFields := [("commentAddress",toJson addr),("commentCatalog",toJson "pg_description"),
            ("descriptionChange",toJson (cmd.text.filter (!·.isEmpty)))])
  match CommentContract.check schema roles inventory cmd fuel supplied with
  | .ok c =>
    let store := c.address.map fun a => if CommentContract.classShared a.catalog then "pg_shdescription" else "pg_description"
    let warnings := if c.address.isSome then [] else ["database does not exist"]
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after) (some []) name
      ["Exact database and role context; complete catalog addresses for the named objects, including shadowing relations, live physical attributes and current comments. Effective search path, schema USAGE, ownership and role administration are stable."]
      (extraFields := [("commentAddress",toJson c.address),("commentCatalog",toJson store),("outputCommentState",toJson c.after),("warnings",toJson warnings)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && path.isNone && inventory.isNone && d.code == "comment.catalog" then
      if let some details := CommentContract.Prerequisites.inspect? source cmd then
        if let some miss := ClosedObjectTarget.comment? details then
          return ← report level bad none
            (some ⟨"comment.missing_relation","The relation required by COMMENT is absent"⟩)
            (profileName := name) (externalConditions := ClosedObjectTarget.conditions)
            (extraFields := [("refutation",toJson "closed-comment-target"),("staticContract",miss.json)])
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportDefaultAction (level : Assurance.Level)
    (action : DefaultPrivilegeContract.Actions.Action)
    (extra : List (String × Lean.Json) := []) : IO AssuranceReply :=
  report level (if level == .declarative then "valid" else "checked") (some []) none false
    (some []) (some DefaultPrivilegeContract.profileName) DefaultPrivilegeContract.Actions.conditions
    (extraFields := ("defaultPrivilegeAction",action.json) :: extra)

private def reportDefaultPrivileges (level : Assurance.Level) (source : String) (path : Option String)
    (params : Bool) (cmd : Advanced.DefaultPrivileges) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some DefaultPrivilegeContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"default_privileges.parameters","Default privilege DDL has no parameters"⟩) (profileName := name)
  let seqSource ← path.mapM IO.FS.readFile
  let parsed := do return (← SchemaContract.decodeEnvironment source, ← RoleContract.decode? source,
    ← DefaultPrivilegeContract.readRegistry source, ← SequenceContract.readState source seqSource)
  let (schema,roles,state,seqs) ← match parsed with
    | .ok data => pure data
    | .error e => return ← report level bad none (some ⟨"default_privileges.catalog",e⟩) (profileName := name)
  match DefaultPrivilegeContract.check schema roles state seqs cmd fuel with
  | .ok c =>
    let after := DefaultPrivilegeContract.withRoles c.session c.after
    let raw := (Lean.Json.parse source).toOption.getD (Lean.Json.mkObj [])
    let out := (raw.setObjVal! "defaultPrivilegeState" (toJson c.after)).setObjVal! "roleCatalog" (RoleContract.catalogJson after.roles)
    let out := c.afterSequences.toList.foldl SequenceContract.updateState out
    let extras := c.afterSequences.toList.map (fun inv => ("outputSequenceState",SequenceContract.inventoryJson inv))
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after)
      (some []) name ["Complete pg_default_acl templates in the current database with owner-issued entries, effective role memberships and external object dependency clearance. Stable UTF-8 session, ordinary privileges, no event triggers or concurrent changes."]
      (some out) (extraFields := extras)
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && path.isNone && roles.isNone && state.isNone && seqs.isNone &&
        d.code == "default_privileges.catalog" then
      if let some ctx := schema then
        if DefaultPrivilegeContract.Actions.namesOnly source then
          if let some decision := DefaultPrivilegeContract.Actions.named? ctx cmd then
            match decision with
            | .change c => return ← reportDefaultAction level c.effect
            | .reject code _ =>
              return ← report level bad none (some ⟨"postgresql." ++ code,"Default privilege lookup or grant failed"⟩)
                (profileName := name) (externalConditions := DefaultPrivilegeContract.Actions.conditions)
                (extraFields := [("refutation",toJson "default-privilege-action")])
        return ← report level "unsupported" none (some d) (profileName := name)
      if let some result := DefaultPrivilegePrerequisites.inspect? source cmd then
        let fields := [("staticContract",result.json)]
        if let some issue := result.issue then
          let (code,message) := DefaultPrivilegePrerequisites.diagnostic issue
          return ← report level bad none (some ⟨code,message⟩) (profileName := name)
            (externalConditions := DefaultPrivilegePrerequisites.conditions)
            (extraFields := ("refutation",toJson "default-privilege") :: fields)
        if let some c := DefaultPrivilegeContract.Actions.global? result then
          let inputs := result.json.setObjVal! "status" (toJson "valid")
          return ← reportDefaultAction level c.effect [("staticContract",inputs)]
        return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportSequence (level : Assurance.Level) (tables : Advanced.Catalog) (source : String)
    (path : Option String) (params : Bool) (cmd : Advanced.SequenceDDL) (fuel : Nat) : IO AssuranceReply := do
  let name := some SequenceContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"sequence.parameters", "Sequence DDL has no parameters"⟩) (profileName := name)
  let stateSource ← path.mapM IO.FS.readFile
  let parsed := do return (← SchemaContract.decodeEnvironment source, ← RoleContract.decode? source,
    ← NominalContract.decode? source, ← SequenceContract.readState source stateSource, ← DefaultPrivilegeContract.readRegistry source, ← PrivilegeContract.decode source)
  let (schema,roles,types,state,defaults,acl) ← match parsed with
    | .ok result => pure result
    | .error e => return ← report level bad none (some ⟨"sequence.catalog",e⟩) (profileName := name)
  match DefaultPrivilegeContract.checkSequence tables schema roles types state defaults acl cmd fuel with
  | .ok c =>
    let mut doc := (Lean.Json.parse source).toOption.getD (Lean.Json.mkObj [])
    doc := SequenceContract.updateState doc c.output.sequences
    if let some registry := c.outputTemplates then doc := doc.setObjVal! "defaultPrivilegeState" (toJson registry)
    if let some installed := c.installedAcl then doc := doc.setObjVal! "privilegeState" (toJson installed)
    if c.before.types.relations != c.output.types.relations then
      if ["indexState","transactionControl"].any (fun key => (doc.getObjVal? key).isOk) then
        return ← report level "unsupported" none (some ⟨"sequence.catalog_projection",
          "This creation also changes the supplied index or locking relation inventory"⟩) (profileName := name)
      let typeDoc := (doc.getObjVal? "typeCatalog").toOption.getD (Lean.Json.mkObj [])
      let rel := ((typeDoc.getObjVal? "relations") >>= (·.getArr?)).toOption.getD #[]
      let added := (c.output.types.relations.filter (!c.before.types.relations.contains ·)).map toJson
      doc := doc.setObjVal! "typeCatalog" (typeDoc.setObjVal! "relations" (Lean.Json.arr (rel ++ added.toArray)))
    if c.output.roles.roles != c.before.roles.roles then doc := doc.setObjVal! "roleCatalog" (RoleContract.catalogJson c.output.roles.roles)
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.output)
      (some []) name ["Ordinary sequences, standalone base-table columns, a stock pg_catalog and fully defined types. Temporary sequences use the supplied backend namespace and effective database TEMP privilege. The sequence snapshot gives complete namespaces, effective schema ACLs, complete relation and type lookup for the respective closed names, actual counters and ownership dependencies.",
        "Autocommit success without concurrent changes, extension scripts, event triggers, recovery or storage failures. Session-local nextval caches and WAL records are outside the projection."]
      (some doc) (extraFields := [("outputSequenceState",SequenceContract.inventoryJson c.output.sequences)] ++
        c.installedAcl.toList.map fun acl => ("outputPrivilegeState",toJson acl))
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if path.isNone && d.code == "sequence.catalog" then
      if let some c := SequenceContract.Lookup.inspect? source tables cmd then
        let conditions := SequenceContract.Lookup.conditions
        if let .refuse code := c.action then
          return ← report level bad none (some ⟨"postgresql." ++ code,"Sequence lookup or parameter check failed"⟩)
            (profileName := name) (externalConditions := conditions)
            (extraFields := [("refutation",toJson "sequence-lookup")])
        let unchanged := c.action.unchanged
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none
          unchanged (some []) name conditions (some c.catalog) (extraFields := c.fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

deriving instance Lean.FromJson for DatabaseContract.MoveSite

private def reportDatabase (level : Assurance.Level) (source : String) (params : Bool) (cmd : Advanced.DatabaseDDL) (fuel : Nat) :=
  reportRoleCatalog level source params "database" DatabaseContract.profileName
    "Standalone PostgreSQL 16 statement with accurate cluster roles, database layout, template and activity clearances. Locks, filesystem operations, object hooks, concurrent sessions and commit are external."
    fun schema roles => do
      let site ← (do
        let obj ← (← Lean.Json.parse source).getObj?
        (obj.get? "databaseMove").mapM Lean.fromJson? : Except String (Option DatabaseContract.MoveSite)).mapError
          (SelectContract.invalid "database.move_site")
      let c ← DatabaseContract.check schema roles cmd fuel site
      if c.output != c.before && (cmd.edit matches .drop .. | .move _ | .alter [.argument "tablespace" _] | .owner _ | .create _) &&
          (Lean.Json.parse source >>= (·.getObjVal? "tablespaceState")).isOk then
        throw (SelectContract.unsupported "database.tablespace_projection" "Refresh tablespace occupancy and role dependencies after database DDL")
      return (c.output,c.output == c.before)

private def reportEnum (level : Assurance.Level) (schemaSource : String) (parametersPresent : Bool)
    (cmd : Advanced.EnumDDL) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some EnumContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if parametersPresent then
    return ← report level "unsupported" none (some ⟨"enum_parameters", "Enum DDL has no parameters"⟩) (profileName := name)
  let types ← match NominalContract.decode? schemaSource with
    | .ok types => pure types
    | .error e => return ← report level bad none (some ⟨"type_catalog", e⟩) (profileName := name)
  match EnumContract.check types cmd fuel with
  | .ok cert =>
    let schema ← match Lean.Json.parse schemaSource with
      | .ok schema => pure schema
      | .error e => return ← report level bad none (some ⟨"type_catalog", e⟩) (profileName := name)
    report level (if level == .declarative then "valid" else "checked") (some []) none
      (cert.before == cert.output) (some []) name EnumContract.reportConditions (some (EnumContract.outputJson schema cert.output))
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && types.isNone && d.code == "type_catalog_missing" then
      if let some inspected := EnumContract.inspect? schemaSource cmd then
        let fields := [("staticContract",inspected.json)]
        if !inspected.possible then
          return ← report level bad none (some ⟨"enum.labels","Illegal enum label, duplicate label or self-referential edit"⟩)
            (profileName := name) (extraFields := ("refutation",toJson "labels") :: fields)
        if let some plan := EnumContract.Actions.plan? inspected then
          return ← report level (if level == .declarative then "valid" else "checked")
            (some []) none false (some []) name EnumContract.Actions.conditions
            (extraFields := [("staticContract",plan.json)])
        return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportCreateSchema (level : Assurance.Level) (source : String) (cmd : Advanced.CreateSchema)
    (fuel : Nat) (supplied : Bool := false) : IO AssuranceReply := do
  let name := some SchemaContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  let ctx ← match SchemaContract.decodeEnvironment source with
    | .ok ctx => pure ctx
    | .error msg => return ← report level bad none (some ⟨"environment.schemaState", msg⟩) (profileName := name)
  match SchemaContract.check ctx cmd fuel with
  | .ok cert =>
    report level (if level == .declarative then "valid" else "checked") (some []) none false (some []) name
      ["Supplied namespace and role inventories are complete for the current database and session; database CREATE and SET ROLE privileges are effective.",
       "Ordinary standalone UTF-8 PostgreSQL 16 session with system table modifications disabled, outside extension scripts. Concurrency, event triggers and execution are external."]
      (extraFields := [("schemaCreated", toJson cert.created),
        ("outputNamespaces", SchemaContract.namespacesJson cert.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && ctx.isNone && d.code == "schema.environment" then
      if let some cert := SchemaPrerequisites.inspect? source cmd [] then
        if IndexContract.Lookup.compact source then
          if let some reason := SchemaExclusions.issue cmd [] then
            return ← report level bad none (some ⟨reason.code,reason.message⟩)
              (profileName := name) (externalConditions := SchemaExclusions.conditions)
              (extraFields := [("refutation",toJson "schema-creation"),("staticContract",reason.json cert)])
          if let some r := SchemaCreation.check? source cmd then
            let plan := r.proof.plan
            return ← report level (if level == .declarative then "valid" else "checked")
              (some []) none false (some []) (some SchemaCreation.profileName) plan.conditions
              (extraFields := [("schemaEffect",plan.json)])
        return ← report level "unsupported" none (some d) (profileName := name)
          (extraFields := [("staticContract",cert.json)])
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportSchemaElements (level : Assurance.Level) (source : String) (h : Advanced.CreateSchema)
    (elements : List Advanced.SchemaElement) (fuel : Nat) (supplied : Bool := false) : IO AssuranceReply := do
  let name := some SchemaElementContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  let env := do return (← SchemaContract.decodeEnvironment source, ← DDLContract.SchemaCreate.decode source,
                        ← Advanced.decodeCollationEnvJson source, ← IndexDefinitionContract.decode source)
  let .ok (ctx,outer,collations,layout) := env | return ← report level bad none (some ⟨"schema_element.environment","Malformed schema or relation inventory"⟩) (profileName := name)
  match SchemaElementContract.check (SelectContract.Profile.basicV37.withCollations collations) ctx outer h elements fuel layout with
  | .ok c =>
    let out := c.after
    let seqs := out.sequences.map fun (sequenceName,params,persistence) => Lean.Json.mkObj [
      ("name",toJson sequenceName),("parameters",toJson params),
      ("persistence",toJson (if persistence == Advanced.TablePersistence.unlogged then "u" else "p"))]
    let views := out.views.views.map fun v => Lean.Json.mkObj [
      ("name",toJson v.name),("columns",toJson (v.columns.map (·.name)))]
    return ← report level (if level == .declarative then "valid" else "checked") (some []) none false (some []) name
      ["The schema and namespace inventories describe the creating session. The object report projects the new namespace under its requested owner. Default ACLs, event triggers and concurrent DDL are external."]
      (extraFields := [("schemaCreated",toJson true),("outputNamespaces",SchemaContract.namespacesJson c.header.after),
        ("schemaTables",ddlCatalogJson out.tables "{}"),("schemaViews",toJson views),("schemaSequences",toJson seqs),
        ("schemaIndexes",toJson (((out.indexes.map (·.name)) ++ out.writtenIndexes.map (·.name)).eraseDups)),
        ("schemaIndexDefinitions",toJson out.writtenIndexes),("schemaRelations",toJson out.ns.relations)])
  | .error (.invalid d) => return ← report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if supplied && ctx.isNone && d.code == "schema.environment" then
      if let some cert := SchemaPrerequisites.inspect? source h elements then
        let fields := [("staticContract",cert.json)]
        if cert.issue.isSome then
          return ← report level bad none
            (some ⟨"schema_element.shape","This schema child cannot succeed in a fresh namespace"⟩)
            (profileName := name) (externalConditions := SchemaPrerequisites.conditions)
            (extraFields := ("refutation",toJson "schema-element") :: fields)
        if IndexContract.Lookup.compact source then
          if let some reason := SchemaExclusions.issue h elements then
            return ← report level bad none (some ⟨reason.code,reason.message⟩)
              (profileName := name) (externalConditions := SchemaExclusions.conditions)
              (extraFields := [("refutation",toJson "schema-creation"),("staticContract",reason.json cert)])
          if let some c := InitialCatalog.SchemaMaterialization.children? source h elements then
            let fields := [("schemaChildren",c.json),("staticContract",cert.json)]
            if let some code := c.issue then
              return ← report level bad none
                (some ⟨"postgresql." ++ code,"The schema header or a child command failed under the stated catalog assumptions."⟩)
                (profileName := name) (externalConditions := c.conditions) (extraFields := fields)
            return ← report level (if level == .declarative then "valid" else "checked")
              (some []) none false (some []) name c.conditions
              (extraFields := ("catalogUnchanged",toJson false) :: fields)
        return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    if ctx.isSome && SchemaOuterChildren.relevant elements &&
        ["ddl.column_definition","schema_element.context"].contains d.code then
      match SchemaOuterChildren.check (SelectContract.Profile.basicV37.withCollations collations)
          source ctx h elements fuel with
      | .error (.invalid e) => return ← report level bad none (some e) (profileName := name)
      | .error (.inconclusive e) => return ← report level "inconclusive" none (some e) (profileName := name)
      | .error (.unsupported _) => pure ()
      | .ok c =>
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none
          false (some []) name SchemaOuterChildren.conditions
          (extraFields := [("schemaCreated",toJson true),("outputNamespaces",SchemaContract.namespacesJson c.header.after),
            ("schemaTables",ddlCatalogJson c.after.tables "{}"),("schemaRelations",toJson c.after.relations),
            ("schemaViews",Lean.Json.arr #[]),("schemaSequences",Lean.Json.arr #[]),
            ("schemaIndexes",Lean.Json.arr #[]),("schemaIndexDefinitions",Lean.Json.arr #[])] ++
            c.after.storage.toList.map (fun v => ("schemaTableStorage",toJson v)) ++
            c.after.privileges.toList.map (fun v => ("schemaPrivilegeState",toJson v)))
    return ← report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => return ← report level "inconclusive" none (some d) (profileName := name)

private def misplacedDestination (level : Assurance.Level) (site : Advanced.IntoPlacement)
    (target : Advanced.SelectIntoTarget) (child : Advanced.Query) : IO AssuranceReply := do
  let profile := some SelectIntoContract.profileName
  if let some _ := SelectIntoContract.reject? site target child then
    return ← report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql.42601","INTO is only allowed on the first SELECT of the outer query"⟩)
      (profileName := profile)
  report level "unsupported" none (some ⟨"select_into.left","Check the earlier set operand first"⟩)
    (profileName := profile)

private def reportSelectInto (level : Assurance.Level) (tables : Advanced.Catalog) (ps : SelectContract.ParameterEnv)
    (source : String) (t : Advanced.SelectIntoTarget) (q : Advanced.Query) (fuel : Nat) : IO AssuranceReply := do
  let name := some SelectIntoContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  let input := do
    let view ← ViewDefinitionContract.decode source
    let inventory ← DDLContract.SchemaCreate.decode source
    let alias := t.relation.schema == some "pg_temp" ||
      (t.persistence == Advanced.IntoPersistence.temporary && t.relation.schema.isNone)
    let temp := if alias && inventory.isSome && view.isNone then DestinationLookup.selectTemporary? source else view
    let st := temp.getD {}
    let ns := ViewDefinitionContract.namespaceFor inventory tables (← ViewContract.decodeCatalog source) st
    return (st,ns,← Advanced.decodeCollationEnvJson source, alias && inventory.isSome && temp.isNone)
  let .ok (st,ns,colls,unresolved) := input | return ← report level bad none (some ⟨"select_into.environment","Malformed SELECT INTO catalog"⟩) (profileName := name)
  if unresolved then
    return ← report level "unsupported" none
      (some ⟨"namespace_alias","Identify the current physical temporary namespace and its creation privilege"⟩)
      (profileName := name)
  match SelectIntoContract.check (SelectContract.Profile.basicV37.withCollations colls) tables ps ns st t q fuel with
  | .ok c =>
    let persistence := match c.result.persistence with | .permanent => "p" | .temporary => "t" | .unlogged => "u"
    return ← report level (if level == .declarative then "valid" else "checked") (some []) none false (some []) name
      ["The supplied namespace, physical relation and type inventories and effective CREATE privileges describe this session. Built-in types are available. The projection describes table creation and leaves row contents, default ACLs and concurrent DDL to execution."]
      (outputCatalog := some (ddlCatalogJson c.result.tables source))
      (extraFields := [("outputTableNamespace",toJson c.result.after),("relationPersistence",toJson persistence)])
  | .error (.invalid e) => return ← report level bad none (some e) (profileName := name)
  | .error (.unsupported e) => return ← report level "unsupported" none (some e) (profileName := name)
  | .error (.inconclusive e) => return ← report level "inconclusive" none (some e) (profileName := name)

private def reportView (level : Assurance.Level) (profile : SelectContract.Profile) (tables : Advanced.Catalog)
    (schemaSource : String) (cmd : Advanced.ViewStatement) (fuel : Nat) : IO AssuranceReply := do
  let name := some ViewContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  let views ← match ViewContract.decodeCatalog schemaSource with
    | .ok views => pure views
    | .error err => return ← report level bad none (some ⟨"environment.views", err⟩) (profileName := name)
  let namespaceState ← match DDLContract.SchemaCreate.decode schemaSource with
    | .ok x => pure x
    | .error err => return ← report level bad none (some ⟨"environment.tableNamespace",err⟩) (profileName := name)
  let details ← match ViewDefinitionContract.decode schemaSource with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"environment.viewDefinitions",e⟩) (profileName := name)
  if let some d := ViewDefinitionContract.definition? details cmd then
    let st := details.getD {}
    let ns := ViewDefinitionContract.namespaceFor namespaceState tables views st
    let full := some ViewDefinitionContract.profileName
    match ViewDefinitionContract.check profile tables ns st d fuel with
    | .ok c =>
      let descriptor := (ViewContract.viewColumns d.aliases c.output).map fun col => Lean.Json.mkObj [
        ("name",toJson col.name),("type",toJson (contractSqlTypeName col.type.base)),
        ("nullable",toJson col.type.nullable),("collation",toJson (col.collation.map CollationId.label))]
      return ← report level (if level == .declarative then "valid" else "checked") (some []) none false (some []) full
        ["The supplied namespace, view attributes, effective ownership and privileges describe this session. The default inventory uses public and the session's temporary namespace.",
         "The result describes the view target, column descriptor and stored options. Active users of the view, event triggers and concurrent changes are external."]
        (extraFields := [("viewSchema",toJson c.id.1),("viewName",toJson c.id.2),("viewReplaced",toJson c.replaced),
          ("viewTemporary",toJson (c.id.1 == st.temporarySchema)),("viewOptions",toJson c.options),("viewColumns",toJson descriptor)])
    | .error (.invalid e) => return ← report level bad none (some e) (profileName := full)
    | .error (.unsupported e) => return ← report level "unsupported" none (some e) (profileName := full)
    | .error (.inconclusive e) => return ← report level "inconclusive" none (some e) (profileName := full)
  match ViewContract.check profile tables views cmd fuel namespaceState with
  | .ok cert =>
    let columns := cert.columns.toList.map fun cols =>
      let descriptor := cols.map fun c => Lean.Json.mkObj [
        ("name", toJson c.name), ("type", toJson (contractSqlTypeName c.type.base)),
        ("nullable", toJson c.type.nullable), ("collation", toJson (c.collation.map CollationId.label))]
      ("viewColumns", toJson descriptor)
    report level (if level == .declarative then "valid" else "checked") (some []) none false (some []) name
      ["Existing ordinary schemas, public search path, complete isolated base-table/key-index and regular-view names.",
       "No other namespace collisions, temporary inputs, dependent objects on dropped views, or concurrent catalog changes. Privileges and execution are external."]
      (extraFields := ("outputViews", ViewContract.catalogJson cert.after) :: columns)
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if fuel == 1024 && profile.tableFunctions.isEmpty && profile.closedTableFunctions.isEmpty &&
        ["named_function_signature","function_signature"].contains d.code then
      if let .ok doc := Lean.Json.parse schemaSource then
        if let .ok data := doc.getObjVal? "tables" then
          if ordinaryTablesOnly (Lean.Json.mkObj [("tables",data)]).compress then
            if let some result := RoutineContract.PolymorphicViewCalls.direct? profile tables cmd doc then
              let c := result.check
              let conditions := RoutineContract.PolymorphicViewCalls.conditions
              let fields := [("polymorphicView",c.report)]
              if let some code := c.decision.issue then
                return ← report level bad none
                  (some ⟨"postgresql." ++ code,"CREATE VIEW over a SQL invocation failed static analysis"⟩)
                  (profileName := name) (externalConditions := conditions) (extraFields := fields)
              if let .created cols _ _ _ _ := c.decision then
                let descriptor := (ViewContract.viewColumns c.view.aliases cols).map fun col => Lean.Json.mkObj [
                  ("name",toJson col.name),("type",toJson (contractSqlTypeName col.type.base)),
                  ("nullable",toJson col.type.nullable),("collation",toJson (col.collation.map CollationId.label))]
                return ← report level (if level == .declarative then "valid" else "checked") (some []) none
                  false (some []) name conditions
                  (extraFields := [("outputViews",ViewContract.catalogJson [c.view.target]),
                    ("viewColumns",toJson descriptor)] ++ fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportPrepared (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
    (registry : Option String) (source : String) (command : Advanced.PreparedCommand) (parametersPresent : Bool)
    (fuel : Nat) : IO AssuranceReply := do
  let statementProfile := some PreparedContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  let good := if level == .declarative then "valid" else "checked"
  let snapshot ← match registry with
    | none => pure "{}"
    | some path => do
      try pure (← IO.FS.readFile path)
      catch e => return ← report level bad none (some ⟨"prepared_registry", e.toString⟩) (profileName := statementProfile)
  let analyzed : Except SelectContract.Failure (List SelectContract.OutputColumn × Lean.Json) := do
    if parametersPresent then throw (SelectContract.unsupported "prepared_parameters" "SQL PREPARE declares its own parameter types")
    let state ← if registry.isNone then pure (default : PreparedContract.Snapshot)
      else PreparedContract.decode profile catalog snapshot fuel contractColumnJson
    let session ← PreparedContract.checkSession profile catalog state.registry command registry.isSome fuel
    let cert := session.checked
    let sources := match command with
      | .prepare d => (d.name, source) :: state.sources
      | _ => state.sources
    return (cert.output, ← PreparedContract.encode cert.after sources contractColumnJson)
  match analyzed with
  | .ok (output, after) =>
    report level good (some (output.map contractColumnJson)) none true
      (some (output.map (fun c => c.collation.map CollationId.label))) statementProfile
      ["The supplied registry matches this session; catalog, search path and prepared result types are stable.",
       "Privileges, locks, parameter value conversion and query execution are external."]
      (extraFields := [("outputPreparedState", after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := statementProfile)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := statementProfile)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := statementProfile)

private def reportCompositeInsert (level : Assurance.Level) (schema : String)
    (catalog : Advanced.Catalog) (paramTypes : String) (statement : Advanced.Statement) (fuel : Nat) :
    IO AssuranceReply := do
  let name := some MergeFieldContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  let profile ← match SelectContract.decodeProfileJson schema with
    | .ok p => pure p
    | .error e => return ← report level bad none (some ⟨"environment.collations.decode",e⟩) (profileName := name)
  let params ← match Assurance.parseContractParameterTypes paramTypes with
    | .ok ps => pure ps
    | .error e => return ← report level bad none (some ⟨"environment.parameters",e⟩) (profileName := name)
  let rows ← match decodePLRowContext schema with
    | .ok (rows,_) => pure rows
    | .error e => return ← report level bad none (some ⟨"environment.composite_types",e⟩) (profileName := name)
  match MergeFieldContract.check profile catalog rows params statement fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none true (some []) name
      MergeFieldContract.conditions (extraFields := [("assignmentColumns",toJson (c.columns.map contractColumnJson))])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportBaseMutation (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
    (params : SelectContract.ParameterEnv) (statement : Advanced.Statement) (fuel : Nat) : IO AssuranceReply := do
  let statementProfile := some "sqlean-pg16-mutation-v0.1"
  match MutationContract.check profile catalog params statement fuel with
  | .ok certificate =>
    report level (if level == .declarative then "valid" else "checked") (some (certificate.output.map contractColumnJson)) none true
      (some (certificate.output.map (fun column => column.collation.map CollationId.label))) statementProfile
      ["Catalog mutations target writable base tables without rewrite rules, identity or generated columns. Declared unique keys used as arbiters denote valid immediate, unconditional unique indexes.",
       "Constraints on stored rows, privileges, triggers and execution are external."]
  | .error (.invalid d) => report level (if level == .declarative then "invalid" else "rejected") none (some d) (profileName := statementProfile)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := statementProfile)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := statementProfile)

private def reportMutationTargets (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
    (params : SelectContract.ParameterEnv) (tree : Advanced.MutationTree) (fuel : Nat) : IO AssuranceReply := do
  let name := some MutationTreeContract.profileName
  match MutationTreeContract.check profile catalog params tree fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some (c.output.map contractColumnJson)) none true
      (some (c.output.map (fun col => col.collation.map CollationId.label))) name
      ["The catalog contains all visible writable base tables. Inheritance expansion, cursor state, privileges, row constraints and execution are external."]
  | .error (.invalid d) => report level (if level == .declarative then "invalid" else "rejected") none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportWith (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
    (params : SelectContract.ParameterEnv) (source : String) (cmd : Advanced.WithStatement) (fuel : Nat) : IO AssuranceReply := do
  let name := some WithContract.profileName
  let registry ← match NominalContract.decode? source with
    | .ok r => pure r
    | .error e => return ← report level (if level == .declarative then "invalid" else "rejected") none (some ⟨"environment.type_catalog", e⟩) (profileName := name)
  match WithContract.checkRegistered profile catalog params registry cmd fuel with
  | .ok cert =>
    report level (if level == .declarative then "valid" else "checked") (some (cert.fields.map registeredFieldJson))
      none true (some (cert.fields.map (fun c => c.collation.map CollationId.label))) name
      (["All substatements share the supplied base-table catalog; mutation targets are writable base tables without rewrite rules, identity or generated columns.",
       "The descriptor does not predict row effects, execution order, interacting modifications, triggers or constraint satisfaction."] ++ if registry.isSome then NominalContract.reportConditions else [])
  | .error f =>
    if let some s := registry then
      if let .ok (some st) := IndexInferenceContract.decode source then
        if let .ok c := ScopedWithContract.check profile s catalog params st cmd fuel then
          return ← report level (if level == .declarative then "valid" else "checked") (some (c.output.map registeredFieldJson))
            none true (some (c.output.map (fun col => col.collation.map CollationId.label))) ScopedWithContract.profileName
            ["CTE and UPDATE inputs retain their lexical bindings. Row-number keys, enum branches, immutable functions, assignments and RETURNING fields use the supplied snapshot. Row populations, concurrency, triggers and privileges are external."]
      if let .unsupported d := f then
        if d.code == "column_type" then
          if let some result ← nominalFallback? level profile catalog params source s (.withStatement cmd) fuel name then
            return result
    match f with
    | .invalid d => report level (if level == .declarative then "invalid" else "rejected") none (some d) (profileName := name)
    | .unsupported d => report level "unsupported" none (some d) (profileName := name)
    | .inconclusive d => report level "inconclusive" none (some d) (profileName := name)

private def sessionGucResult (level : Assurance.Level) (s : SessionGucContract.State)
    (cmd : Advanced.GucCommand) (fuel : Nat) (site : SessionGucContract.Site := .supplied) : IO AssuranceReply := do
  let p := some SessionGucContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  match SessionGucContract.check s cmd fuel site with
  | .error (.invalid d) => report level bad none (some d) (profileName := p)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := p)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := p)
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some (c.descriptor.map contractColumnJson)) none true
      (some (c.descriptor.map (fun col => col.collation.map CollationId.label))) p
      ["The supplied session registry, effective role memberships, settings, reset values and outermost transaction images match this backend. Entries marked extension-string are user strings without check, assign or display hooks. The session runs outside security-definer, parallel and subtransaction contexts."]
      (extraFields := [("outputSessionSettings", toJson c.output.state), ("commandTag", toJson c.output.tag),
        ("resultRows", toJson c.output.rows), ("warnings", toJson c.output.warnings)])

private def reportSessionGuc (level : Assurance.Level) (s : SessionGucContract.State)
    (cmd : Advanced.GucCommand) (fuel : Nat) (site : SessionGucContract.Site := .supplied) : IO AssuranceReply := do
  let reply ← sessionGucResult level s cmd fuel site
  if (SessionGucContract.Stock.extract cmd).any (fun p => p.name.toLower == "client_encoding") &&
      reply.exitCode != 3 then return withAssumptions reply [ClientEncoding.condition]
  return reply

private def reportGuc (level : Assurance.Level) (cmd : Advanced.GucCommand) (path : Option String)
    (params : SelectContract.ParameterEnv) (fuel : Nat) : IO AssuranceReply := do
  let p := some GucContract.profileName
  unless params.isEmpty do
    return ← report level "unsupported" none (some ⟨"guc_parameters", "GUC commands have no parameters"⟩) (profileName := p)
  let state ← match path with
    | none => pure (default : GucContract.State)
    | some file => do
      let text ← try IO.FS.readFile file catch e =>
        return ← report level "invalid" none (some ⟨"guc_state", e.toString⟩) (profileName := p)
      match GucContract.decode text with
      | .ok s => pure s
      | .error e => return ← report level "invalid" none (some ⟨"guc_state", e⟩) (profileName := p)
  match GucContract.check state cmd fuel with
  | .error (.invalid d) => report level "invalid" none (some d) (profileName := p)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := p)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := p)
  | .ok c =>
    let localWarning := cmd matches .set .localScope _ _
    report level "valid" (some (c.output.map contractColumnJson)) none true
      (some (c.output.map (fun col => col.collation.map CollationId.label))) p
      ["Standalone autocommit on PostgreSQL 16 with stock Boolean user-settable options. Supplied current and reset values match this session; the default snapshot uses their factory ON settings."]
      (extraFields := [("outputGucState", GucContract.encode c.after), ("commandTag", toJson c.tag),
        ("resultRows", toJson (c.result.toList.map fun row => [row.2])),
        ("warnings", toJson (if localWarning then ["SET LOCAL can only be used in transaction blocks"] else []))])

private def reportAssertion (level : Assurance.Level) (a : Advanced.CreateAssertion) : IO AssuranceReply := do
  let result := AssertionContract.action a
  let message := match result with
    | .syntaxError => "Conflicting constraint properties"
    | .featureNotSupported => "PostgreSQL 16 does not implement CREATE ASSERTION"
  report level (if level == .declarative then "invalid" else "rejected") none
    (some ⟨"postgresql." ++ result.sqlstate, message⟩) (profileName := some AssertionContract.profileName)

private def reportIdentity? (level : Assurance.Level) (catalog : Advanced.Catalog)
    (st : DDLContract.TableStorage.State) (statement : Advanced.Statement)
    (source : String) : IO (Option AssuranceReply) := do
  let .ok raw := Lean.Json.parse source | return none
  let .ok fields := raw.getObj? | return none
  unless fields.toList.all (fun (name,_) =>
      ["tables","tableStorage","tableNamespace","collations"].contains name) do return none
  let .ok (some setup) := DDLContract.SchemaCreate.decode source | return none
  let .ok profile := SelectContract.decodeProfileJson source | return none
  let some proof := DDLContract.TableStorage.Identity.check profile catalog setup st statement | return none
  let name := some DDLContract.TableStorage.profileName
  let good := if level == .declarative then "valid" else "checked"
  let conditions := [
    "The catalog gives schema privileges, one ordinary permanent heap, its row and array types and all identity dependencies. The caller owns the table. No outside dependents, inheritance, rules, row security, triggers or concurrent changes intervene."]
  match proof.effect with
  | .reject reason =>
    let message := match reason with
      | .always => "An explicit assignment to a GENERATED ALWAYS identity is forbidden here"
      | .missingColumn => "Column does not exist"
      | .missingRelation => "Relation does not exist"
      | .sequence => "The target is an owned sequence"
      | .identityAttribute => "An identity column needs its NOT NULL flag and its own sequence default"
      | .notIdentity => "Column is not an identity column"
      | .duplicateColumn => "The new column name is already in use"
      | .systemColumn => "A system column cannot be dropped"
      | .identityPrerequisite => "ADD IDENTITY requires a NOT NULL column without an identity"
      | .sequenceType => "An identity sequence requires a smallint, integer or bigint column"
    some <$> report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql." ++ reason.code,message⟩) (profileName := name)
      (externalConditions := conditions) (extraFields := [("refutation",toJson "table-identity-derivation")])
  | .write defaults =>
    some <$> report level good (some []) none true (some []) name
      (conditions ++ ["The identity rewrite is static. Row constraints, privileges, current sequence values, exhaustion and execution effects are external."])
      (extraFields := [("identityDefaults",toJson defaults)])
  | .ddl out changed =>
    let result := ((ddlCatalogJson out.tables source).setObjVal! "tableNamespace" (toJson out.namespaceState)).setObjVal! "tableStorage" (toJson out.storage)
    some <$> report level good (some []) none (!changed) (some []) name
      (conditions ++ ["The successor projects live columns and sequence declarations. Physical attribute slots and sequence counters are external."])
      (some result)

private def reportRegisteredCreate (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
    (params : SelectContract.ParameterEnv) (setup : TableNamespace.State) (cmd : Advanced.CreateTable)
    (source : String) (fuel : Nat) (initial : Option DDLContract.TableStorage.State := none) :
    IO AssuranceReply := do
  let name := some DDLContract.SchemaCreate.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  let storage := if initial.isSome then .ok initial else DDLContract.TableStorage.decode source
  match storage with
  | .error msg => return ← report level bad none (some ⟨"environment.table_storage",msg⟩) (profileName := name)
  | .ok (some st) =>
    let prof := some DDLContract.TableStorage.profileName
    let keyConditions :=
      if st.defaultPartitionKeys.isSome && (cmd.options.origin matches .partition ..) then
        ["The partition tree records all direct leaves. tableStorage.defaultPartitionKeys gives the complete distinct int4 key projection, including NULL when present, of the ordinary default leaf at the bound check. No concurrent writes or trigger effects intervene."]
      else []
    match DDLContract.TableStorage.analyze profile catalog params setup st cmd initial.isNone with
    | .ok (.definition cert) =>
      return ← report level bad none (some ⟨"postgresql." ++ cert.error.code,cert.error.detail⟩)
        (profileName := prof)
        (externalConditions := ["The supplied relation, type and schema inventories and privileges are complete. Stock PostgreSQL 16 builtins are unshadowed. Supplied routine, operator class and collation inventories cover all additional visible names. Event triggers and concurrent changes are external."] ++
          if st.builtinCasts == some true then ["The input pg_cast inventory is the stock PostgreSQL 16.15 catalog."] else [])
        (extraFields := [("refutation",toJson "table-storage-derivation"),("declarationFailure",toJson true)])
    | .ok (.refuted code _) =>
      return ← report level bad none (some ⟨"postgresql." ++ code,"CREATE TABLE fails a registered PostgreSQL catalog or definition rule"⟩) (profileName := prof)
        (externalConditions := if code == "23514" then keyConditions else [])
        (extraFields := [("refutation",toJson "table-storage-derivation")])
    | .ok (.certified c) =>
      let out := ((ddlCatalogJson c.result.tables source).setObjVal! "tableNamespace" (toJson c.result.namespaceState)).setObjVal! "tableStorage" (toJson c.result.storage)
      return ← report level (if level == .declarative then "valid" else "checked") (some []) none (setup == c.result.namespaceState) (some []) prof
        (["The snapshot describes the active session, TEMP and schema privileges, source table ownership, usable types, and unshadowed executable stock types, operators, functions and collations. Default heap storage, default tablespace and stock operator classes are assumed. The successor describes the statement before transaction-end actions. Physical allocation, event triggers and concurrent changes are external."] ++
          (if st.copySources.isSome then
            ["Every copySources entry has plain readable columns with no additional constraints, defaults, generation, identity, nondefault storage, compression, comments, statistics or indexes to copy."] else []) ++
          (if st.placement.isSome then
            ["Explicit placement uses the registered writable tablespaces and table methods backed by the stock heap handler."] else []) ++
          keyConditions ++
          if st.indexOidOrder.isSome && c.result.storage.indexOidOrder.isNone then
            ["If a self-reference has multiple eligible immediate indexes, their ascending pg_index.indexrelid order must agree with tableStorage.indexOidOrder for this creation. PostgreSQL allocates the actual OIDs."]
          else []) (some out)
    | .error (.invalid d) => return ← report level bad none (some d) (profileName := prof)
    | .error (.unsupported d) => return ← report level "unsupported" none (some d) (profileName := prof)
    | .error (.inconclusive d) => return ← report level "inconclusive" none (some d) (profileName := prof)
  | .ok none => pure ()
  match DDLContract.SchemaCreate.check profile catalog params setup cmd fuel with
  | .ok c =>
    if cmd.ifNotExists && setup == c.after && ((DDLContract.TableSources.decode? source).isSome ||
        (DDLContract.TableCopyEffects.decode? source).isSome) then
      if let .ok before := Lean.Json.parse source then
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none true
          (some []) name DDLContract.CreationLookup.conditions (some before) [("skipped",toJson true)]
    let output := (ddlCatalogJson c.outputTables source).setObjVal! "tableNamespace" (toJson c.after)
    report level (if level == .declarative then "valid" else "checked") (some []) none (setup == c.after) (some []) name
      ["Complete relation and type names in the registered namespaces, effective creation privilege, ordinary permanent tables and default B-tree operator classes.",
       "Storage, tablespace defaults, event triggers, extensions and concurrent DDL are external."] (some output)
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) =>
    if params.isEmpty && fuel > 0 && ["ddl.column_definition","ddl.namespace"].contains d.code then
      if let some cert := DDLContract.CreationLookup.inspect? profile catalog setup cmd source then
        let good := if level == .declarative then "valid" else "checked"
        let conditions := DDLContract.CreationLookup.conditions ++
          (if cert.views.isSome then DDLContract.CreationLookup.placementConditions else [])
        let output := fun (ts : Advanced.Catalog) (ns : TableNamespace.State) =>
          let doc := (ddlCatalogJson ts source).setObjVal! "tableNamespace" (toJson ns)
          match Lean.Json.parse source >>= (·.getObjVal? "viewDefinitions") with
          | .ok views => doc.setObjVal! "viewDefinitions" views
          | .error _ => doc
        match cert.result with
        | .denied _ code .. =>
          return ← report level bad none (some ⟨"postgresql." ++ code,"The CREATE TABLE destination or type lookup failed"⟩)
            (profileName := name) (externalConditions := conditions)
            (extraFields := [("refutation",toJson "table-creation-lookup")])
        | .skipped .. =>
          return ← report level good (some []) none true (some []) name conditions (some (output catalog setup))
            [("skipped",toJson true)]
        | .blocked _ issue .. =>
          let reason := match issue with
            | .occupied => "The destination relation name is occupied."
            | .declaration defect => defect.message
            | .permanentCommit => "ON COMMIT requires a temporary table."
            | .repeatedColumn => "Expanding LIKE repeats a column name."
          return ← report level bad none (some ⟨DDLContract.CreationLookup.obstacleCode issue,
            reason ++ " An earlier error may determine the SQLSTATE."⟩)
            (profileName := name) (externalConditions := conditions)
            (extraFields := [("refutation",toJson "table-registration")])
        | .duplicate .. =>
          return ← report level bad none (some ⟨"postgresql.42P07","The table name is already occupied"⟩)
            (profileName := name) (externalConditions := conditions)
            (extraFields := [("refutation",toJson "table-creation-lookup")])
        | .created target _ ts ns .. =>
          let persistence := if cert.x.temp then "t" else if cmd.options.persistence == .unlogged then "u" else "p"
          return ← report level good (some []) none false (some []) name conditions (some (output ts ns))
            [("createdSchema",toJson target),("createdPersistence",toJson persistence)]
      if let some cert := DDLContract.TableSources.inspect? profile catalog setup cmd source then
        let conditions := DDLContract.CreationLookup.conditions ++ DDLContract.TableSources.conditions ++
          (if cert.views.isSome then DDLContract.CreationLookup.placementConditions else [])
        let good := if level == .declarative then "valid" else "checked"
        let output := fun (ts : Advanced.Catalog) (ns : TableNamespace.State) =>
          let doc := ((ddlCatalogJson ts source).setObjVal! "tableNamespace" (toJson ns)).setObjVal!
            "tableSources" (toJson cert.r)
          match Lean.Json.parse source with
          | .ok before =>
            ["viewDefinitions","rawModeVariables"].foldl (fun out k =>
              match before.getObjVal? k with
              | .ok value => out.setObjVal! k value
              | .error _ => out) doc
          | .error _ => doc
        match cert.result with
        | .early _ code .. | .fresh _ _ _ _ (.refused _ code ..) =>
          return ← report level bad none
            (some ⟨"postgresql." ++ code,"CREATE TABLE placement, source access or column expansion failed"⟩)
            (profileName := name) (externalConditions := conditions)
            (extraFields := [("refutation",toJson "table-sources")])
        | .skipped .. =>
          let original := (Lean.Json.parse source).toOption.getD (output catalog setup)
          return ← report level good (some []) none true (some []) name conditions (some original)
            [("skipped",toJson true)]
        | .fresh target _ _ _ (.created f ts ns ..) =>
          let persistence := if cert.x.temp then "t" else if cmd.options.persistence == .unlogged then "u" else "p"
          return ← report level good (some []) none false (some []) name conditions (some (output ts ns))
            [("createdSchema",toJson target),("createdPersistence",toJson persistence),
             ("createdOfType",toJson f.ofType)]
      if let some cert := DDLContract.TableCopyEffects.inspect? profile catalog setup cmd source then
        let conditions := DDLContract.CreationLookup.conditions ++ DDLContract.TableCopyEffects.conditions ++
          (if cert.views.isSome then DDLContract.CreationLookup.placementConditions else [])
        let good := if level == .declarative then "valid" else "checked"
        let reject := fun code => report level bad none
          (some ⟨"postgresql." ++ code,"CREATE TABLE LIKE source access or column expansion failed"⟩)
          (profileName := name) (externalConditions := conditions)
          (extraFields := [("refutation",toJson "table-copy-effects")])
        let before := (Lean.Json.parse source).toOption.getD .null
        match cert.result with
        | .fresh _ _ _ _ (.denied ..) => return ← reject "42501"
        | .fresh _ _ _ _ (.conflict code ..) => return ← reject code
        | .skipped .. =>
          return ← report level good (some []) none true (some []) name conditions (some before)
            [("skipped",toJson true)]
        | .fresh target _ _ _ (.created f _ e _ _ _ ts ns ..) =>
          let tables := ts.map (DDLContract.TableCopyEffects.restore e.id f)
          let sources := DDLContract.TableCopyEffects.register cert.r e
          let output := before.setObjVal! "tables" (toJson (tables.map ddlTableJson))
            |>.setObjVal! "tableNamespace" (toJson ns)
            |>.setObjVal! "tableSources" (toJson sources)
            |>.setObjVal! "tableCopyEffects" (toJson (cert.es ++ [e]))
          let persistence := if cert.x.temp then "t" else if cmd.options.persistence == .unlogged then "u" else "p"
          return ← report level good (some []) none false (some []) name conditions (some output)
            [("createdSchema",toJson target),("createdPersistence",toJson persistence),
             ("createdOfType",.null)]
      if let some missing := DDLContract.CopyRequirement.check? profile catalog setup cmd source then
        return ← report level bad none (some ⟨"ddl.copy_source","A required LIKE source is absent from the registered relation namespace."⟩)
          (profileName := name) (externalConditions := DDLContract.CopyRequirement.conditions)
          (extraFields := [("refutation",toJson "table-copy-source"),("missingCopySource",toJson missing.path)])
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportQueryInto (level : Assurance.Level) (source : String) (params : Bool)
    (c : Advanced.QueryInto) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let name := some QueryMaterialization.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"query_materialization.parameters","Outer parameters require a call-site binding"⟩) (profileName := name)
  let result : Except SelectContract.Failure (Bool × List (String × Lean.Json)) := do
    let s ← (MaterializationContract.decode source).mapError (SelectContract.invalid "materialization.catalog")
    let x ← (PreparedMaterialization.decode source).mapError (SelectContract.invalid "query_materialization.catalog")
    let profile ← (SelectContract.decodeProfileJson source).mapError (SelectContract.invalid "environment.collations.decode")
    let cert ← QueryMaterialization.check profile s x c .create fuel supplied
    let extra := cert.after.toList.map (fun a => ("outputMaterializationState",MaterializationContract.encode a)) ++
      cert.physical.toList.map (fun p => ("outputTablePlacement",toJson p))
    return (cert.after == s,extra)
  match result with
  | .ok (same,fields) =>
    report level (if level == .declarative then "valid" else "checked") (some []) none same (some []) name
      (["The supplied catalog, source rows, privileges, physical defaults and session temporary schema describe this session. The successor precedes transaction-end ON COMMIT actions."] ++ DestinationPrerequisites.handlerConditions source) (extraFields := fields)
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportExecuteInto (level : Assurance.Level) (source : String) (params : Bool) (saved : Option String)
    (c : Advanced.ExecuteInto) (fuel : Nat) : IO AssuranceReply := do
  let name := some PreparedMaterialization.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"execute_into.parameters","Outer parameters require a call-site binding"⟩) (profileName := name)
  let registryText ← try saved.mapM IO.FS.readFile catch e =>
    return ← report level bad none (some ⟨"prepared_registry",e.toString⟩) (profileName := name)
  let result : Except SelectContract.Failure (Bool × List (String × Lean.Json)) := do
    let s ← (MaterializationContract.decode source).mapError (SelectContract.invalid "materialization.catalog")
    let x ← (PreparedMaterialization.decode source).mapError (SelectContract.invalid "execute_into.catalog")
    let profile ← (SelectContract.decodeProfileJson source).mapError (SelectContract.invalid "environment.collations.decode")
    let catalog := s.map MaterializationContract.catalog |>.getD []
    let registryText ← DestinationPrerequisites.registryText source registryText
    let reg ← match registryText with
      | some text => PreparedContract.Snapshot.registry <$> PreparedContract.decode profile catalog text fuel contractColumnJson
      | none => pure []
    let cert ← PreparedMaterialization.check profile s x reg c true fuel
    let extra := cert.after.toList.map (fun a => ("outputMaterializationState",MaterializationContract.encode a)) ++
      cert.physical.toList.map (fun p => ("outputTablePlacement",toJson p))
    return (cert.after == s,extra)
  match result with
  | .ok (same,fields) =>
    report level (if level == .declarative then "valid" else "checked") (some []) none same (some []) name
      (["The prepared registry, source rows, privileges, current temporary namespace and effective physical defaults describe this session. The successor is observed before transaction-end ON COMMIT actions."] ++ DestinationPrerequisites.handlerConditions source) (extraFields := fields)
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportExplainedQuery (level : Assurance.Level) (output : List ExplainContract.PlanColumn)
    (conditions : List String := []) :
    IO AssuranceReply := do
  let columns := output.map fun col =>
    Lean.Json.mkObj [("name", toJson col.name), ("type", toJson col.type.name), ("nullable", toJson col.nullable)]
  report level (if level == .declarative then "valid" else "checked") (some columns) none true
    (some (output.map (fun col => col.type.collation.map CollationId.label))) (some ExplainContract.profileName)
    (conditions ++ ["Plans depend on the server, statistics and settings. ANALYZE executes the child query. Privileges, locks, expression effects and runtime errors are external."])

private def reportExplainedCommand (level : Assurance.Level) (catalog : Advanced.Catalog)
    (source paramTypes : String) (preparedFile : Option String) (opts : List Advanced.ExplainOption)
    (child : Advanced.ExplainChild) (fuel : Nat) : IO AssuranceReply := do
  let name := some ExplainContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  let saved ← match preparedFile with
    | some path => do
      try pure (some (← IO.FS.readFile path))
      catch e => return ← report level bad none (some ⟨"prepared_registry",e.toString⟩) (profileName := name)
    | none => pure none
  let checked : Except SelectContract.Failure
      (List Lean.Json × List (Option String) × Bool × List (String × Lean.Json)) := do
    let profile ← (SelectContract.decodeProfileJson source).mapError (SelectContract.invalid "environment.collations.decode")
    let params ← (Assurance.parseContractParameterTypes paramTypes).mapError (SelectContract.invalid "environment.parameters")
    let mat ← if (child matches .materialization (.create ..) | .executeInto _ | .queryInto _ | .selectInto ..) then
      (MaterializationContract.decode source).mapError (SelectContract.invalid "materialization.catalog")
      else pure none
    let site ← if (child matches .executeInto _ | .queryInto _ | .selectInto ..) then
      (PreparedMaterialization.decode source).mapError (SelectContract.invalid "execute_into.catalog")
      else pure none
    let registryCatalog := if (child matches .executeInto _) then mat.map MaterializationContract.catalog |>.getD [] else catalog
    let saved ← if child matches .executeInto _ then DestinationPrerequisites.registryText source saved
      else pure saved
    let reg ← match saved with
      | some text => PreparedContract.Snapshot.registry <$> PreparedContract.decode profile registryCatalog text fuel contractColumnJson
      | none => pure []
    let cert ← ExplainContract.checkCommand ⟨profile,catalog,params,reg,mat,site⟩ opts child fuel
    let cols := cert.output.map fun (col : ExplainContract.PlanColumn) => Lean.Json.mkObj
      [("name",toJson col.name),("type",toJson col.type.name),("nullable",toJson col.nullable)]
    let extra := cert.after.toList.map (fun state => ("outputMaterializationState",MaterializationContract.encode state)) ++
      cert.placement?.toList.map (fun p => ("outputTablePlacement",toJson p))
    let unchanged := cert.after.isNone || cert.after == mat
    let extra := if unchanged then extra else ("catalogUnchanged", toJson false) :: extra
    return (cols, cert.output.map (fun c => c.type.collation.map CollationId.label), unchanged, extra)
  match checked with
  | .ok (cols,colls,unchanged,extra) =>
    report level (if level == .declarative then "valid" else "checked") (some cols) none unchanged (some colls) name
      (["The planning environment and supplied catalogs describe this session. ANALYZE can execute the child and change table rows. The materialization successor describes a covered table or materialized view created by that execution."] ++ DestinationPrerequisites.handlerConditions source)
      (extraFields := extra)
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportSessionBody (level : Assurance.Level)
    {r : Advanced.Routine} {site : SessionGucContract.Site} {s : SessionGucContract.State}
    (cert : RoutineContract.SessionExecution.Certificate r site s)
    (extra : List String := []) : IO AssuranceReply := do
  let assumptions := extra ++ RoutineContract.SessionExecution.conditions
  let profile := some RoutineContract.profileName
  match cert.trace.result with
  | .error d =>
    report level (if level == .declarative then "invalid" else "rejected") none (some d)
      (profileName := profile) (externalConditions := assumptions) (extraFields := cert.fields)
  | .ok _ =>
    report level (if level == .declarative then "valid" else "checked") (some []) none false
      (some []) profile assumptions (extraFields := cert.fields)

private def reportBuiltinRoutine (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
    (schemaSource : String) (transactionPath : Option String) (parametersPresent : Bool)
    (sourceDefinition : Advanced.Routine) (fuel : Nat)
    (registered : Option LanguageRoutineContract.State := none)
    (activeSettings : Option LanguageRoutineContract.State := none) : IO AssuranceReply := do
  let statementProfile := some RoutineContract.profileName
  let good := if level == .declarative then "valid" else "checked"
  let bad := if level == .declarative then "invalid" else "rejected"
  if !parametersPresent && transactionPath.isNone && catalog.isEmpty && registered.isNone &&
      profile == .basicV37 && fuel == 1024 then
    if let some certificate := InitialCatalog.ExtensionSQL.bind? sourceDefinition schemaSource then
      return ← report level good (some []) none false (some []) statementProfile
        ["SQL body typing only. The supplied signatures are visible and unambiguous under the stock PostgreSQL 16.15 search path. All other operators, casts and types are stock. Creation, library loading and execution require separate evidence."]
        (extraFields := certificate.report)
  let definition ← match RoutineContract.resolveSignature catalog sourceDefinition with
    | .ok r => pure r
    | .error e => match RoutineContract.signatureFailure e with
      | .invalid d => return ← report level bad none (some d) (profileName := statementProfile)
      | .unsupported d => return ← report level "unsupported" none (some d) (profileName := statementProfile)
      | .inconclusive d => return ← report level "inconclusive" none (some d) (profileName := statementProfile)
  let caller ← plCaller schemaSource transactionPath
  let instance? := caller.toOption >>= fun ctx =>
    (RoutineContract.invocationRoutine definition ctx.routineInvocationTypes (RoutineContract.arrayPolymorphic definition) ctx.enumInvocation).toOption
  let columns? := instance? >>= fun r =>
    caller.toOption >>= fun ctx => RoutineContract.resultColumnsAt? catalog ctx r
  let outputFields : List (String × Lean.Json) := match columns? with
    | some (first :: rest) => [("routineOutputColumns", toJson ((first :: rest).map contractColumnJson))]
    | _ => []
  let behavior := if definition.properties.isEmpty then none else (RoutineContract.functionBehavior definition).toOption
  let outputFields := outputFields ++ (behavior.toList.flatMap fun b =>
    [("functionVolatility", toJson b.volatility.keyword), ("strictOnNullInput", toJson b.strict)])
  let extraProperties := definition.properties.any fun
    | .security _ | .parallelSafety _ | .cost _ | .rows _ | .leakproof _ => true | _ => false
  let outputFields := outputFields ++ (if extraProperties then behavior.toList.flatMap fun b =>
    [("securityDefiner",toJson b.securityDefiner),("parallelSafety",toJson b.parallelSafety),
     ("plannerCost",.num ⟨b.cost,b.costScale⟩),("plannerRows",.num ⟨b.rows,b.rowsScale⟩)] else [])
  let outputFields := outputFields ++ (if definition.defaults.isEmpty then [] else
    [("defaultArgumentPositions", toJson (definition.defaults.map fun (i,_) => i+1))])
  let outputFields := outputFields ++ (match RoutineContract.variadicElement definition with
    | .ok (some element) => [("variadicElementType", toJson (contractSqlTypeName element))]
    | _ => [])
  let rowConditions : List String := match definition.result with
    | .scalar ⟨.named schema "record",[]⟩ | .setOf ⟨.named schema "record",[]⟩ =>
      if (RoutineContract.outputArgs definition).isEmpty && (schema.isNone || schema == some "pg_catalog") then
        if RoutineContract.anonymousSqlRecord definition then
          ["Anonymous SQL record results use the supplied descriptor. Each projected column needs an assignment cast. Invocation can still fail on values or type modifiers."]
        else ["A caller-supplied descriptor for anonymous record output must match the returned column types and modifiers."]
      else []
    | _ => []
  if parametersPresent then
    return ← report level "unsupported" none
      (some ⟨"routine_parameter_environment", "Routine arguments are declared by the routine signature"⟩)
      (profileName := statementProfile)
  let .ok site := RoutineContract.decodeTriggerSite schemaSource
    | return ← report level bad none (some ⟨"environment.triggerInvocation", "Expected trigger invocation metadata"⟩) (profileName := statementProfile)
  let checkedSite : Except SelectContract.Failure (List (String × Lean.Json)) := do
    let ctx ← caller
    if let some firing := site then
      let certificate ← RoutineContract.checkTrigger profile catalog definition firing fuel ctx
      return PLpgSQL.TriggerSite.projectedFields certificate
    return []
  let checkSite := checkedSite.map (fun _ => ())
  let outputFields := outputFields ++ (if site.isSome then [("triggerInvocationChecked",toJson true)] else []) ++
    checkedSite.toOption.getD []
  let rowConditions := rowConditions ++ (if (match definition.body with
      | .quotedCommands cmds => RoutineContract.tablePlan cmds
      | _ => false) then [
    "The catalog is the complete public namespace of independent ordinary tables at entry. DDL privileges, absence of other name conflicts and dependencies, and a stable starting catalog for a single invocation are assumed. Queries bind before table changes."] else [])
  let rowConditions := rowConditions ++ (if RoutineContract.hasPolySignature definition then [
    "Polymorphic body validity is specific to this invocation. The caller supplies the actual input OIDs for the selected declaration and the built-in pg_catalog type identities."] else [])
  let rowConditions := rowConditions ++ (if behavior.any (·.leakproof) then [
    "LEAKPROOF requires a superuser at creation. The declared property is an external assertion."] else [])
  let rowConditions := rowConditions ++ (if behavior.isSome then [
    "Volatility is the declaration supplied by the author. Nonvolatile execution uses PostgreSQL's read-only snapshot and SQL-command rules. Actual argument nullness determines whether a STRICT function runs, returns NULL or produces an empty set."] else [])
  let rowConditions := rowConditions ++ (if site.isSome then [
    "The trigger fires on the supplied ordinary relation with the specified event, timing, level and transition relations. Trigger registration, row values and firing outcomes are external."] else [])
  match CallContract.decodeCreation schemaSource with
  | .error msg => return ← report level bad none (some ⟨"environment.routineCreation", msg⟩) (profileName := statementProfile)
  | .ok (some creation) =>
    let checked : Except SelectContract.Failure (Lean.Json × Bool) := do
      let state ← (CallContract.decodeState schemaSource).mapError (fun (e : CallContract.DecodeError) => match e with
        | .metadata msg => SelectContract.invalid "environment.routineRegistry" msg
        | .unsupported msg => SelectContract.unsupported "routine_registry" msg)
      let some (reg,sources) := state | throw (SelectContract.unsupported "routine_registry" "Supply the complete routine registry")
      checkSite
      let cert ← CallContract.checkInstall profile catalog creation reg definition fuel (← caller).atomic
      return (CallContract.registryJson cert.after reg sources, cert.previous.isSome)
    match checked with
    | .ok (after,replaced) =>
      return ← report level good (some []) none false (some []) statementProfile
        (["The registry includes every ordinary routine in the creation namespace. Effective namespace and replacement privileges, language availability, dependencies and concurrent catalog stability are supplied conditions."] ++ rowConditions)
        (extraFields := [("outputRoutineRegistry",after), ("routineReplaced",toJson replaced)] ++ outputFields)
    | .error (.invalid d) => return ← report level bad none (some d) (profileName := statementProfile)
    | .error (.unsupported d) => return ← report level "unsupported" none (some d) (profileName := statementProfile)
    | .error (.inconclusive d) => return ← report level "inconclusive" none (some d) (profileName := statementProfile)
  | .ok none => pure ()
  let body : Except SelectContract.Failure Unit := do
    let ctx ← caller
    if site.isSome then checkSite else (RoutineContract.check profile catalog definition fuel ctx).map (fun _ => ())
  if caller.isOk && !parametersPresent && transactionPath.isNone && registered.isNone &&
      profile == .basicV37 && fuel == 1024 && sourceDefinition == definition then
    if let some firing := site then
      if let .ok doc := Lean.Json.parse schemaSource then
        if let some decision := PLpgSQL.TriggerPrograms.check? definition catalog firing doc body then
          let .checked outcome := decision
            | return ← report level "unsupported" none
                (some ⟨"plpgsql_trigger_observation","The supplied binding or firing observations are incomplete"⟩)
                (profileName := statementProfile)
          let fields := [(outcome.field,outcome.report)] ++ outputFields
          if let some issue := outcome.issue then
            return ← report level bad none (some issue) (profileName := statementProfile)
              (externalConditions := outcome.conditions) (extraFields := fields)
          return ← report level good (some []) none false (some []) statementProfile outcome.conditions
            (extraFields := fields)
    else if let .ok doc := Lean.Json.parse schemaSource then
      if let some a := PLpgSQL.TriggerAnchor.check? definition catalog doc then
        let fields := [("compileBinding",a.report)]
        if let some issue := a.result.issue then
          return ← report level bad none (some issue) (profileName := statementProfile)
            (externalConditions := PLpgSQL.TriggerAnchor.conditions) (extraFields := fields)
        if let .error (.unsupported d) := body then
          return ← report level "unsupported" none (some d) (profileName := statementProfile)
            (externalConditions := PLpgSQL.TriggerAnchor.conditions) (extraFields := fields)
  -- An actual firing is opt-in. A descriptor checks the whole body,
  -- whereas the firing follows only reached commands on these images.
  let deferredPlan := match body with
    | .error (.invalid d) => d.code == "relation_binding"
    | .error (.inconclusive _) => false
    | _ => true
  if deferredPlan && caller.isOk && !parametersPresent && transactionPath.isNone && registered.isNone &&
      profile == .basicV37 && fuel == 1024 && sourceDefinition == definition then
    if let some firing := site then
      if let .ok doc := Lean.Json.parse schemaSource then
        if let .error (.unsupported diagnostic) := body then
          if diagnostic.code == "function_signature" && (doc.getObjVal? "plpgsqlRoutineAbsence").isOk then
            if let some w := PLpgSQL.CalleeSites.trigger? definition then
              if let some proof := PLpgSQL.CalleeSites.fire? w catalog firing doc then
                return ← report level bad none (some (PLpgSQL.CalleeSites.issue w.callee))
                  (profileName := statementProfile) (externalConditions := PLpgSQL.CalleeSites.triggerConditions)
                  (extraFields := [("triggerCallee",proof.report)] ++ outputFields)
          if diagnostic.code == "plpgsql_dynamic_sql" then
            if (doc.getObjVal? "triggerPartition").isOk then
              if let some program := PLpgSQL.PartitionBlock.certify definition then
                let some proof := PLpgSQL.PartitionBlock.check? program catalog firing doc
                  | return ← report level "unsupported" none
                      (some ⟨"plpgsql_partition_block","The statement trigger, parent or namespace does not establish this firing"⟩)
                      (profileName := statementProfile)
                return ← report level bad none (some proof.issue) (profileName := statementProfile)
                  (externalConditions := PLpgSQL.PartitionBlock.conditions)
                  (extraFields := [("partitionBlock",proof.report)] ++ outputFields)
            if let some program := PLpgSQL.TransitionPlan.certify definition then
              if let some proof := PLpgSQL.TransitionPlan.check? program catalog firing doc then
                let fields := [("transitionPlan",proof.report)] ++ outputFields
                let conditions := PLpgSQL.TransitionPlan.conditions
                if let some issue := proof.issue then
                  return ← report level bad none (some issue) (profileName := statementProfile)
                    (externalConditions := conditions) (extraFields := fields)
                return ← report level good (some []) none false (some []) statementProfile conditions
                  (extraFields := fields)
              if ["triggerDepth","triggerBinding","triggerTransition"].all (fun k => (doc.getObjVal? k).isOk) then
                return ← report level "unsupported" none
                  (some ⟨"plpgsql_transition_plan","The binding, relation names or plan observations do not establish this firing"⟩)
                  (profileName := statementProfile)
        if ["triggerDepth","triggerBinding","triggerTruncate"].all (fun k => (doc.getObjVal? k).isOk) then
          if let .error (.unsupported diagnostic) := body then
            if diagnostic.code == "plpgsql_dynamic_sql" then
              if let some program := PLpgSQL.TruncateLog.certify definition then
                let some proof := PLpgSQL.TruncateLog.instantiate? program catalog firing doc
                  | return ← report level "unsupported" none
                      (some ⟨"plpgsql_truncate_log","The supplied statement firing or audit inventory is incomplete"⟩)
                      (profileName := statementProfile)
                let fields := [("truncateLog",proof.report)] ++ outputFields
                let conditions := PLpgSQL.TruncateLog.conditions
                if proof.result.isNone then
                  return ← report level bad none (some ⟨"postgresql.42P01","The audit relation is absent"⟩)
                    (profileName := statementProfile) (externalConditions := conditions) (extraFields := fields)
                return ← report level good (some []) none false (some []) statementProfile conditions
                  (extraFields := fields)
        if ["triggerDepth","triggerBinding","triggerImages"].all (fun k => (doc.getObjVal? k).isOk) then
          if let some program := PLpgSQL.TriggerTransfer.certify definition then
            let some proof := PLpgSQL.TriggerTransfer.instantiate? program catalog firing doc
              | return ← report level "unsupported" none
                  (some ⟨"plpgsql_trigger_transfer","The supplied binding, images or reached commands do not establish this firing"⟩)
                  (profileName := statementProfile)
            let (status,reason) := match body with
              | .ok _ => ("valid",none)
              | .error (.invalid d) => ("invalid",some d.code)
              | .error (.unsupported d) => ("unsupported",some d.code)
              | .error (.inconclusive d) => ("inconclusive",some d.code)
            let fields := [("triggerTransfer",proof.report status reason)] ++ outputFields
            let conditions := PLpgSQL.TriggerTransfer.conditions
            if let some issue := proof.issue then
              return ← report level bad none (some issue) (profileName := statementProfile)
                (externalConditions := conditions) (extraFields := fields)
            return ← report level good (some []) none false (some []) statementProfile conditions
              (extraFields := fields)
  if let .error (.invalid prior) := body then
    if prior.code == "relation_binding" && caller.isOk && !parametersPresent &&
        transactionPath.isNone && registered.isNone && profile == .basicV37 &&
        fuel == 1024 && sourceDefinition == definition then
      if let some firing := site then
        if let .ok doc := Lean.Json.parse schemaSource then
          if (doc.getObjVal? "triggerImages").isOk then
            let some proof := PLpgSQL.TriggerBranch.check? catalog definition firing doc
              | return ← report level "unsupported" none
                  (some ⟨"plpgsql_trigger_images","The supplied firing does not determine the first reached command"⟩)
                  (profileName := statementProfile)
            let fields := [("controlStage",toJson "trigger-firing"), ("controlRule",toJson "trigger-images"),
              ("triggerOid",toJson proof.binding.triggerOid),
              ("wholeBodyDiagnostic",Lean.Json.mkObj [("code",toJson prior.code),("message",toJson prior.message)])] ++ outputFields
            let conditions := ["The installed trigger fires on the declared ordinary table with these exact OLD and NEW values. The attributes are ordinary, live and writable, with stock operators and deterministic text equality.",
              "Every absent target is missing from all visible schemas, including any temporary namespace. No prior plan, hooks or concurrent changes intervene. This result covers only the supplied firing."]
            match proof.result with
            | .failed target =>
              return ← report level bad none (some ⟨"postgresql.42P01",s!"The reached mutation target {target} is absent"⟩)
                (profileName := statementProfile) (externalConditions := conditions)
                (extraFields := [("ifCondition",toJson true),("missingTarget",toJson target)] ++ fields)
            | .returned image condition =>
              return ← report level good (some []) none false (some []) statementProfile conditions
                (extraFields := [("ifCondition",toJson condition),("returnedImage",toJson image)] ++ fields)
  -- Only refine an existing success or a deferred property. An explicit
  -- language catalog is consulted after a successful registration.
  if let .error (.unsupported issue) := body then
    if issue.code == "routine_property" && site.isNone && profile == .basicV37 &&
        transactionPath.isNone && fuel == 1024 && sourceDefinition == definition then
      if let some state := activeSettings then
        if let .ok ctx := caller then
          if let some denied := RoutineContract.LocalSettings.denied? definition catalog ctx state then
            return ← report level bad none (some denied.issue) (profileName := statementProfile)
              (externalConditions := RoutineContract.LocalSettings.conditions)
              (extraFields := denied.fields)
  let settingFields : Option (List (String × Lean.Json)) := do
    guard (site.isNone && profile == .basicV37 && transactionPath.isNone && fuel == 1024 &&
      sourceDefinition == definition && definition.properties.any (fun p => p matches .config _))
    match body with
    | .ok _ => pure ()
    | .error (.unsupported d) => guard (d.code == "routine_property")
    | _ => none
    let supplied ← (LanguageRoutineContract.decode schemaSource).toOption
    guard (supplied == activeSettings)
    let cert ← RoutineContract.LocalSettings.check? definition catalog (← caller.toOption) activeSettings
    let stage := if definition.body matches .plpgsql _ then "plpgsql-body" else "sql-body"
    return ("stage",toJson stage) :: cert.fields
  let outputFields := outputFields ++ settingFields.getD []
  let rowConditions := rowConditions ++ (if settingFields.isSome then RoutineContract.LocalSettings.conditions else [])
  let body := if settingFields.isSome then (.ok () : Except SelectContract.Failure Unit) else body
  if let .error (.unsupported d) := body then
    if d.code == "routine_property" && site.isNone && !parametersPresent &&
        profile == .basicV37 && transactionPath.isNone && fuel == 1024 &&
        registered.isNone && activeSettings.isNone && sourceDefinition == definition then
      if let .ok ctx := caller then
        if let some argument := RoutineContract.SettingStack.argument? definition schemaSource then
          if let some cert := RoutineContract.SettingStack.check? definition catalog ctx then
            let facts := rowConditions ++ RoutineContract.SettingStack.conditions
            let details := cert.fields argument ++ outputFields
            if RoutineContract.SettingStack.zero cert.plan.divide argument then
              return ← report level bad none (some ⟨"postgresql.22012","Division by zero during the supplied call"⟩)
                (profileName := statementProfile) (externalConditions := facts) (extraFields := details)
            return ← report level good (some []) none false (some []) statementProfile facts (extraFields := details)
    if d.code == "routine_utility_execution" && site.isNone && !parametersPresent &&
        profile == .basicV37 && transactionPath.isNone && fuel == 1024 then
      if registered.isNone && sourceDefinition == definition then
        if let some cert := RoutineContract.MembershipExecution.check? definition schemaSource then
          let conditions := RoutineContract.MembershipExecution.conditions
          match cert.trace.result with
          | .error diagnostic =>
            let issue := RoutineContract.MembershipExecution.nativeIssue diagnostic
            return ← report level bad none (some issue) (profileName := statementProfile)
              (externalConditions := conditions) (extraFields := cert.fields)
          | .ok _ =>
            return ← report level good (some []) none false (some []) statementProfile conditions
              (extraFields := cert.fields ++ outputFields)
      if let .ok ctx := caller then
        if let some s := ctx.settings then
          if let some _ := RoutineContract.SessionExecution.missingResult? definition then
            return ← report level bad none (some ⟨"postgresql.42P13","A session command cannot supply a scalar SQL function result"⟩)
              (profileName := statementProfile)
              (externalConditions := ["The SQL validator is enabled and signature and namespace checks succeeded."])
              (extraFields := [("stage",toJson "sql-body"),("failurePhase",toJson "validation")])
          if let some cert := RoutineContract.SessionExecution.check? definition .supplied s then
            return ← reportSessionBody level cert
    if d.code == "routine_signature" && site.isNone && profile == .basicV37 &&
        transactionPath.isNone && registered.isNone && fuel == 1024 then
      if let .ok ctx := caller then
        if ctx.registry.isNone && ctx.routineInvocationTypes.isNone && ctx.enumInvocation.isNone then
          if let some cert := RoutineContract.CompositeArguments.check? false (catalog ++ ctx.compositeTypes) definition then
            let assumes := RoutineContract.CompositeArguments.conditions ++ rowConditions
            if !cert.accepted then
              return ← report level bad none (some ⟨"postgresql.42P13","The projection cannot be assigned to the declared result type"⟩)
                (profileName := statementProfile) (externalConditions := assumes) (extraFields := cert.report)
            return ← report level good (some []) none false (some []) statementProfile assumes
              (extraFields := cert.report ++ outputFields)
  -- A polymorphic declaration can register before a concrete SQL-language
  -- body is analyzed. Refine only the corresponding call-time failures.
  let invocationFailure := match body with
    | .error (.invalid d) => d.code == "parameter_binding" || d.code == "column_binding"
    | .error (.unsupported d) => ["cast_type","function_signature","pg_scalar_operands"].contains d.code
    | _ => false
  -- A qualified TEXT cast can now resolve directly. Retain the exact
  -- output evidence for the selected polymorphic invocation as well.
  let textInvocation := match body with
    | .ok _ => true
    | .error (.unsupported d) => d.code == "cast_type"
    | _ => false
  if textInvocation && site.isNone && profile == .basicV37 && catalog.isEmpty &&
      transactionPath.isNone && registered.isNone && fuel == 1024 then
    if let .ok ctx := caller then
      if ctx.registry.isNone && ctx.enumInvocation.isNone then
        if let some ts := ctx.routineInvocationTypes then
          if let some _ := RoutineContract.InformationSQL.textCall? definition ts then
            return ← report level good (some []) none false (some []) statementProfile
              (rowConditions ++ ["Only the selected input vector is checked. Explicit pg_catalog.text casts and overloaded operators use stock implementations and compatible collations. Value conversion and display settings remain external."])
              (extraFields := [("stage",toJson "sql-body"),("sqlBodyResultTypes",toJson ["text"])] ++ outputFields)
  if let .error (.unsupported d) := body then
    if ["function_signature","named_function_signature","call_overload","call_coercion",
        "function_binding","call_named_overload","call_named_variadic"].contains d.code &&
        site.isNone && profile == .basicV37 && catalog.isEmpty && !parametersPresent &&
        transactionPath.isNone && registered.isNone && fuel == 1024 then
      if let some proof := SuppliedCall.body? schemaSource definition then
        let conditions := SuppliedCall.conditions proof.analysis.snapshot
        let fields := ("stage",toJson "sql-body") :: outputFields
        if let some code := proof.error then
          return ← report level bad none (some ⟨"postgresql." ++ code,SuppliedCall.message code⟩)
            (profileName := statementProfile) (externalConditions := conditions) (extraFields := fields)
        return ← report level good (some []) none false (some []) statementProfile conditions (extraFields := fields)
  if invocationFailure && site.isNone && profile == .basicV37 && catalog.isEmpty &&
      !parametersPresent && transactionPath.isNone && registered.isNone && fuel == 1024 then
    if let .ok ctx := caller then
      if let some actual := ctx.routineInvocationTypes then
        if let some p := RoutineContract.InformationSQL.invalidCall? definition actual schemaSource then
          let reason := match p.error with
            | .parameter => "Parameter number exceeds the fixed SQL routine input count"
            | .field => "The subscript references an unbound column or SQL routine argument"
            | .overload => "No pg_catalog function or operator accepts the supplied text operands"
            | .incompatible => "Incompatible SQL expression types"
          return ← report level bad none (some ⟨"postgresql." ++ p.error.code,reason⟩)
            (profileName := statementProfile)
            (externalConditions := RoutineContract.InformationSQL.invalidConditions)
            (extraFields := [("stage",toJson "sql-body"),("sqlBodyFailure",p.report)])
  if let .error (.unsupported d) := body then
    if ["whole_row_function","whole_row_reference","system_column","relation_source","routine_signature"].contains d.code &&
        site.isNone && !parametersPresent && transactionPath.isNone && registered.isNone &&
        definition == sourceDefinition && caller.isOk && ordinaryTablesOnly schemaSource then
      if let some proof := SystemAttributeContract.functionBody? fuel profile catalog definition then
        let conditions := physicalConditions ++ [
          "The built-in SQL language is installed, the creation schema and signature are available, and the caller has the required privileges. Only the SQL body and result conversion are checked."]
        let fields := [("stage",toJson "sql-body"),("baseTableProjection",toJson true)] ++ outputFields
        if let some err := proof.error then
          let reason := if err == "42703" then "The JOIN row has no such unqualified system column"
            else if err == "42P02" then "The SQL function has no such positional argument"
            else if err == "22P02" then "Invalid input syntax for type boolean"
            else if err == "42804" then "WHERE requires a Boolean expression"
            else "The projected columns do not match the declared SQL function result"
          return ← report level bad none (some ⟨"postgresql." ++ err,reason⟩)
            (profileName := statementProfile) (externalConditions := conditions) (extraFields := fields)
        return ← report level good (some []) none false (some []) statementProfile conditions (extraFields := fields)
    if d.code == "whole_row_function" && site.isNone && !parametersPresent &&
        transactionPath.isNone && profile == .basicV37 && registered.isNone then
      if let .ok ctx := caller then
        if let some proof := RoutineContract.AliasProjection.resolve? profile catalog ctx definition fuel then
          let condition := rowConditions ++ [
            "The complete public function registry and ordinary, noninherited tables are visible after stock pg_catalog. No custom cast converts their row types.",
            "Whole-row lookup uses the supplied stored signature. Routine availability, access and execution are external."]
          let fields := [("argumentQualifier",toJson definition.name),("qualifiedField",toJson proof.field),
            ("qualifiedBinding",toJson proof.selection.label)] ++ outputFields
          match proof.verdict with
          | .valid =>
            return ← report level good (some []) none false (some []) statementProfile condition (extraFields := fields)
          | .missing =>
            return ← report level bad none (some ⟨"postgresql.42703","No such column, applicable whole-row function or SQL argument"⟩)
              (profileName := statementProfile) (externalConditions := condition) (extraFields := fields)
          | .wrongResult =>
            return ← report level bad none (some ⟨"postgresql.42P13","The selected whole-row function result cannot be assigned to the declared SQL function result"⟩)
              (profileName := statementProfile) (externalConditions := condition) (extraFields := fields)
        if let some proof := RoutineContract.AliasProjection.check? profile catalog ctx definition fuel then
          let condition := rowConditions ++ [
            "The visible function registry is complete for function-on-row notation on this ordinary table, including any applicable built-ins, and the alias is the routine name."]
          let fields := ("argumentQualifier",toJson definition.name) :: outputFields
          if proof.accepted then
            return ← report level good (some []) none false (some []) statementProfile condition (extraFields := fields)
          return ← report level bad none (some ⟨"postgresql.42703","No such column, whole-row function or SQL argument"⟩)
            (profileName := statementProfile) (externalConditions := condition) (extraFields := fields)
    if ["plpgsql_raise_dynamic_code","plpgsql_raise_nullable"].contains d.code &&
        site.isNone && !parametersPresent && transactionPath.isNone && profile == .basicV37 &&
        registered.isNone then
      if let .ok ctx := caller then
        if let some proof := PLpgSQL.RaiseInvocation.check? profile catalog ctx definition schemaSource fuel then
          let condition := rowConditions ++ [
            "At the first RAISE, routineInvocationArguments gives the evaluated text inputs in declaration order. A well-formed RAISE EXCEPTION still raises an error when executed."]
          let fields := [("stage",toJson "plpgsql-body"),("raiseSeverity",toJson proof.site.severity.keyword),
            ("raiseOptions",toJson (proof.site.options.map (·.1.keyword)))] ++ outputFields
          if let some issue := proof.issue then
            return ← report level bad none (some issue.diagnostic)
              (profileName := statementProfile) (externalConditions := condition) (extraFields := fields)
          return ← report level good (some []) none false (some []) statementProfile condition (extraFields := fields)
    if d.code == "nonvolatile_function_body" && site.isNone && !parametersPresent &&
        transactionPath.isNone && profile == .basicV37 && registered.isNone then
      if let .ok ctx := caller then
        let nulls ← match RoutineContract.ReadOnly.decode schemaSource definition.arguments.length with
          | .ok flags => pure flags
          | .error _ =>
            return ← report level bad none (some ⟨"environment.routineInvocationNulls","Expected one Boolean null flag per input"⟩)
              (profileName := statementProfile)
        let some nulls := PLpgSQL.CommandArguments.callNulls definition.arguments schemaSource nulls |
          return ← report level bad none (some ⟨"environment.routineInvocationArguments",
            "Expected evaluated arguments matching the declared input types and any supplied null flags"⟩)
            (profileName := statementProfile)
        if let some proof := RoutineContract.ReadOnly.check? profile catalog definition ctx nulls fuel then
          let condition := rowConditions ++ [
            "The selected routine uses stock read-only execution rules and independent ordinary tables. Arguments have already been evaluated. SQL NULL is recorded by a true routineInvocationNulls flag or a null routineInvocationArguments entry."]
          let fields := [("readOnlyOperation", toJson proof.action.label)] ++ outputFields
          match proof.result with
          | .blocked =>
            return ← report level bad none (some ⟨"postgresql.0A000","A nonvolatile function cannot execute this write or row lock"⟩)
              (profileName := statementProfile) (externalConditions := condition)
              (extraFields := ("routineBodySkipped",toJson false) :: fields)
          | .conditional =>
            return ← report level "unsupported" none (some d) (profileName := statementProfile)
              (externalConditions := condition)
              (extraFields := ("strictCallOutcomes",Lean.Json.mkObj
                [("anyNull",toJson "returns-null"),("allPresent",toJson (if proof.action == .unusedCTE then "read" else "postgresql.0A000"))]) :: fields)
          | .skipped | .read =>
            return ← report level good (some []) none false (some []) statementProfile condition
              (extraFields := ("routineBodySkipped",toJson (proof.result == .skipped)) :: fields)
    if ["plpgsql_assignment_cast","plpgsql_subscript_bound"].contains d.code &&
        site.isNone && caller.isOk && !parametersPresent && transactionPath.isNone &&
        profile == .basicV37 && fuel == 1024 && registered.isNone &&
        PLpgSQL.LocalValue.tablesOnly schemaSource then
      if let some proof := PLpgSQL.LocalValue.firstFailure? definition then
        if proof.site.reason == d.code then
          return ← report level bad none (some proof.site.diagnostic) (profileName := statementProfile)
            (externalConditions := ["First call of the selected zero-input PL/pgSQL function using stock type input, assignment and subscript coercions. Registration is checked separately."])
            (extraFields := [("localValueRule",toJson proof.site.rule)])
    if site.isNone && !parametersPresent && transactionPath.isNone && registered.isNone &&
        profile == .basicV37 && fuel == 1024 &&
        ["plpgsql_record_assignment","plpgsql_expression","plpgsql_query_null","plpgsql_nullable_value",
         "plpgsql_query_width","plpgsql_into_width"].contains d.code then
      if let .ok ctx := caller then
        if let some proof := PLpgSQL.AssignmentEntry.check? catalog ctx schemaSource definition then
          let fields := [("assignmentEntry",Lean.Json.mkObj proof.plan.shape.fields)]
          let conditions := rowConditions ++ proof.plan.shape.conditions
          if let some state := proof.code then
            return ← report level bad none (some ⟨"postgresql." ++ state,
              PLpgSQL.AssignmentEntry.message state⟩) (profileName := statementProfile)
              (externalConditions := conditions) (extraFields := fields)
          return ← report level good (some []) none false (some []) statementProfile
            conditions (extraFields := fields ++ outputFields)
    if site.isNone && !parametersPresent && transactionPath.isNone && registered.isNone &&
        profile == .basicV37 && fuel == 1024 && sourceDefinition == definition && catalog.isEmpty &&
        ["plpgsql_assignment_cast","plpgsql_return_record","plpgsql_record_assignment","function_signature"].contains d.code then
      if let .ok ctx := caller then
        if let some proof := PLpgSQL.ConcreteEntry.check? schemaSource ctx definition d.code then
          let fields := [("concreteInvocation",proof.report)]
          if let some issue := proof.issue then
            return ← report level bad none (some issue) (profileName := statementProfile)
              (externalConditions := proof.conditions) (extraFields := fields)
          return ← report level good (some []) none false (some []) statementProfile proof.conditions
            (extraFields := fields ++ outputFields)
    if caller.isOk && !parametersPresent && transactionPath.isNone && registered.isNone &&
        profile == .basicV37 && fuel == 1024 &&
        ["plpgsql_label_shadow","routine_plpgsql_fallthrough","trigger_invocation_context",
         "plpgsql_assignment_cast","plpgsql_query_null","plpgsql_expression"].contains d.code then
      if let some witness := PLpgSQL.ControlEntry.check? catalog definition site schemaSource then
        let result := witness.result
        if result.reason == d.code then
          if let some issue := result.issue then
            return ← report level bad none (some issue) (profileName := statementProfile)
              (externalConditions := result.conditions) (extraFields := result.fields)
          return ← report level good (some []) none false (some []) statementProfile
            result.conditions (extraFields := result.fields ++ outputFields)
    if ["plpgsql_field_assignment","plpgsql_expression","pg_scalar_operands","cast_type",
        "routine_plpgsql_fallthrough","plpgsql_assignment_cast","plpgsql_dynamic_sql"].contains d.code && site.isNone && caller.isOk &&
        !parametersPresent && transactionPath.isNone && registered.isNone && profile == .basicV37 &&
        fuel == 1024 && sourceDefinition == definition && PLpgSQL.LocalValue.tablesOnly schemaSource then
      if let some projected := PLpgSQL.TriggerSite.projection? definition then
        return ← report level "unsupported" none (some d) (profileName := statementProfile)
          (extraFields := [("staticContract",projected.report)])
      if let some program := PLpgSQL.PartitionBlock.certify definition then
        return ← report level "unsupported" none (some d) (profileName := statementProfile)
          (extraFields := [("staticContract",program.report)])
      if let some program := PLpgSQL.PartitionTree.certify definition then
        return ← report level "unsupported" none (some d) (profileName := statementProfile)
          (extraFields := [("staticContract",program.report)])
      if let some program := PLpgSQL.StoredIndexDrop.certify definition then
        return ← report level "unsupported" none (some d) (profileName := statementProfile)
          (extraFields := [("staticContract",program.report)])
      if let some program := PLpgSQL.TransitionPlan.certify definition then
        return ← report level "unsupported" none (some d) (profileName := statementProfile)
          (extraFields := [("staticContract",program.report)])
      if let some program := PLpgSQL.TruncateLog.certify definition then
        return ← report level "unsupported" none (some d) (profileName := statementProfile)
          (extraFields := [("staticContract",program.report)])
      if let some program := PLpgSQL.TriggerTransfer.certify definition then
        return ← report level "unsupported" none (some d) (profileName := statementProfile)
          (extraFields := [("staticContract",program.report)])
    if caller.isOk && !parametersPresent && transactionPath.isNone && registered.isNone &&
        profile == .basicV37 && fuel == 1024 && sourceDefinition == definition && site.isSome then
      if let some firing := site then
        if let .ok doc := Lean.Json.parse schemaSource then
          if d.code == "plpgsql_assignment_cast" then
            if let some proof := PLpgSQL.TriggerSite.check? catalog definition firing doc then
              let outcome := proof.val
              if outcome matches .conditional _ then
                return ← report level "unsupported" none (some d) (profileName := statementProfile)
                  (extraFields := outcome.fields)
              let conditions := PLpgSQL.TriggerSite.conditions
              if let some issue := outcome.issue then
                return ← report level bad none (some issue) (profileName := statementProfile)
                  (externalConditions := conditions) (extraFields := outcome.fields ++ outputFields)
              return ← report level good (some []) none false (some []) statementProfile
                conditions (extraFields := outcome.fields ++ outputFields)
          if d.code == "routine_plpgsql_fallthrough" then
            if let some path := PLpgSQL.TriggerSite.path? catalog definition firing doc then
              let conditions := ["The installed trigger fires at the supplied event, timing and level on the stated ordinary table, under stock text comparison and no conflicting objects or hooks."]
              if !path.returned then
                return ← report level bad none (some ⟨"postgresql.2F005","The supplied firing reaches the end of the trigger function"⟩)
                  (profileName := statementProfile) (externalConditions := conditions) (extraFields := path.fields ++ outputFields)
              return ← report level good (some []) none false (some []) statementProfile
                conditions (extraFields := path.fields ++ outputFields)
    if d.code == "routine_plpgsql_fallthrough" && site.isNone && !parametersPresent &&
        profile == .basicV37 && transactionPath.isNone && registered.isNone && fuel == 1024 then
      if let .ok ctx := caller then
        if let some call := PLpgSQL.InvocationFlow.check? definition schemaSource catalog ctx then
          if let some issue := call.result.issue then
            return ← report level bad none (some issue) (profileName := statementProfile)
              (externalConditions := PLpgSQL.InvocationFlow.conditions) (extraFields := call.fields)
          return ← report level good (some []) none false (some []) statementProfile
            PLpgSQL.InvocationFlow.conditions (extraFields := call.fields ++ outputFields)
    if ["routine_plpgsql_fallthrough","plpgsql_query_shape"].contains d.code && site.isNone &&
        profile == .basicV37 && catalog.isEmpty && transactionPath.isNone && fuel == 1024 &&
        registered.isNone && sourceDefinition == definition then
      if let some cert := PLpgSQL.ScalarQueries.check? definition (some schemaSource) then
        return ← report level bad none (some cert.result.diagnostic) (profileName := statementProfile)
          (externalConditions := PLpgSQL.ScalarQueries.conditions) (extraFields := cert.fields)
    if site.isNone && catalog.isEmpty && profile == .basicV37 && fuel == 1024 && caller.isOk &&
        !parametersPresent && transactionPath.isNone && registered.isNone && sourceDefinition == definition then
      if d.code == "plpgsql_expression" then
        if let some w := PLpgSQL.BackendPolling.certify definition then
          if PLpgSQL.LocalValue.tablesOnly schemaSource then
            return ← report level "unsupported" none (some d) (profileName := statementProfile)
              (extraFields := [("staticContract",w.report)])
          if let .ok doc := Lean.Json.parse schemaSource then
            if let some e := PLpgSQL.BackendPolling.check? w doc then
              return ← report level good (some []) none false (some []) statementProfile
                PLpgSQL.BackendPolling.conditions (extraFields := [("backendPolling",e.report)] ++ outputFields)
        if let some e := PLpgSQL.HandledField.check? definition schemaSource then
          return ← report level good (some []) none false (some []) statementProfile
            PLpgSQL.HandledField.conditions (extraFields := [("handledField",e.report)] ++ outputFields)
        if PLpgSQL.LocalValue.tablesOnly schemaSource then
          if let some w := PLpgSQL.SuppliedResolution.openCall? definition then
            return ← report level "unsupported" none (some d) (profileName := statementProfile)
              (extraFields := [("staticContract",w.report)])
      if d.code == "function_signature" then
        if let some e := PLpgSQL.StackedCall.check? definition schemaSource then
          return ← report level good (some []) none false (some []) statementProfile
            PLpgSQL.StackedCall.conditions (extraFields := [("stackedCall",e.report)] ++ outputFields)
        if let some e := PLpgSQL.StackCalls.check? definition schemaSource then
          let fields := [("stackCall",e.report)] ++ outputFields
          let conditions := PLpgSQL.StackCalls.conditions
          if let some issue := e.issue then
            return ← report level bad none (some issue) (profileName := statementProfile)
              (externalConditions := conditions) (extraFields := fields)
          return ← report level good (some []) none false (some []) statementProfile conditions
            (extraFields := fields)
      if d.code == "function_signature" && PLpgSQL.LocalValue.tablesOnly schemaSource then
        if let some w := PLpgSQL.CalleeSites.trigger? definition then
          return ← report level "unsupported" none (some d) (profileName := statementProfile)
            (extraFields := [("staticContract",w.report)])
        if let some w := PLpgSQL.SuppliedResolution.openGuard? definition then
          return ← report level "unsupported" none (some d) (profileName := statementProfile)
            (extraFields := [("staticContract",w.report)])
        if let some w := PLpgSQL.ConcreteEntry.recursion? definition then
          return ← report level "unsupported" none (some d) (profileName := statementProfile)
            (extraFields := [("staticContract",w.report)])
        if let some w := PLpgSQL.SuppliedResolution.openCall? definition then
          return ← report level "unsupported" none (some d) (profileName := statementProfile)
            (extraFields := [("staticContract",w.report)])
      if d.code == "cast_type" then
        if let some w := PLpgSQL.TypeResolution.certify definition then
          if PLpgSQL.LocalValue.tablesOnly schemaSource then
            return ← report level "unsupported" none (some d) (profileName := statementProfile)
              (extraFields := [("staticContract",w.report)])
          if let .ok doc := Lean.Json.parse schemaSource then
            if let some e := PLpgSQL.TypeResolution.check? w doc then
              let fields := [("typeResolution",e.report)] ++ outputFields
              let conditions := PLpgSQL.TypeResolution.conditions
              if let some issue := e.issue then
                return ← report level bad none (some issue) (profileName := statementProfile)
                  (externalConditions := conditions) (extraFields := fields)
              return ← report level good (some []) none false (some []) statementProfile conditions
                (extraFields := fields)
      if d.code == "table_function_descriptor" then
        if let some w := PLpgSQL.ConversionRetry.certify definition then
          if PLpgSQL.LocalValue.tablesOnly schemaSource then
            return ← report level "unsupported" none (some d) (profileName := statementProfile)
              (extraFields := [("staticContract",w.report)])
          if let .ok doc := Lean.Json.parse schemaSource then
            if let some e := PLpgSQL.ConversionRetry.check? w doc then
              let fields := [("conversionRetry",e.report)] ++ outputFields
              let conditions := PLpgSQL.ConversionRetry.conditions
              if let some issue := e.issue then
                return ← report level bad none (some issue) (profileName := statementProfile)
                  (externalConditions := conditions) (extraFields := fields)
              return ← report level good (some []) none false (some []) statementProfile conditions
                (extraFields := fields)
    if d.code == "function_signature" && site.isNone && profile == .basicV37 && catalog.isEmpty &&
        transactionPath.isNone && registered.isNone && fuel == 1024 then
      if let .ok _ := caller then
        if let some proof := RoutineContract.Invocation.Temporary.supplied? definition schemaSource then
          return ← report level good (some []) none false (some []) statementProfile
            RoutineContract.Invocation.Temporary.suppliedConditions
            (extraFields := ("temporaryImage",proof.report) :: outputFields)
    if d.code == "function_signature" && site.isNone && caller.isOk &&
        catalog.isEmpty && !parametersPresent && transactionPath.isNone && profile == .basicV37 then
      if let some boundSource := PLpgSQL.CommandArguments.commandSource definition.arguments schemaSource then
        if let some c := PLpgSQL.CollationInspection.check? profile definition boundSource fuel then
          let fields := c.fields.map fun a => Lean.Json.mkObj
            [("attnum",toJson a.number),("name",toJson a.name),("type",toJson (contractSqlTypeName a.type)),
             ("collation",toJson (a.collation.map CollationId.label))]
          return ← report level good (some []) none false (some []) statementProfile
            (PLpgSQL.CollationInspection.conditions ++ [plExecutionConditions] ++ rowConditions)
            (extraFields := [("dynamicCommandBinding",toJson "collation-inspection"),
              ("preparedName",toJson c.shape.frame.planName),("temporaryViewName",toJson c.shape.frame.viewName),
              ("viewAttributes",toJson fields)] ++ outputFields)
        if let some c := PLpgSQL.CollationInspection.handled? profile definition boundSource fuel then
          let (prep,view) := c.phase.codes
          let caught := Lean.Json.mkObj [("prepare",toJson prep),("view",toJson view),("columns",Lean.Json.null)]
          return ← report level good (some []) none false (some []) statementProfile
            (PLpgSQL.CollationInspection.caughtConditions ++ [plExecutionConditions] ++ rowConditions)
            (extraFields := [("dynamicCommandBinding",toJson "collation-inspection"),
              ("preparedName",toJson c.shape.frame.planName),("temporaryViewName",toJson c.shape.frame.viewName),
              ("caughtCommand",caught)] ++ outputFields)
    if d.code == "ddl_shape" && site.isNone && caller.isOk && !parametersPresent &&
        transactionPath.isNone && registered.isNone && profile == .basicV37 && fuel == 1024 &&
        sourceDefinition == definition then
      if let some program := PLpgSQL.TemporaryPlan.certify definition then
        if PLpgSQL.LocalValue.tablesOnly schemaSource then
          return ← report level "unsupported" none (some d) (profileName := statementProfile)
            (extraFields := [("staticContract",program.report)])
        if let .ok doc := Lean.Json.parse schemaSource then
          if (doc.getObjVal? "plpgsqlTemporary").isOk then
            let some proof := PLpgSQL.TemporaryPlan.check? program doc
              | return ← report level "unsupported" none
                  (some ⟨"plpgsql_temporary_plan","The temporary namespace or arguments do not establish this invocation"⟩)
                  (profileName := statementProfile)
            let fields := [("temporaryPlan",proof.report)] ++ outputFields
            let conditions := PLpgSQL.TemporaryPlan.conditions
            if let some issue := proof.outcome.issue then
              return ← report level bad none (some issue) (profileName := statementProfile)
                (externalConditions := conditions) (extraFields := fields)
            return ← report level good (some []) none false (some []) statementProfile conditions
              (extraFields := fields)
      if let some program := PLpgSQL.TemporaryInsert.certify definition then
        if PLpgSQL.LocalValue.tablesOnly schemaSource then
          return ← report level "unsupported" none (some d) (profileName := statementProfile)
            (extraFields := [("staticContract",program.report)])
        if let .ok doc := Lean.Json.parse schemaSource then
          if (doc.getObjVal? "plpgsqlTemporary").isOk then
            let some proof := PLpgSQL.TemporaryInsert.check? program doc
              | return ← report level "unsupported" none
                  (some ⟨"plpgsql_temporary_insert","The temporary namespace or callee do not establish this invocation"⟩)
                  (profileName := statementProfile)
            return ← report level bad none (some proof.issue) (profileName := statementProfile)
              (externalConditions := PLpgSQL.TemporaryInsert.conditions)
              (extraFields := [("temporaryInsert",proof.report)] ++ outputFields)
    if d.code == "plpgsql_dynamic_sql" && site.isNone && caller.isOk && !parametersPresent &&
        transactionPath.isNone && registered.isNone && profile == .basicV37 && fuel == 1024 &&
        sourceDefinition == definition then
      if let .ok doc := Lean.Json.parse schemaSource then
        if (doc.getObjVal? "plpgsqlPartitionTree").isOk then
          if let some program := PLpgSQL.PartitionTree.certify definition then
            let some proof := PLpgSQL.PartitionTree.check? program doc
              | return ← report level "unsupported" none
                  (some ⟨"plpgsql_partition_tree","The partition tree, log or arguments do not establish this invocation"⟩)
                  (profileName := statementProfile)
            let fields := [("partitionTree",proof.report)] ++ outputFields
            let conditions := PLpgSQL.PartitionTree.conditions
            if let some issue := proof.outcome.issue then
              return ← report level bad none (some issue) (profileName := statementProfile)
                (externalConditions := conditions) (extraFields := fields)
            return ← report level good (some []) none false (some []) statementProfile conditions
              (extraFields := fields)
        if (doc.getObjVal? "objectDropState").isOk then
          if let some program := PLpgSQL.StoredIndexDrop.certify definition then
            let some proof := PLpgSQL.StoredIndexDrop.check? program doc
              | return ← report level "unsupported" none
                  (some ⟨"plpgsql_stored_index_drop","The object names, dependencies or arguments do not establish this invocation"⟩)
                  (profileName := statementProfile)
            let fields := [("storedIndexDrop",proof.report)] ++ outputFields
            let conditions := PLpgSQL.StoredIndexDrop.conditions
            if let some issue := proof.outcome.issue then
              return ← report level bad none (some issue) (profileName := statementProfile)
                (externalConditions := conditions) (extraFields := fields)
            return ← report level good (some []) none false (some []) statementProfile conditions
              (extraFields := fields)
    if d.code == "plpgsql_dynamic_sql" && site.isNone then
      if let .ok ctx := caller then
        if let some boundSource := PLpgSQL.CommandArguments.commandSource definition.arguments schemaSource then
          let mode := if boundSource == schemaSource then "argument" else "invocation"
          if catalog.isEmpty && !parametersPresent && transactionPath.isNone && profile == .basicV37 then
            let assumptions := ["The supplied text and optional second argument are the complete non-null invocation inputs. Stock PL/pgSQL and SQL resolution with a fresh temporary schema and empty prepared statement registry.",
              "Default search path, unshadowed system views and built-ins, temporary object privileges and no intervening catalog changes. Session cleanup is checked on the normal path. Planner, data and runtime exceptions are external.",
              plExecutionConditions]
            if let some c := PLpgSQL.SessionCommand.check? profile definition boundSource fuel then
              return ← report level good (some []) none false (some []) statementProfile
                (assumptions ++ rowConditions)
                (extraFields := [("dynamicCommandBinding",toJson "prepared-statement"),
                  ("preparedName",toJson c.plan.definition.name),("checksExecute",toJson c.plan.executes),
                  ("checksExplain",toJson c.plan.explains)] ++ outputFields)
            if let some c := PLpgSQL.PreparedParameters.check? profile definition boundSource fuel then
              return ← report level good (some []) none false (some []) statementProfile
                (assumptions ++ ["Numbered parameters are inferred in PREPARE only. EXPLAIN analyzes the original query without bindings and EXECUTE supplies no arguments. The checked handlers catch those failures."] ++ rowConditions)
                (extraFields := [("dynamicCommandBinding",toJson "prepared-statement"),
                  ("preparedName",toJson c.plan.definition.name),("preparedParameters",c.report)] ++ outputFields)
            if let some c := PLpgSQL.SessionCommand.checkView? profile definition boundSource fuel then
              return ← report level good (some []) none false (some []) statementProfile
                (assumptions ++ rowConditions)
                (extraFields := [("dynamicCommandBinding",toJson "temporary-view"),
                  ("temporaryViewName",toJson c.view.name),("viewColumnCount",toJson c.created.output.length)] ++ outputFields)
            if let some c := PLpgSQL.ViewInspections.check? profile definition boundSource fuel then
              return ← report level good (some []) none false (some []) statementProfile
                (assumptions ++ ["Default PL/pgSQL assignment settings, stock type labels and collations. Extra result fields after the first are ignored for non-strict scalar INTO."] ++ rowConditions)
                (extraFields := [("dynamicCommandBinding",toJson "temporary-view"),
                  ("temporaryViewName",toJson c.view.name),("viewColumnCount",toJson c.columns.length),
                  ("viewInspection",c.report)] ++ outputFields)
          if let some proof := PLpgSQL.CommandBinding.check? profile catalog ctx definition boundSource fuel then
            let (binding,condition) := match proof.binding.input with
              | some _ => (mode, "The supplied text equals the sole non-null argument at entry.")
              | none => ("initializer", "The first command reads a literal text initializer or uses stock pg_catalog.format with one %s and a literal integer initializer. No other function shadows format.")
            let initial := if proof.binding.initial then
                ["Fresh PostgreSQL 16.15 stock catalogs with no event triggers, no foreign tables, bootstrap access and default search path."]
              else []
            return ← report level good (some []) none false (some []) statementProfile
              ([condition, "Stock built-ins and operator resolution, the supplied table catalog, default PL/pgSQL name resolution and no shadowing by extra objects. Only static analysis of the bound command and body is checked.",
                plExecutionConditions] ++ initial ++ rowConditions)
              (extraFields := ("dynamicCommandBinding",toJson binding) :: outputFields)
          if let some failure := PLpgSQL.CommandBinding.refute? profile catalog ctx definition boundSource fuel then
            return ← report level bad none (some ⟨"postgresql." ++ failure.sqlstate,failure.reason.message⟩)
              (profileName := statementProfile)
              (externalConditions := ["At entry the argument equals the supplied text. The body contains one unhandled RETURN QUERY EXECUTE with no USING values."])
              (extraFields := [("dynamicCommandBinding",toJson mode)])
        if catalog.isEmpty && !parametersPresent && transactionPath.isNone && registered.isNone &&
            profile == .basicV37 && fuel == 1024 && sourceDefinition == definition then
          if let some proof := PLpgSQL.SessionFailures.certify? definition schemaSource then
            return ← report level good (some []) none false (some []) statementProfile
              PLpgSQL.SessionFailures.conditions
              (extraFields := [("dynamicCommandBinding",toJson proof.entry.binding),
                ("sessionFailure",proof.report)] ++ outputFields)
          if let some proof := PLpgSQL.DynamicRows.Discard.certify? definition schemaSource then
            let fields := [("dynamicCommandBinding",toJson proof.invocation.binding),("dynamicError",proof.report)]
            let conditions := PLpgSQL.DynamicInto.conditions
            if let some issue := proof.issue then
              return ← report level bad none (some issue) (profileName := statementProfile)
                (externalConditions := conditions) (extraFields := fields)
            return ← report level good (some []) none false (some []) statementProfile conditions
              (extraFields := fields ++ outputFields)
          if let some proof := PLpgSQL.DynamicAnalysis.certify? definition schemaSource then
            let fields := [("dynamicCommandBinding",toJson proof.input.tag),("dynamicAnalysis",proof.report)]
            let conditions := PLpgSQL.DynamicAnalysis.conditions
            if let some issue := proof.issue then
              return ← report level bad none (some issue) (profileName := statementProfile)
                (externalConditions := conditions) (extraFields := fields)
            return ← report level good (some []) none false (some []) statementProfile conditions
              (extraFields := fields ++ outputFields)
          if let some proof := PLpgSQL.DynamicFor.certify? definition schemaSource then
            let fields := [("dynamicCommandBinding",toJson "invocation"),("dynamicFor",proof.report)]
            let conditions := PLpgSQL.DynamicFor.conditions
            if let some issue := proof.issue then
              return ← report level bad none (some issue) (profileName := statementProfile)
                (externalConditions := conditions) (extraFields := fields)
            return ← report level good (some []) none false (some []) statementProfile conditions
              (extraFields := fields ++ outputFields)
          if let some proof := PLpgSQL.DynamicRows.certify? definition schemaSource then
            let fields := [("dynamicCommandBinding",toJson "invocation"),("dynamicRows",proof.report)]
            let conditions := PLpgSQL.DynamicRows.conditions
            if let some issue := proof.issue then
              return ← report level bad none (some issue) (profileName := statementProfile)
                (externalConditions := conditions) (extraFields := fields)
            return ← report level good (some []) none false (some []) statementProfile conditions
              (extraFields := fields ++ outputFields)
          if let some proof := PLpgSQL.DynamicInto.certify? definition schemaSource then
            let fields := [("dynamicCommandBinding",toJson "invocation"),("dynamicInto",proof.report)]
            let conditions := PLpgSQL.DynamicInto.conditions
            if let some issue := proof.issue then
              return ← report level bad none (some issue) (profileName := statementProfile)
                (externalConditions := conditions) (extraFields := fields)
            return ← report level good (some []) none false (some []) statementProfile conditions
              (extraFields := fields ++ outputFields)
        if let some failure := PLpgSQL.CommandArguments.formatFailure? definition schemaSource then
          let tag := if definition.arguments.isEmpty then "locals" else "invocation"
          return ← report level bad none (some failure.issue.issue) (profileName := statementProfile)
            (externalConditions := boundCommandConditions)
            (extraFields := [("dynamicCommandBinding",toJson tag),("failurePhase",toJson "format")])
        if let some evidence := PLpgSQL.CommandArguments.routine? profile catalog ctx definition schemaSource fuel then
          let tag := if definition.arguments.isEmpty then "locals" else "invocation"
          let fields := [("dynamicCommandBinding",toJson tag)]
          if let some issue := evidence.diagnostic then
            return ← report level bad none (some issue) (profileName := statementProfile)
              (externalConditions := boundCommandConditions) (extraFields := fields)
          return ← report level good (some []) none false (some []) statementProfile
            (boundCommandConditions ++ rowConditions) (extraFields := fields ++ outputFields)
  -- Apply catalog-specific first-use rules only after a successful
  -- registration. A failed or deferred declaration gives no body evidence.
  if let some state := registered then
    if let .error (.unsupported d) := body then
      if let .ok ctx := caller then
        if site.isNone then
          if let some decision := PLpgSQL.CatalogUse.decide? schemaSource state definition d.code profile catalog ctx fuel then
            match decision with
            | .ok condition =>
              return ← report level good (some []) none false (some []) statementProfile
                (condition :: rowConditions) (extraFields := outputFields)
            | .error issue => return ← report level bad none (some issue) (profileName := statementProfile)
        if let some facts := PLpgSQL.CatalogInvocation.decode schemaSource then
          if let some issue := PLpgSQL.CatalogInvocation.refute? state facts ctx definition d.code then
            return ← report level bad none (some issue) (profileName := statementProfile)
              (extraFields := if site.isSome then [("triggerInvocationChecked",toJson true)] else [])
          if site.isNone && ["routine_signature","routine_plpgsql_arguments","plpgsql_local_type"].contains d.code then
            if let some _ := PLpgSQL.CatalogInvocation.check state facts ctx definition profile catalog fuel then
              return ← report level good (some []) none false (some []) statementProfile
                (["The supplied pg_type, pg_cast and domain constraints apply at first use with stock built-in operators and functions. Arguments, domain checks on runtime values, numeric rounding and bounds, and array dimensions are execution conditions.",
                  plExecutionConditions] ++ rowConditions) (extraFields := outputFields)
  match body with
  | .ok _ =>
    report level good (some []) none false (some []) statementProfile
      (["The built-in language is installed and check_function_bodies is enabled. PL/pgSQL uses variable_conflict=error unless the routine overrides it, default collation for PL variables and arguments, and the supplied stable table catalog. The schema and routine signature are available for creation or compatible replacement.",
       "Routine catalog changes, privileges, dependencies, runtime argument values, cursor portal state, side effects and execution are external.", plExecutionConditions] ++ rowConditions) (extraFields := outputFields)
  | .error (.invalid d) => report level bad none (some d) (profileName := statementProfile)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := statementProfile)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := statementProfile)


private def reportDeclarationLookup (level : Assurance.Level) (schema : String) (block : Advanced.PLProgram)
    (routine : Option Advanced.Routine := none) : IO (Option AssuranceReply) := do
  let some names := DDLContract.SchemaCreate.namesOnly? schema | return none
  let code := if level == .declarative then "invalid" else "rejected"
  if let some r := routine then
    unless PLpgSQL.DeclarationLookup.header r do return none
    if PLpgSQL.DeclarationLookup.compilationPath names then
      if let some cert := PLpgSQL.ResolvedLocals.compile? r then
        if cert.witness.issue matches .unboundCursor then
          return some (← report level code none
            (some ⟨"postgresql." ++ cert.witness.issue.state,"The cursor FOR loop requires a bound cursor"⟩)
            (profileName := some RoutineContract.profileName)
            (externalConditions := PLpgSQL.DeclarationLookup.conditions)
            (extraFields := [("compileBinding",Lean.Json.mkObj [("type",toJson cert.target),
              ("stage","compilation"),("sqlstate",toJson cert.witness.issue.state)])]))
  let outerNames := (routine.map fun r => r.name :: r.arguments.filterMap (·.name)).getD []
  let some bad := PLpgSQL.DeclarationLookup.decide? names outerNames block | return none
  let profile := if routine.isSome then RoutineContract.profileName else PLpgSQL.profileName
  return some (← report level code none (some bad.issue) (profileName := some profile)
    (externalConditions := PLpgSQL.DeclarationLookup.conditions)
    (extraFields := [("declarationLookup",bad.report)]))

private def reportCompileBinding (level : Assurance.Level) (r : Advanced.Routine)
    (catalog : Advanced.Catalog) (source : String) (reply : AssuranceReply) : IO AssuranceReply := do
  let code := (reply.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption
  unless code.any (["routine_signature","plpgsql_diagnostic_target","plpgsql_cursor_binding"].contains ·) do
    return reply
  let some cert := PLpgSQL.ResolvedLocals.compile? r | return reply
  let .ok doc := Lean.Json.parse source | return reply
  if doc == Lean.Json.mkObj [("tables",.arr #[])] then
    return {reply with result := reply.result.setObjVal! "staticContract" cert.pending}
  let .ok (types,none) := decodePLRowContext source | return reply
  unless cert.applies doc catalog types do return reply
  let msg := if cert.witness.issue.composite.isSome then "GET DIAGNOSTICS requires a scalar target"
             else "The cursor FOR loop requires a bound cursor"
  return ← report level (if level == .declarative then "invalid" else "rejected") none
    (some ⟨"postgresql." ++ cert.witness.issue.state,msg⟩)
    (profileName := some RoutineContract.profileName)
    (externalConditions := ["When compilation is reached with the supplied visible types, stock PL/pgSQL and no earlier errors."])
    (extraFields := [("compileBinding",Lean.Json.mkObj [("type",toJson cert.target),
      ("stage","compilation"),("sqlstate",toJson cert.witness.issue.state)])])

private def reportInlineType (level : Assurance.Level) (schema source : String)
    (body : Advanced.PLProgram) : IO (Option AssuranceReply) := do
  let some cert := PLpgSQL.InlineTypes.certify? schema source body | return none
  let c := cert.projection
  let fields := [("inlineType",c.json)]
  if let some d := c.issue then
    return some (← report level (if level == .declarative then "invalid" else "rejected") none
      (some d) (profileName := some PLpgSQL.profileName)
      (externalConditions := c.conditions) (extraFields := fields))
  return some (← report level (if level == .declarative then "valid" else "checked")
    (some []) none false (some []) (some PLpgSQL.profileName) c.conditions (extraFields := fields))

private def reportResolvedLocal (level : Assurance.Level) (out : PLpgSQL.ResolvedLocals.Result)
    (isInline : Bool) : IO AssuranceReply := do
  let profile := some (if isInline then PLpgSQL.profileName else RoutineContract.profileName)
  let fields := [("resolvedLocal",out.report isInline)]
  if let some issue := out.issue then
    return ← report level (if level == .declarative then "invalid" else "rejected") none (some issue)
      (profileName := profile) (externalConditions := out.assumptions) (extraFields := fields)
  report level (if level == .declarative then "valid" else "checked") (some []) none isInline (some [])
    profile out.assumptions (extraFields := fields)

private def reportNominalInvocation (level : Assurance.Level) (c : PLpgSQL.NominalInvocation.Result)
    (prior : Lean.Json) (isInline : Bool) : IO AssuranceReply := do
  let profile := some (if isInline then PLpgSQL.profileName else RoutineContract.profileName)
  let fields := [("nominalInvocation",c.json),("priorDiagnostic",prior)]
  let assumptions := PLpgSQL.NominalInvocation.conditions
  if let some issue := c.issue then
    return ← report level (if level == .declarative then "invalid" else "rejected") none (some issue)
      (profileName := profile) (externalConditions := assumptions) (extraFields := fields)
  report level (if level == .declarative then "valid" else "checked") (some []) none isInline (some [])
    profile assumptions (extraFields := fields)

private def reportCompositeInto {source ctx block} (level : Assurance.Level)
    (cert : PLpgSQL.CompositeInto.Certificate source ctx block) : IO AssuranceReply := do
  let fields := [("compositeInto",cert.report)]
  let profile := some PLpgSQL.profileName
  if let some issue := cert.issue then
    return ← report level (if level == .declarative then "invalid" else "rejected") none (some issue)
      (profileName := profile) (externalConditions := PLpgSQL.CompositeInto.conditions) (extraFields := fields)
  report level (if level == .declarative then "valid" else "checked") (some []) none true (some [])
    profile PLpgSQL.CompositeInto.conditions (extraFields := fields)

private def reportClosedEntry (level : Assurance.Level) (out : PLpgSQL.ClosedQuery.Result)
    (isInline : Bool) (prior : Option (Advanced.PLProgram × String) := none) : IO AssuranceReply := do
  let profile := some (if isInline then PLpgSQL.profileName else RoutineContract.profileName)
  -- Retain both proofs on the intersection with the earlier local-value
  -- analysis, provided the same rule is applicable and the results agree.
  let localEvidence := do
    let (body,reason) ← prior
    let localProof ← PLpgSQL.LocalValue.check? body
    guard (localProof.val.reason == reason &&
      localProof.val.diagnostic.map SelectContract.Diagnostic.code == out.issue.map SelectContract.Diagnostic.code)
    return [("stage",toJson "plpgsql-body"),("localValueRule",toJson localProof.val.rule)]
  let fields := ("closedEntry",out.report isInline) :: localEvidence.getD []
  if let some issue := out.issue then
    return ← report level (if level == .declarative then "invalid" else "rejected") none (some issue)
      (profileName := profile) (externalConditions := out.conditions) (extraFields := fields)
  report level (if level == .declarative then "valid" else "checked") (some []) none isInline (some [])
    profile out.conditions (extraFields := fields)

private def reportRowCall (level : Assurance.Level) (definition : Advanced.Routine)
    (catalog : Advanced.Catalog) (schema : String) (reply : AssuranceReply) : IO AssuranceReply := do
  unless definition.result matches .scalar ⟨.named none _,[]⟩ | .setOf ⟨.named none _,[]⟩ do
    return reply
  unless definition.arguments.all (·.mode == .input) && definition.defaults.isEmpty &&
      definition.typeColumns.isEmpty && definition.writtenTypes.isEmpty do return reply
  let some plan := PLpgSQL.RowEntry.plan? definition | return reply
  let .ok doc := Lean.Json.parse schema | return reply
  let reason := (reply.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption
  if doc == Lean.Json.mkObj [("tables",.arr #[])] && reply.exitCode == 3 &&
      reason == some "routine_plpgsql_arguments" then
    return {reply with result := reply.result.setObjVal! "staticContract" (PLpgSQL.RowCalls.pending plan)}
  if reason.any (fun code => code.startsWith "environment." || code.endsWith ".catalog" ||
      code == "plpgsql_composite_types") then return reply
  let .ok (types,none) := decodePLRowContext schema | return reply
  let profile := some RoutineContract.profileName
  if reply.exitCode == 3 && reason == some "function_signature" then
    if let some cert := PLpgSQL.SequenceCache.check? plan catalog types doc then
      let fields := [("rowInvocation",cert.report)]
      let conditions := PLpgSQL.SequenceCache.conditions
      if let .error state := cert.result.outcome then
        let message := match state with
          | "22004" => "An integer FOR bound is NULL"
          | "2200H" => "The sequence has reached its limit"
          | _ => "RETURN NEXT cannot transfer the tuple to the named result"
        return ← report level (if level == .declarative then "invalid" else "rejected") none
          (some ⟨"postgresql." ++ state,message⟩)
          (profileName := profile) (externalConditions := conditions) (extraFields := fields)
      return ← report level (if level == .declarative then "valid" else "checked") (some []) none
        false (some []) profile conditions (extraFields := fields)
    if let some cert := PLpgSQL.SeriesBounds.check? plan catalog types doc then
      let fields := [("seriesBounds",cert.report)]
      let conditions := PLpgSQL.SeriesBounds.conditions cert.decision
      if let some state := cert.decision.error then
        let message := match cert.decision with
          | .plan (.lookup _) => "The RETURN QUERY helper does not resolve uniquely for text"
          | .plan _ => "The RETURN QUERY columns do not match the named row descriptor"
          | .lookup _ => "The loop cannot resolve a usable sequence"
          | _ => "The sequence limit or RETURN NEXT descriptor stops the loop"
        return ← report level (if level == .declarative then "invalid" else "rejected") none
          (some ⟨"postgresql." ++ state,message⟩)
          (profileName := profile) (externalConditions := conditions) (extraFields := fields)
      return ← report level (if level == .declarative then "valid" else "checked") (some []) none
        false (some []) profile conditions (extraFields := fields)
    if let some cert := PLpgSQL.SeriesPlanning.check? plan catalog types doc then
      let fields := [("seriesPlanning",cert.report)]
      let conditions := PLpgSQL.SeriesPlanning.conditions cert.decision
      if let some state := cert.decision.error then
        let message := match cert.decision with
          | .lookup .. => "The RETURN QUERY helper does not resolve uniquely for text"
          | .receiver => "The RETURN QUERY columns do not match the named row descriptor"
          | _ => "An integer FOR bound is NULL"
        return ← report level (if level == .declarative then "invalid" else "rejected") none
          (some ⟨"postgresql." ++ state,message⟩)
          (profileName := profile) (externalConditions := conditions) (extraFields := fields)
      return ← report level (if level == .declarative then "valid" else "checked") (some []) none
        false (some []) profile conditions (extraFields := fields)
  if let some cert := PLpgSQL.ScanPlanning.check? plan catalog types doc then
    let fields := [("scanPlanning",cert.report)]
    let conditions := PLpgSQL.ScanPlanning.conditions
    if let .fixed (.error state) := cert.decision then
      let message := match state with
        | "42702" => "Column reference matches both a PL/pgSQL variable and a table column"
        | "42703" => "The selected column is absent from the table"
        | "42883" => "No equality operator accepts this column and the integer key"
        | _ => "A reached RETURN NEXT cannot transfer the projected row to the named result"
      return ← report level (if level == .declarative then "invalid" else "rejected") none
        (some ⟨"postgresql." ++ state,message⟩)
        (profileName := profile) (externalConditions := conditions) (extraFields := fields)
    return ← report level (if level == .declarative then "valid" else "checked") (some []) none
      false (some []) profile conditions (extraFields := fields)
  let some call := PLpgSQL.RowCalls.check? plan catalog types doc
    | if (doc.getObjVal? "plpgsqlRowSource").isOk then
        return ← report level "unsupported" none
          (some ⟨"plpgsql_row_input","Expected complete row sources matching the result descriptor and inputs"⟩)
          (profileName := profile)
      else return reply
  let fields := [("rowInvocation",call.report)]
  let conditions := PLpgSQL.RowCalls.conditions
  if let .error state := call.outcome then
    return ← report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql." ++ state,"The supplied invocation fails while constructing its row result"⟩)
      (profileName := profile) (externalConditions := conditions) (extraFields := fields)
  return ← report level (if level == .declarative then "valid" else "checked") (some []) none
    false (some []) profile conditions (extraFields := fields)

private def reportDomainCall (level : Assurance.Level) (definition : Advanced.Routine)
    (schema : String) (reply : AssuranceReply) : IO AssuranceReply := do
  let code := (reply.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption
  unless code == some "routine_signature" || code == some "routine_plpgsql_arguments" do return reply
  let some plan := PLpgSQL.DomainCalls.project? definition | return reply
  let .ok doc := Lean.Json.parse schema | return reply
  if doc == Lean.Json.mkObj [("tables",.arr #[])] then
    return {reply with result := reply.result.setObjVal! "staticContract" plan.pending}
  if let some cert := PLpgSQL.DomainPlanning.check? plan doc then
    let profile := some RoutineContract.profileName
    let conditions := PLpgSQL.DomainPlanning.conditions
    let fields := [("domainPlanning",cert.report)]
    if cert.sqlstate == "00000" then
      return ← report level (if level == .declarative then "valid" else "checked") (some []) none
        false (some []) profile conditions (extraFields := fields)
    let message := if cert.sqlstate == "22003" then "Every admitted argument overflows during subtraction"
      else "Every admitted invocation fails a domain constraint"
    return ← report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql." ++ cert.sqlstate,message⟩) (profileName := profile)
      (externalConditions := conditions) (extraFields := fields)
  let some call := PLpgSQL.DomainCalls.check? plan doc | return reply
  let profile := some RoutineContract.profileName
  let fields := [("domainInvocation",call.report)]
  let conditions := PLpgSQL.DomainCalls.conditions
  if let .error state := call.outcome then
    return ← report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql." ++ state, if state == "22003" then "Integer overflow during subtraction"
        else "Domain constraint failed during this invocation"⟩)
      (profileName := profile) (externalConditions := conditions) (extraFields := fields)
  return ← report level (if level == .declarative then "valid" else "checked") (some []) none
    false (some []) profile conditions (extraFields := fields)

/-- A static command binding can be valid even when its later consumer
fails on the supplied values. Keep that binding and its evidence intact. -/
private def reportCursorTransfer (level : Assurance.Level) (r : Advanced.Routine)
    (schema : String) (reply : AssuranceReply) : IO AssuranceReply := do
  let reason := (reply.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption
  let deferred := reply.exitCode == 3 && reason.any
    (fun d => d == "plpgsql_dynamic_sql" || d == "plpgsql_setting")
  let priorBinding := reply.exitCode == 0 && (reply.result.getObjVal? "dynamicCommandBinding").isOk
  unless deferred || priorBinding do return reply
  if deferred && (Lean.Json.parse schema).toOption == some (Lean.Json.mkObj [("tables",.arr #[])]) then
    let some symbolic := PLpgSQL.CursorTransfer.certify r | return reply
    return {reply with result := reply.result.setObjVal! "staticContract" symbolic.report}
  let some entry := PLpgSQL.CursorTransfer.check? schema r | return reply
  if priorBinding then
    return {reply with result := reply.result.setObjVal! "cursorTransfer" entry.report}
  let fields := [("cursorTransfer",entry.report)]
  let profile := some RoutineContract.profileName
  if let some issue := entry.issue then
    return ← report level (if level == .declarative then "invalid" else "rejected") none
      (some issue) (profileName := profile) (externalConditions := entry.obligations)
      (extraFields := fields)
  report level (if level == .declarative then "valid" else "checked") (some []) none false
    (some []) profile entry.obligations (extraFields := fields)

private def reportLocaleBody (level : Assurance.Level) (issue : SelectContract.Diagnostic)
    (body : Advanced.PLProgram) (schema : String) : IO (Option AssuranceReply) := do
  unless issue.code == "plpgsql_dynamic_sql" do return none
  if let some c := PLpgSQL.InlineCatalog.check? schema body then
    let fields := [("inlineTransition",c.json)]
    if let some d := c.issue then
      return some (← report level (if level == .declarative then "invalid" else "rejected") none (some d)
        (profileName := some PLpgSQL.profileName) (externalConditions := c.conditions) (extraFields := fields))
    return some (← report level (if level == .declarative then "valid" else "checked")
      (some []) none false (some []) (some PLpgSQL.profileName) c.conditions (extraFields := fields))
  let some w := PLpgSQL.DatabaseLocale.certify body | return none
  let profile := some PLpgSQL.profileName
  if (Lean.Json.parse schema).toOption == some (Lean.Json.mkObj [("tables",.arr #[])]) then
    return some (← report level "unsupported" none (some issue) (profileName := profile)
      (extraFields := [("staticContract",w.report)]))
  let some out := PLpgSQL.DatabaseLocale.execute? w schema | return none
  if let some diag := out.issue then
    return some (← report level (if level == .declarative then "invalid" else "rejected") none
      (some diag) (profileName := profile) (externalConditions := PLpgSQL.DatabaseLocale.conditions)
      (extraFields := out.fields))
  return some (← report level (if level == .declarative then "valid" else "checked") (some [])
    none false (some []) profile PLpgSQL.DatabaseLocale.conditions (extraFields := out.fields))

private def reportSuppliedDynamic (level : Assurance.Level) (issue : SelectContract.Diagnostic)
    (body : Advanced.PLProgram) (schema : String) : IO (Option AssuranceReply) := do
  unless ["plpgsql_dynamic_sql","cast_type","function_signature","plpgsql_local_type",
      "named_function_signature"].contains issue.code do return none
  let profile := some PLpgSQL.profileName
  let finish := fun (symbolic : Lean.Json) (conditions : List String)
      (decide : Unit → Option (Option SelectContract.Diagnostic × List (String × Lean.Json))) => do
    if (Lean.Json.parse schema).toOption == some (Lean.Json.mkObj [("tables",.arr #[])]) then
      return some (← report level "unsupported" none (some issue) (profileName := profile)
        (extraFields := [("staticContract",symbolic)]))
    let some (diag,fields) := decide () | return none
    if let some d := diag then
      return some (← report level (if level == .declarative then "invalid" else "rejected") none
        (some d) (profileName := profile) (externalConditions := conditions) (extraFields := fields))
    return some (← report level (if level == .declarative then "valid" else "checked") (some [])
      none false (some []) profile conditions (extraFields := fields))
  if issue.code == "plpgsql_dynamic_sql" then
    if let some proof := PLpgSQL.DynamicInto.inline? body schema then
      let fields := [("dynamicCommandBinding",toJson "locals"),("dynamicInto",proof.report)]
      let conditions := PLpgSQL.DynamicInto.inlineConditions
      if let some d := proof.issue then
        return some (← report level (if level == .declarative then "invalid" else "rejected") none
          (some d) (profileName := profile) (externalConditions := conditions) (extraFields := fields))
      return some (← report level (if level == .declarative then "valid" else "checked") (some [])
        none false (some []) profile conditions (extraFields := fields))
  if let some w := PLpgSQL.EntryFacts.certify (.doBlock body) issue.code then
    return ← finish w.plan.report w.plan.conditions fun _ => do
      let e ← PLpgSQL.EntryFacts.execute? w schema
      return (e.result.issue,e.result.fields)
  if issue.code == "cast_type" then
    let some w := PLpgSQL.QueryTypeLimit.certify body | return none
    return ← finish w.report PLpgSQL.QueryTypeLimit.conditions fun _ => do
      let e ← PLpgSQL.QueryTypeLimit.execute? w schema
      return (e.issue,e.fields)
  if issue.code == "function_signature" then
    let some w := PLpgSQL.CalleeSites.inline? body | return none
    return ← finish w.report PLpgSQL.CalleeSites.inlineConditions fun _ => do
      let e ← PLpgSQL.CalleeSites.execute? w schema
      return e.result
  if let some w := PLpgSQL.TemporaryRandom.certify body then
    return ← finish w.report PLpgSQL.TemporaryRandom.conditions fun _ => do
      let e ← PLpgSQL.TemporaryRandom.execute? w schema
      return (e.issue,e.fields)
  if let some w := PLpgSQL.CurrentOwner.certify body then
    return ← finish w.report PLpgSQL.CurrentOwner.conditions fun _ => do
      let e ← PLpgSQL.CurrentOwner.execute? w schema
      return (e.issue,e.fields)
  if let some w := PLpgSQL.InlinePopulation.certify body then
    return ← finish w.report PLpgSQL.InlinePopulation.conditions fun _ => do
      let e ← PLpgSQL.InlinePopulation.execute? w schema
      return (e.issue,e.fields)
  if let some w := PLpgSQL.ServerCommands.certify body then
    return ← finish w.report PLpgSQL.ServerCommands.conditions fun _ => do
      let e ← PLpgSQL.ServerCommands.execute? w schema
      return (e.issue,e.fields)
  return none

private def reportSourceEntry (level : Assurance.Level) (r : Advanced.Routine)
    (schema : String) (reply : AssuranceReply) : IO AssuranceReply := do
  let .ok d := reply.result.getObjVal? "diagnostic" | return reply
  let .ok reason := d.getObjValAs? String "code" | return reply
  let good := if level == .declarative then "valid" else "checked"
  let bad := if level == .declarative then "invalid" else "rejected"
  let profile := some RoutineContract.profileName
  if let some w := PLpgSQL.EntryFacts.certify (.routine r) reason then
    if PLpgSQL.LocalValue.tablesOnly schema then
      return {reply with result := reply.result.setObjVal! "staticContract" w.plan.report}
    if let some e := PLpgSQL.EntryFacts.execute? w schema then
      let conditions := w.plan.conditions
      if let some issue := e.result.issue then
        return ← report level bad none (some issue) (profileName := profile)
          (externalConditions := conditions) (extraFields := e.result.fields)
      return ← report level good (some []) none false (some []) profile conditions
        (extraFields := e.result.fields)
  if PLpgSQL.LocalValue.tablesOnly schema then
    if let some plan := PLpgSQL.ConcreteEntry.requirements? r reason then
      return {reply with result := reply.result.setObjVal! "staticContract" plan}
    if reason == "routine_signature" then
      if let some plan := PLpgSQL.SuppliedResolution.comparisonRequirements? r then
        return {reply with result := reply.result.setObjVal! "staticContract" plan}
  if reason == "routine_signature" then
    if let some cert := PLpgSQL.SuppliedResolution.recordCall? schema r then
      let fields := [("concreteInvocation",cert.report)]
      let conditions := PLpgSQL.SuppliedResolution.recordConditions
      if let some issue := cert.issue then
        return ← report level bad none (some issue) (profileName := profile)
          (externalConditions := conditions) (extraFields := fields)
      return ← report level good (some []) none false (some []) profile conditions (extraFields := fields)
  if reason == "function_signature" then
    if let some cert := PLpgSQL.SuppliedResolution.guardedCall? schema r then
      let fields := [("concreteInvocation",cert.report)]
      if let some issue := cert.issue then
        return ← report level bad none (some issue) (profileName := profile)
          (externalConditions := cert.conditions) (extraFields := fields)
      return ← report level good (some []) none false (some []) profile cert.conditions (extraFields := fields)
  if ["function_signature","plpgsql_expression","nonvolatile_function_body"].contains reason then
    if let some cert := PLpgSQL.SuppliedResolution.absentCall? schema r then
      let fields := [("concreteInvocation",cert.report)]
      let conditions := PLpgSQL.SuppliedResolution.absenceConditions
      if let some issue := cert.issue then
        return ← report level bad none (some issue) (profileName := profile)
          (externalConditions := conditions) (extraFields := fields)
      return ← report level good (some []) none false (some []) profile conditions (extraFields := fields)
  if ["plpgsql_dynamic_sql","plpgsql_setting"].contains reason then
    if let some cert := PLpgSQL.CursorEntry.check? schema r then
      let fields := [("dynamicInvocation",cert.report)]
      if let some issue := cert.issue then
        return ← report level bad none (some issue) (profileName := profile)
          (externalConditions := cert.conditions) (extraFields := fields)
      return ← report level good (some []) none false (some []) profile cert.conditions (extraFields := fields)
  if reason == "cast_type" then
    if let some cert := PLpgSQL.ResolvedLocals.explicit? schema r then
      return ← reportResolvedLocal level cert.result false
  if reason == "plpgsql_local_type" then
    if let some pending := PLpgSQL.ResolvedLocals.pending? schema (.routine r) then
      return {reply with result := reply.result.setObjVal! "staticContract" pending}
    if let some cert := PLpgSQL.ResolvedLocals.invocation? schema r then
      return ← reportResolvedLocal level cert.result false
  if reason == "routine_polymorphic_invocation" then
    if (Lean.Json.parse schema).toOption == some (Lean.Json.mkObj [("tables",.arr #[])]) then
      if let some cert := PLpgSQL.PolymorphicReturn.certify r then
        return ← report level good (profileName := profile)
          (externalConditions := PLpgSQL.PolymorphicReturn.conditions)
          (extraFields := [("polymorphicReturn",cert.report)])
      if let some cert := PLpgSQL.PolymorphicConstruction.certify r then
        return ← report level good (profileName := profile)
          (externalConditions := PLpgSQL.PolymorphicConstruction.conditions)
          (extraFields := [("polymorphicReturn",cert.report)])
    if PLpgSQL.LocalValue.tablesOnly schema then
      if let some cert := PLpgSQL.PolymorphicProjection.certify r then
        let pending := (reply.result.setObjVal! "stage" "plpgsql-body").setObjVal! "staticContract" cert.family.report
        return ← report level good (profileName := profile)
          (externalConditions := cert.conditions)
          (extraFields := [("polymorphicReturn",cert.report),("invocationAssurance",pending)])
    if let some contract := PLpgSQL.PolymorphicEntry.report? r schema then
      return {reply with result := reply.result.setObjVal! "staticContract" contract}
  if reason == "routine_polymorphic_binding" then
    if let some c := PLpgSQL.PolymorphicProjection.vector? r schema then
      let fields := [("vectorConversion",c.report)]
      if c.skipped then
        return ← report level good (profileName := profile)
          (externalConditions := PLpgSQL.PolymorphicProjection.vectorConditions)
          (extraFields := ("routineBodySkipped",toJson true) :: fields)
      return ← report level bad none
        (some ⟨"postgresql.22P02","An ordinary array cannot be assigned to this vector through stock I/O"⟩)
        (profileName := profile) (externalConditions := PLpgSQL.PolymorphicProjection.vectorConditions)
        (extraFields := fields)
  if let some cert := PLpgSQL.ClosedQuery.function? schema r reason then
    return ← reportClosedEntry level cert.result false
  if let some cert := PLpgSQL.SourceEntry.function? r schema reason then
    if let some issue := cert.result.diagnostic then
      return ← report level bad none (some issue) (profileName := profile)
        (externalConditions := cert.result.conditions) (extraFields := cert.result.fields r)
    return ← report level good (some []) none false (some []) profile cert.result.conditions
      (extraFields := cert.result.fields r)
  if let some cert := PLpgSQL.SourceEntry.lookup? r reason then
    if PLpgSQL.LocalValue.tablesOnly schema then
      return {reply with result := reply.result.setObjVal! "staticContract" cert.lookup.report}
    if cert.lookup.bound schema then
      return ← report level bad none (some cert.lookup.issue) (profileName := profile)
        (externalConditions := cert.lookup.conditions)
        (extraFields := [("controlStage","trigger-firing"),("eventTriggerBinding",cert.lookup.report)])
  let some cert := PLpgSQL.SourceEntry.event? r reason | return reply
  if PLpgSQL.LocalValue.tablesOnly schema then
    return {reply with result := reply.result.setObjVal! "staticContract" cert.report}
  let some firing := cert.firing? schema | return reply
  let fields := [("controlStage",toJson "trigger-firing"),("eventTriggerBinding",cert.report)]
  match firing with
  | .matching =>
    report level good (some []) none false (some []) profile PLpgSQL.SourceEntry.eventConditions
      (extraFields := fields)
  | .wrong actual _ _ =>
    report level bad none (some ⟨"postgresql.39P03","The event helper requires a different firing context"⟩)
      (profileName := profile) (externalConditions := PLpgSQL.SourceEntry.eventConditions)
      (extraFields := ("actualEvent",toJson actual.name) :: fields)

private def reportSourceInline (level : Assurance.Level) (outcome : PLpgSQL.SourceEntry.InlineResult) :
    IO AssuranceReply := do
  let profile := some PLpgSQL.profileName
  if let some issue := outcome.diagnostic then
    return ← report level (if level == .declarative then "invalid" else "rejected") none (some issue)
      (profileName := profile) (externalConditions := PLpgSQL.SourceEntry.conditions) (extraFields := outcome.fields)
  report level (if level == .declarative then "valid" else "checked") (some []) none true (some [])
    profile PLpgSQL.SourceEntry.conditions (extraFields := outcome.fields)

private def reportCompositeTransfer (level : Assurance.Level) (definition : Advanced.Routine)
    (catalog : Advanced.Catalog) (schema : String) (reply : AssuranceReply) : IO AssuranceReply := do
  let some plan := PLpgSQL.CompositeTransfer.project? definition | return reply
  let .ok doc := Lean.Json.parse schema | return reply
  if let .ok input := doc.getObjVal? "plpgsqlAggregateInput" then
    let code := (reply.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption
    unless reply.exitCode == 3 && code == some "routine_signature" && catalog.isEmpty do return reply
    let .ok state := input.getObjVal? "state" | return reply
    let .ok types := decodePLCompositeRows (.arr #[state]) | return reply
    let some call := PLpgSQL.AggregateCalls.check? types plan doc | return reply
    let fields := [("aggregateInvocation",call.report)]
    let conditions := PLpgSQL.AggregateCalls.conditions
    let profile := some RoutineContract.profileName
    if let some sqlstate := call.verdict.code then
      return ← report level (if level == .declarative then "invalid" else "rejected") none
        (some ⟨"postgresql." ++ sqlstate,"Arithmetic failed during aggregate execution"⟩)
        (profileName := profile) (externalConditions := conditions) (extraFields := fields)
    return ← report level (if level == .declarative then "valid" else "checked") (some []) none
      false (some []) profile conditions (extraFields := fields)
  if doc == Lean.Json.mkObj [("tables",.arr #[])] && reply.exitCode == 3 then
    let code := (reply.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption
    if code == some "routine_signature" then
      return {reply with result := reply.result.setObjVal! "staticContract" plan.plan.pending}
  unless (doc.getObjVal? "routineInvocationArguments").isOk && reply.exitCode == 0 do return reply
  let .ok (types,_) := decodePLRowContext schema | return reply
  let profile := some RoutineContract.profileName
  let errorCode {α : Type} (result : Except String α) : Option String :=
    match result with | .error e => some e | .ok _ => none
  let (value,code,conditions) ←
    if let some call := PLpgSQL.CompositeTransfer.bind? (catalog ++ types) definition plan doc then
      pure (call.report,errorCode call.outcome,PLpgSQL.CompositeTransfer.conditions)
    else if let some call := PLpgSQL.CompositeNumeric.bind? (catalog ++ types) definition plan doc then
      pure (call.report,errorCode call.outcome,PLpgSQL.CompositeNumeric.conditions)
    else
      return ← report level "unsupported" none
        (some ⟨"plpgsql_composite_input","Composite invocation requires matching fields and typed inputs"⟩)
        (profileName := profile)
  let fields := [("compositeInvocation",value)]
  if let some state := code then
    return ← report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql." ++ state,"Composite arithmetic failed during this invocation"⟩)
      (profileName := profile) (externalConditions := conditions) (extraFields := fields)
  return ← report level (if level == .declarative then "valid" else "checked") (some []) none
    false (some []) profile conditions (extraFields := fields)

private def reportForeachEntry (level : Assurance.Level) (definition : Advanced.Routine)
    (schema : String) (reply : AssuranceReply) : IO AssuranceReply := do
    if let some w := PLpgSQL.ForeachEntry.certify definition then
      if let .ok doc := Lean.Json.parse schema then
        let code := (reply.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption
        let unbound := doc == Lean.Json.mkObj [("tables",.arr #[])] && reply.exitCode == 3 &&
          code == some "routine_plpgsql_arguments"
        -- An array type alone carries no rank or nullness. Preserve more
        -- specific inputs and the concrete value decoder below.
        let typedArray := Id.run do
          let .ok raw := doc.getObjVal? "routineInvocationTypes" | return false
          unless doc == Lean.Json.mkObj [("tables",.arr #[]),("routineInvocationTypes",raw)] do
            return false
          let .ok (some [.array _],none) := decodeRoutineInvocation schema | return false
          return reply.exitCode == 0 || (reply.exitCode == 3 && code.any
            (["plpgsql_foreach_assignment","plpgsql_foreach_record","plpgsql_foreach_rows"].contains ·))
        if unbound || typedArray then
          if let some rejection := w.rejection? then
            return ← report level (if level == .declarative then "invalid" else "rejected") none
              (some ⟨"plpgsql_foreach_rejection","Every array argument fails before the first FOREACH iteration"⟩)
              (profileName := some RoutineContract.profileName)
              (externalConditions := PLpgSQL.ForeachEntry.rejectionConditions)
              (extraFields := [("foreachRejection",rejection.report)])
        if unbound then
          return {reply with result := reply.result.setObjVal! "staticContract" w.plan.openReport}
        if (doc.getObjVal? "plpgsqlForeachArray").isOk &&
            (reply.exitCode == 0 || reply.exitCode == 3) then
          let profileName := some RoutineContract.profileName
          let some e := (decodePLArrayInvocation schema).toOption >>= PLpgSQL.ForeachEntry.execute? w doc
            | return ← report level "unsupported" none
                (some ⟨"plpgsql_foreach_value","The supplied array needs matching bounds, element types and cells"⟩)
                (profileName := profileName)
          let fields := [("foreachInvocation",e.report)]
          if let some state := e.trace.error then
            return ← report level (if level == .declarative then "invalid" else "rejected") none
              (some ⟨"postgresql." ++ state,"The supplied FOREACH stops at its first array or target error"⟩)
              (profileName := profileName) (externalConditions := PLpgSQL.ForeachEntry.conditions)
              (extraFields := fields)
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none
            false (some []) profileName PLpgSQL.ForeachEntry.conditions (extraFields := fields)
    return reply

private def reportRowVariable (level : Assurance.Level) (definition : Advanced.Routine)
    (schema : String) (reply : AssuranceReply) : IO AssuranceReply := do
  let code := (reply.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption
  unless code == some "plpgsql_row_type" do return reply
  let .ok doc := Lean.Json.parse schema | return reply
  let profile := some RoutineContract.profileName
  let finish (name : String) (data : Lean.Json) (assumptions : List String)
      (issue : Option SelectContract.Diagnostic) := do
    if let some d := issue then
      return ← report level (if level == .declarative then "invalid" else "rejected") none
        (some d) (profileName := profile) (externalConditions := assumptions) (extraFields := [(name,data)])
    return ← report level (if level == .declarative then "valid" else "checked") (some []) none
      false (some []) profile assumptions (extraFields := [(name,data)])
  if let some w := PLpgSQL.RowDynamic.certify definition then
    if PLpgSQL.LocalValue.tablesOnly schema then
      return {reply with result := reply.result.setObjVal! "staticContract" w.report}
    if let some e := PLpgSQL.RowDynamic.check? w doc then
      return ← finish "executeInto" e.report PLpgSQL.RowDynamic.conditions e.issue
  if let some w := PLpgSQL.RowArray.certify definition then
    if PLpgSQL.LocalValue.tablesOnly schema then
      return {reply with result := reply.result.setObjVal! "staticContract" w.report}
    if let some e := PLpgSQL.RowArray.check? w doc then
      return ← finish "recordArray" e.report PLpgSQL.RowArray.conditions e.issue
  return reply

private def reportScalarCall (level : Assurance.Level) (definition : Advanced.Routine)
    (schema : String) (reply : AssuranceReply) : IO AssuranceReply := do
  let code := (reply.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption
  unless code == some "routine_signature" do return reply
  let some plan := PLpgSQL.ScalarCalls.project? definition | return reply
  let .ok doc := Lean.Json.parse schema | return reply
  if doc == Lean.Json.mkObj [("tables",.arr #[])] then
    return {reply with result := reply.result.setObjVal! "staticContract" plan.pending}
  unless (doc.getObjVal? "plpgsqlScalarInput").isOk do return reply
  let profile := some RoutineContract.profileName
  if let some proof := PLpgSQL.ScalarPlanning.check? plan doc then
    return ← report level (if level == .declarative then "valid" else "checked") (some []) none
      false (some []) profile PLpgSQL.ScalarPlanning.conditions (extraFields := [("scalarPlanning",proof.report)])
  if let some call := PLpgSQL.ScalarHelper.check? plan doc then
    return ← report level (if level == .declarative then "valid" else "checked") (some []) none
      false (some []) profile PLpgSQL.ScalarHelper.conditions (extraFields := [("scalarInvocation",call.report)])
  let some call := PLpgSQL.ScalarCalls.check? plan doc
    | return ← report level "unsupported" none
        (some ⟨"plpgsql_scalar_input","Expected a matching scalar type, evaluated arguments and a matching helper definition or observed result when needed"⟩)
        (profileName := profile)
  return ← report level (if level == .declarative then "valid" else "checked") (some []) none
    false (some []) profile PLpgSQL.ScalarCalls.conditions (extraFields := [("scalarInvocation",call.report)])

private def reportPackedArguments (level : Assurance.Level) (profile : SelectContract.Profile)
    (catalog : Advanced.Catalog) (schema : String) (transaction : Option String) (hasParams : Bool)
    (r : Advanced.Routine) (fuel : Nat) (source : String) (supplied : Bool) : IO AssuranceReply := do
  -- A null type slot denotes an untyped SQL NULL before coercion. Infer
  -- argument types first, then invoke the ordinary body checker.
  if supplied && transaction.isNone && !hasParams && profile == .basicV37 &&
      catalog.isEmpty && fuel == 1024 && RoutineContract.hasPolySignature r then
    if let .ok doc := Lean.Json.parse schema then
      if let some decision := RoutineContract.UnknownArguments.decide? r doc then
        if ((RoutineContract.PolymorphicObligation.certify? source (.routine r)).isSome ||
            (PLpgSQL.PolymorphicEntry.certify r).isSome) && (decodePLRowContext schema).isOk then
          let key := match decision with
            | .rejected raw .. => if raw.any Option.isNone then "polymorphicNulls" else "polymorphicBinding"
            | .missingArray a .. | .nonarray a .. => if a.raw.any Option.isNone then "polymorphicNulls" else "polymorphicBinding"
            | _ => "polymorphicNulls"
          match decision with
          | .rejected .. | .noEnum _ | .missingArray .. | .nonarray .. | .failure .. =>
            let diagnostic : SelectContract.Diagnostic := match decision with
              | .rejected .. => ⟨"postgresql.42883","No matching polymorphic argument types for this candidate"⟩
              | .noEnum _ => ⟨"postgresql.42883","Unknown input cannot identify an enum for this candidate"⟩
              | .nonarray .. => ⟨"postgresql.42804","The polymorphic result requires a non-array type"⟩
              | .missingArray .. => ⟨"postgresql.42704","No catalog array type has this array as its element"⟩
              | _ => ⟨"postgresql.42804","Unknown inputs cannot determine the polymorphic type"⟩
            return ← report level (if level == .declarative then "invalid" else "rejected") none
              (some diagnostic) (profileName := some RoutineContract.profileName)
              (externalConditions := RoutineContract.UnknownArguments.conditions)
              (extraFields := [(key,decision.report)])
          | .resolved assignment types _ _ _ =>
            let resolved := doc.setObjVal! "routineInvocationTypes"
              (toJson (types.map RoutineContract.UnknownArguments.label))
            let out ← reportBuiltinRoutine level profile catalog resolved.compress transaction hasParams r fuel
            -- A reached STRICT scalar call with an untyped NULL never
            -- enters the SQL body. Keep the analysis of a non-null call
            -- separate from the actual invocation outcome.
            if out.exitCode != 0 && (RoutineContract.UnknownArguments.skips? assignment).isSome then
              let .ok diag := out.result.getObjVal? "diagnostic" | return out
              let code := (diag.getObjValAs? String "code").toOption
              if code.any (["postgresql.42883","postgresql.42725","operator_signature"].contains ·) then
                let conditions := "The resolved scalar function is STRICT and a supplied argument is SQL NULL." ::
                  RoutineContract.UnknownArguments.conditions
                return ← report level (if level == .declarative then "valid" else "checked") (some []) none
                  false (some []) (some RoutineContract.profileName) conditions
                  (extraFields := [(key,decision.report),("routineBodySkipped",toJson true),
                    ("strictOnNullInput",toJson true),("nonNullBodyDiagnostic",diag)])
            return {out with result := out.result.setObjVal! key decision.report}
      if let .ok (some [t],none) := decodeRoutineInvocation schema then
        let args := (doc.getObjVal? "routineInvocationTypes").toOption.getD .null
        if doc == Lean.Json.mkObj [("tables",.arr #[]),("routineInvocationTypes",args)] then
          if let some _ := PLpgSQL.PolymorphicOperator.refute? r t then
            let out ← reportBuiltinRoutine level profile catalog schema transaction hasParams r fuel
            let code := out.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")
            unless code.toOption == some "operator_signature" do return out
            return ← report level (if level == .declarative then "invalid" else "rejected") none
              (some ⟨"postgresql.42883","No addition operator for this argument and an integer offset"⟩)
              (profileName := some RoutineContract.profileName)
              (externalConditions := RoutineContract.UnknownArguments.conditions)
              (extraFields := [("controlStage",toJson "body-operator")])
  reportBuiltinRoutine level profile catalog schema transaction hasParams r fuel

private def reportRoutineArguments (level : Assurance.Level) (profile : SelectContract.Profile)
    (catalog : Advanced.Catalog) (schema : String) (transaction : Option String) (hasParams : Bool)
    (r : Advanced.Routine) (fuel : Nat) (source : String) (supplied : Bool) : IO AssuranceReply := do
  if supplied && transaction.isNone && !hasParams && fuel == 1024 && r.body.sql?.isSome &&
      RoutineContract.hasPolySignature r && profile.tableFunctions.isEmpty && profile.closedTableFunctions.isEmpty then
    if let .ok doc := Lean.Json.parse schema then
      if let .ok sql := doc.getObjValAs? String "routineNamedCall" then
        if (doc.getObjVal? "routineInvocationTypes").isOk then
          return ← report level "unsupported" none
            (some ⟨"routine_named_call","Supply either a caller query or an invocation vector"⟩)
            (profileName := some RoutineContract.profileName)
        if let .ok tables := doc.getObjVal? "tables" then
          if ordinaryTablesOnly (Lean.Json.mkObj [("tables",tables)]).compress then
            if (doc.getObjVal? "aggregateDefinition").isOk then
              if let some c := RoutineContract.PolymorphicAggregateCalls.context? profile catalog r doc sql then
                let some _ := RoutineContract.NamedArguments.sqlSource? source r |
                  return ← report level "unsupported" none
                    (some ⟨"routine_named_call","An installed quoted SQL function is required"⟩)
                    (profileName := some RoutineContract.profileName)
                return ← report level (if level == .declarative then "valid" else "checked") (some []) none
                  false (some []) (some RoutineContract.profileName)
                  RoutineContract.PolymorphicAggregateCalls.conditions
                  (extraFields := [("sqlAggregate",c.invocation.report)])
            if let some c := RoutineContract.HelperCalls.check? profile catalog r doc sql then
              let some _ := RoutineContract.NamedArguments.sqlSource? source r |
                return ← report level "unsupported" none
                  (some ⟨"routine_named_call","An installed quoted SQL function is required"⟩)
                  (profileName := some RoutineContract.profileName)
              let conditions := RoutineContract.HelperCalls.conditions
              let fields := [("helperCall",c.report)]
              if let some code := c.decision.issue then
                return ← report level (if level == .declarative then "invalid" else "rejected") none
                  (some ⟨"postgresql." ++ code,"Nested function call failed static analysis"⟩)
                  (profileName := some RoutineContract.profileName)
                  (externalConditions := conditions) (extraFields := fields)
              return ← report level (if level == .declarative then "valid" else "checked") (some []) none
                false (some []) (some RoutineContract.profileName) conditions (extraFields := fields)
            if let some c := RoutineContract.TableCalls.check? profile catalog r doc sql then
              let some _ := RoutineContract.NamedArguments.sqlSource? source r |
                return ← report level "unsupported" none
                  (some ⟨"routine_named_call","An installed quoted SQL function is required"⟩)
                  (profileName := some RoutineContract.profileName)
              let conditions := RoutineContract.TableCalls.conditions
              let fields := [("tableCall",c.report)]
              if let some code := c.decision.issue then
                return ← report level (if level == .declarative then "invalid" else "rejected") none
                  (some ⟨"postgresql." ++ code,"The table-backed SQL invocation failed static analysis"⟩)
                  (profileName := some RoutineContract.profileName)
                  (externalConditions := conditions) (extraFields := fields)
              return ← report level (if level == .declarative then "valid" else "checked") (some []) none
                false (some []) (some RoutineContract.profileName) conditions (extraFields := fields)
            if sql.toLower.contains "view" then
              if let some c := RoutineContract.PolymorphicViewCalls.check? profile catalog r doc sql then
                let some _ := RoutineContract.NamedArguments.sqlSource? source r |
                  return ← report level "unsupported" none
                    (some ⟨"routine_named_call","An installed quoted SQL function is required"⟩)
                    (profileName := some RoutineContract.profileName)
                let conditions := RoutineContract.PolymorphicViewCalls.conditions
                let fields := [("polymorphicView",c.report)]
                if let some code := c.decision.issue then
                  return ← report level (if level == .declarative then "invalid" else "rejected") none
                    (some ⟨"postgresql." ++ code,"CREATE VIEW over a SQL invocation failed static analysis"⟩)
                    (profileName := some RoutineContract.profileName)
                    (externalConditions := conditions) (extraFields := fields)
                return ← report level (if level == .declarative then "valid" else "checked") (some []) none
                  false (some []) (some RoutineContract.profileName) conditions (extraFields := fields)
  if supplied && transaction.isNone && !hasParams && profile == .basicV37 &&
      catalog.isEmpty && fuel == 1024 && RoutineContract.hasPolySignature r then
    if let .ok doc := Lean.Json.parse schema then
      if let .ok caller := doc.getObjVal? "routineNamedCall" then
        let pending := report level "unsupported" none
          (some ⟨"routine_named_call","Expected a supported SELECT or CALL on this installed routine"⟩)
          (profileName := some RoutineContract.profileName)
        unless (RoutineContract.NamedArguments.sqlSource? source r).isSome ||
            (PLpgSQL.PolymorphicEntry.certify r).isSome do return ← pending
        let .ok sql := caller.getStr? | return ← pending
        if sql.toLower.contains "explain" then
          if let some c := RoutineContract.PolymorphicExplain.check? r doc sql then
            let fields := c.fields contractColumnJson
            if let some issue := c.result.issue then
              return ← report level (if level == .declarative then "invalid" else "rejected") none
                (some issue) (profileName := some RoutineContract.profileName)
                (externalConditions := c.conditions) (extraFields := fields)
            return ← report level (if level == .declarative then "valid" else "checked") (some []) none
              false (some []) (some RoutineContract.profileName) c.conditions (extraFields := fields)
        if (doc.getObjVal? "routineRangeType").isOk then
          if let some c := RoutineContract.NumericRangeCalls.check? r doc sql then
            let conditions := RoutineContract.NumericRangeCalls.conditions
            let fields := [("numericRangeCall",c.report)]
            if let some failure := c.decision.issue then
              return ← report level (if level == .declarative then "invalid" else "rejected") none
                (some ⟨"postgresql." ++ failure.code,"The numeric range call failed argument or constructor checks"⟩)
                (profileName := some RoutineContract.profileName)
                (externalConditions := conditions) (extraFields := fields)
            return ← report level (if level == .declarative then "valid" else "checked") (some []) none
              false (some []) (some RoutineContract.profileName) conditions (extraFields := fields)
          let some c := RoutineContract.NamedRangeCalls.check? r doc sql | return ← pending
          let conditions := RoutineContract.NamedRangeCalls.conditions
          let fields := [("namedRangeCall",c.report)]
          if let some failure := c.decision.issue then
            return ← report level (if level == .declarative then "invalid" else "rejected") none
              (some ⟨"postgresql." ++ failure.code,"The range constructor or SQL result failed its type check"⟩)
              (profileName := some RoutineContract.profileName)
              (externalConditions := conditions) (extraFields := fields)
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none
            false (some []) (some RoutineContract.profileName) conditions (extraFields := fields)
        if let some c := RoutineContract.StockCall.check? r doc sql then
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none
            false (some []) (some RoutineContract.profileName) RoutineContract.StockCall.conditions
            (extraFields := [("stockCall",c.report)])
        let some selection := RoutineContract.ConcreteInvocation.select? r doc sql | do
          let some batch := RoutineContract.TargetList.check? r doc sql | return ← pending
          let fields := [("targetList",batch.report)]
          if let some issue := batch.issue then
            return ← report level (if level == .declarative then "invalid" else "rejected") none
              (some issue) (profileName := some RoutineContract.profileName)
              (externalConditions := batch.conditions) (extraFields := fields)
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none
            false (some []) (some RoutineContract.profileName) batch.conditions (extraFields := fields)
        if let some absent := RoutineContract.InputCalls.missing? selection.base then
          return ← report level (if level == .declarative then "invalid" else "rejected") none
            (some ⟨"postgresql.42883","The nested routine is absent from the complete search path"⟩)
            (profileName := some RoutineContract.profileName) (externalConditions := selection.conditions)
            (extraFields := selection.fields ++ [("namedCall",absent.report)])
        let request := selection.base.request
        let uniform := request.uniform?
        let mixed := if uniform.isNone then RoutineContract.NamedArguments.MixedValues.check? request else none
        let some parsed := uniform <|> mixed.map (fun b => .ok b.selected.call) | return ← pending
        if let .error e := parsed then
          return ← report level (if level == .declarative then "invalid" else "rejected") none
            (some ⟨"postgresql." ++ e.failure.state,"Could not type the VALUES source or resolve a routine argument"⟩)
            (profileName := some RoutineContract.profileName)
            (externalConditions := selection.conditions ++
              ["Arguments are resolved in a single derived VALUES relation before routine lookup."])
            (extraFields := selection.fields ++ [("namedCall",e.failure.report)])
        let .ok call := parsed | return ← pending
        let some inputs := RoutineContract.InputCalls.evaluate? selection.base call | return ← pending
        let decision := inputs.decision
        let conditions := if call.cmd.variadic ||
            (RoutineContract.NamedArguments.expanding call && call.cmd.namedArguments.isEmpty) then
          RoutineContract.NamedArguments.variadicConditions else RoutineContract.NamedArguments.conditions
        if let some late := PLpgSQL.TargetCall.late? decision then
          if late.action == .enterBody then
            return ← report level (if level == .declarative then "invalid" else "rejected") none
              (some ⟨"postgresql.42704","No array type for the element of an OUT field"⟩)
              (profileName := some RoutineContract.profileName)
              (externalConditions := conditions) (extraFields := late.fields)
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none
            false (some []) (some RoutineContract.profileName) conditions
            (extraFields := [("routineBodySkipped",toJson true),("strictOnNullInput",toJson true)] ++ late.fields)
        let conditions := selection.conditions ++ conditions
        let conditions := if mixed.isSome then
          conditions ++ RoutineContract.NamedArguments.MixedValues.conditions else conditions
        let fields := selection.fields ++ inputs.fields
        if let some code := inputs.error? then
          let failed := Lean.Json.mkObj [("stage",toJson "input-conversion"),("sqlstate",toJson code)]
          return ← report level (if level == .declarative then "invalid" else "rejected") none
            (some ⟨"postgresql." ++ code,"A string argument failed conversion to the selected parameter type"⟩)
            (profileName := some RoutineContract.profileName) (externalConditions := conditions)
            (extraFields := fields ++ [("namedCall",failed)])
        let fields := fields ++ [("namedCall",match mixed with
          | some b => b.report
          | none => decision.report)]
        if let some issue := decision.issue then
          return ← report level (if level == .declarative then "invalid" else "rejected") none
            (some issue) (profileName := some RoutineContract.profileName)
            (externalConditions := conditions) (extraFields := fields)
        let some (types,flags) := decision.inputs | return ← pending
        let procedure := RoutineContract.ProcedureSlots.certify? decision
        if r.result == .procedure && call.cmd.namedArguments.isEmpty && procedure.isNone then
          return ← pending
        let fields := fields ++ procedure.toList.map fun c => ("procedureCall",c.report)
        let target := RoutineContract.TargetCall.certify? decision
        if target.isNone && (RoutineContract.NamedArguments.ordinaryTarget? r call.tree).isSome then
          return ← pending
        let fields := fields ++ target.toList.map fun c => ("selectedCall",c.report)
        let plTarget := target.bind fun t => (PLpgSQL.TargetCall.assess? t).map (·.report)
        if (r.body matches .plpgsql _) && target.isSome && plTarget.isNone then return ← pending
        let fields := fields ++ plTarget.toList.map fun evidence => ("plpgsqlTarget",evidence)
        let ranged := RoutineContract.DeclaredRange.certify? decision
        if ranged.isNone && (RoutineContract.NamedArguments.declaredRange? r call.tree).isSome then
          return ← pending
        let record := RoutineContract.RecordCall.certify? decision
        if record.isNone && (RoutineContract.NamedArguments.recordRange? r call.tree).isSome then
          return ← pending
        let visible := (ranged.bind fun c => RoutineContract.RangeProjection.visible? c.2) <|>
          record.bind RoutineContract.RangeProjection.recordVisible?
        let aggregateQuery := (RoutineContract.RangeAggregates.request? call.tree).isSome
        let aggregate := RoutineContract.RangeAggregates.check? call.tree visible
        if aggregateQuery && visible.isSome && aggregate.isNone then return ← pending
        let fields := fields ++ aggregate.toList.map fun a => ("rangeAggregate",a.report)
        let conditions := if aggregate.isSome then
          conditions ++ RoutineContract.RangeAggregates.conditions else conditions
        if let some issue := aggregate.bind (·.issue) then
          return ← report level (if level == .declarative then "invalid" else "rejected") none
            (some issue) (profileName := some RoutineContract.profileName)
            (externalConditions := conditions) (extraFields := fields)
        let projection := if aggregateQuery then none else
          RoutineContract.RangeProjection.project? call.tree visible
        if !aggregateQuery && projection.isNone && visible.isSome &&
            (RoutineContract.RangeProjection.targets? call.tree).isSome then return ← pending
        -- WHERE resolves in the range namespace once all targets have
        -- expressions. Its errors precede the target count limit.
        let qualifier := projection.bind RoutineContract.RangeFilters.check?
        let projected := projection.any fun p => p.result matches .bound ..
        if projected && (RoutineContract.RangeFilters.condition? call.tree).isSome &&
            qualifier.isNone then return ← pending
        let failedWhere := qualifier.bind (·.issue)
        -- Grouped queries resolve HAVING, ORDER BY, GROUP BY and DISTINCT ON
        -- together. All keys share the same visible and hidden targets.
        let grouped := (RoutineContract.RangeGrouping.written? call.tree).isSome
        let grouping := if failedWhere.isNone && grouped then
          projection.bind RoutineContract.RangeGrouping.check? else none
        if projected && failedWhere.isNone && grouped && grouping.isNone then return ← pending
        let ordering := if failedWhere.isNone && !grouped then
          projection.bind RoutineContract.RangeOrder.check? else none
        let distinctOn := if failedWhere.isNone && !grouped then
          projection.bind RoutineContract.RangeDistinctOn.check? else none
        if projected && failedWhere.isNone && !grouped &&
            (RoutineContract.RangeOrder.needed call.tree || !(RoutineContract.RangeOrder.distinctKeys call.tree).isEmpty) &&
            ordering.isNone && distinctOn.isNone then return ← pending
        -- Binding OFFSET and LIMIT precedes checking ungrouped variables
        -- and the final width of the target list.
        let sortIssue := ordering.bind (·.issue) <|> distinctOn.bind (·.issue) <|> grouping.bind (·.issue)
        let lateSort := sortIssue.any (·.code == "postgresql.54011") || grouping.any (·.late)
        let canBind := projected && failedWhere.isNone && (sortIssue.isNone || lateSort)
        let page := if canBind then projection.bind RoutineContract.RangePagination.check? else none
        if canBind && RoutineContract.RangePagination.needed call.tree && page.isNone then return ← pending
        let badBound := page.any (·.binding)
        let pageIssue := page.bind (·.issue)
        let conditions := if ordering.isSome || distinctOn.isSome then
          conditions ++ RoutineContract.RangeOrder.conditions else conditions
        let conditions := if grouping.isSome then
          conditions ++ RoutineContract.RangeGrouping.conditions else conditions
        let fields := fields ++ (projection.toList.filter fun p =>
          (failedWhere.isNone && sortIssue.isNone && !badBound) || p.issue.isNone).map fun p => ("rangeProjection",p.report)
        let fields := fields ++ qualifier.toList.map fun f => ("rangeFilter",f.report r)
        let fields := if badBound && lateSort then fields else
          fields ++ ordering.toList.map (fun o => ("rangeOrder",o.report)) ++
            distinctOn.toList.map (fun d => ("rangeDistinctOn",d.report)) ++
            grouping.toList.map (fun g => ("rangeGrouping",g.report))
        let suppressPage := lateSort || (projected && (projection.bind (·.issue)).isSome)
        let fields := if suppressPage && !badBound then fields else
          fields ++ page.toList.map fun p => ("rangePagination",p.report r)
        let reject := fun issue => report level (if level == .declarative then "invalid" else "rejected") none
          (some issue) (profileName := some RoutineContract.profileName)
          (externalConditions := conditions) (extraFields := fields)
        if let some issue := failedWhere <|> (if badBound then pageIssue else none) <|>
            sortIssue <|> projection.bind (·.issue) then return ← reject issue
        -- Inlining and immutable evaluation can occur before execution.
        -- Defer conflicting body and bound failures in that case.
        if let some issue := pageIssue then
          if RoutineContract.RangePagination.canPrune r then return ← reject issue
        if qualifier.any (fun f => f.action r == .skip) || page.any (fun p => p.result.skip r) then
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none
            false (some []) (some RoutineContract.profileName) conditions
            (extraFields := [("routineBodySkipped",toJson true)] ++ fields)
        let uncertain := qualifier.any (fun f => f.action r == .conditional) ||
          grouping.any (·.conditional) || pageIssue.isSome || page.any (·.result.zero)
        let fields := fields ++ ranged.toList.map fun c => ("declaredRange",c.2.report)
        if let some issue := ranged.bind (·.2.issue) then
          if uncertain then return ← pending
          return ← report level (if level == .declarative then "invalid" else "rejected") none
            (some issue) (profileName := some RoutineContract.profileName)
            (externalConditions := conditions) (extraFields := fields)
        let fields := fields ++ record.toList.map fun c => ("recordCall",c.report contractColumnJson)
        if let some issue := record.bind (·.issue) then
          return ← report level (if level == .declarative then "invalid" else "rejected") none
            (some issue) (profileName := some RoutineContract.profileName)
            (externalConditions := conditions) (extraFields := fields)
        if r.result != .procedure then
          let some action := RoutineContract.nullInputAction? r flags | return ← pending
          unless action matches .enterBody do
            if let some issue := pageIssue then return ← reject issue
            let some plan := RoutineContract.NamedArguments.strictPlan? call | return ← pending
            if plan then
              let invocation := Lean.Json.mkObj [("tables",.arr #[]),
                ("routineInvocationTypes",toJson (types.map RoutineContract.UnknownArguments.label))]
              let analysis ← reportPackedArguments level profile catalog invocation.compress transaction hasParams r fuel source supplied
              if analysis.exitCode != 0 then
                let .ok diag := analysis.result.getObjVal? "diagnostic" | return ← pending
                let .ok code := diag.getObjValAs? String "code" | return ← pending
                unless code == "postgresql.42883" do return ← pending
                return ← report level (if level == .declarative then "invalid" else "rejected") none
                  (some ⟨code,"Scalar inlining analysis cannot resolve the SQL body operator"⟩)
                  (profileName := some RoutineContract.profileName)
                  (externalConditions := conditions ++ ["The stock planner inspects an installed SQL scalar function over multiple VALUES rows."])
                  (extraFields := ("routineBodyPlanning",toJson true) :: fields)
            return ← report level (if level == .declarative then "valid" else "checked") (some []) none
              false (some []) (some RoutineContract.profileName) conditions
              (extraFields := [("routineBodySkipped",toJson true),("strictOnNullInput",toJson true)] ++ fields)
        if let some checked := record then
          if let some bad := RoutineContract.InputCalls.mismatch? decision checked then
            if uncertain then return ← pending
            return ← report level (if level == .declarative then "invalid" else "rejected") none
              (some ⟨"postgresql.42P13","A numeric result cannot be assigned to the caller's point field"⟩)
              (profileName := some RoutineContract.profileName) (externalConditions := conditions)
              (extraFields := ("recordMismatch",bad.report) :: fields)
        let columns := record.bind (·.columns)
        if RoutineContract.anonymousSqlRecord r && columns.isNone then
          let some inferred := RoutineContract.RecordCall.infer? decision | return ← pending
          let result := Lean.Json.mkObj [("inferredTypes",toJson
            (inferred.columns.map fun c => RoutineContract.UnknownArguments.label c.type.base.unmodified))]
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none
            false (some []) (some RoutineContract.profileName)
            (conditions ++ ["An anonymous SQL record in a single SELECT target takes its field types from the specialized projected row. Changes in data, privileges and execution errors remain external."])
            (extraFields := ("recordCall",result) :: fields)
        let normalized := Lean.Json.mkObj ([("tables",.arr #[]),
          ("routineInvocationTypes",toJson (types.map RoutineContract.UnknownArguments.label))] ++
          columns.toList.map fun cs => ("plpgsqlExpectedRecord",toJson (cs.map contractColumnJson)))
        -- The body checker must see the exact descriptor derived from
        -- the AST, without the range alias list or WITH ORDINALITY.
        if columns.isSome then
          let .ok ([],decoded) := decodePLRowContext normalized.compress | return ← pending
          unless decoded == columns do return ← pending
        let out ← reportPackedArguments level profile catalog normalized.compress transaction hasParams r fuel source supplied
        -- A compound qualification can avoid execution. A body failure
        -- is decisive only with an established demand for this range.
        if uncertain && out.exitCode != 0 then return ← pending
        if let some issue := pageIssue then return ← reject issue
        let prior := (out.result.getObjValAs? (List String) "externalConditions").toOption.getD []
        let result := fields.foldl (fun v p => v.setObjVal! p.1 p.2) out.result
        return {out with result := result.setObjVal! "externalConditions" (toJson (conditions ++ prior))}
      if (doc.getObjVal? "routineInvocationNulls").isOk &&
          (RoutineContract.PolymorphicObligation.certify? source (.routine r)).isSome then
        if let some skip := RoutineContract.PositionalArguments.typedSkip? r doc then
          have _ := skip.skipped
          let out ← reportPackedArguments level profile catalog schema transaction hasParams r fuel source supplied
          if out.exitCode == 0 then
            return {out with result := out.result.setObjVal! "routineBodySkipped" (toJson true)}
          let .ok diag := out.result.getObjVal? "diagnostic" | return out
          let code := (diag.getObjValAs? String "code").toOption
          if code.any (["postgresql.42883","postgresql.42725","operator_signature"].contains ·) then
            let conditions := "A typed argument is NULL after evaluation. The scalar function is STRICT." ::
              RoutineContract.UnknownArguments.conditions
            return ← report level (if level == .declarative then "valid" else "checked") (some []) none
              false (some []) (some RoutineContract.profileName) conditions
              (extraFields := [("routineBodySkipped",toJson true),("strictOnNullInput",toJson true),
                ("nonNullBodyDiagnostic",diag)])
          return out
      if (doc.getObjVal? "routinePositionalTypes").isOk then
        let pending := report level "unsupported" none
          (some ⟨"routine_positional_call","Expected ordinary SQL arguments and an installed polymorphic declaration"⟩)
          (profileName := some RoutineContract.profileName)
        let some _ := RoutineContract.PolymorphicObligation.certify? source (.routine r) | return ← pending
        let record := (doc.getObjVal? "plpgsqlExpectedRecord").toOption
        if record.isSome && (!RoutineContract.anonymousSqlRecord r || !(decodePLRowContext schema).isOk) then
          return ← pending
        let some raw := RoutineContract.PositionalArguments.decode? doc | return ← pending
        let some decision := RoutineContract.PositionalArguments.decide? r raw | return ← pending
        let conditions := RoutineContract.PositionalArguments.conditions
        if let some issue := decision.issue then
          return ← report level (if level == .declarative then "invalid" else "rejected") none
            (some issue) (profileName := some RoutineContract.profileName)
            (externalConditions := conditions) (extraFields := [("positionalCall",decision.report)])
        let some ts := decision.inputs | return ← pending
        let normalized := Lean.Json.mkObj ([("tables",.arr #[]),
          ("routineInvocationTypes",RoutineContract.PositionalArguments.labels ts)] ++
          record.toList.map (fun cols => ("plpgsqlExpectedRecord",cols)))
        let out ← reportPackedArguments level profile catalog normalized.compress transaction hasParams r fuel source supplied
        let prior := (out.result.getObjValAs? (List String) "externalConditions").toOption.getD []
        let result := out.result.setObjVal! "positionalCall" decision.report
        return {out with result := result.setObjVal! "externalConditions" (toJson (conditions ++ prior))}
  reportPackedArguments level profile catalog schema transaction hasParams r fuel source supplied

/-- A body judgment can require relations that SPI resolves on first execution.
Preserve the direct assurance profile and report CREATE separately in scripts. -/
private def reportUnregisteredRoutine (script : Bool) (source : String) (level : Assurance.Level) (profile : SelectContract.Profile)
    (catalog : Advanced.Catalog) (schema : String) (transaction : Option String) (hasParams : Bool)
    (definition : Advanced.Routine) (fuel : Nat) (supplied : Bool := false)
    (creationFailure : Option AssuranceReply := none) : IO AssuranceReply := do
  let reply ← reportRoutineArguments level profile catalog schema transaction hasParams definition fuel source supplied
  let reply ← if supplied && reply.exitCode == 3 && transaction.isNone && !hasParams &&
      fuel == 1024 && profile == .basicV37 && PLpgSQL.LocalValue.tablesOnly schema then do
    let .ok d := reply.result.getObjVal? "diagnostic" | pure reply
    let .ok "routine_plpgsql_fallthrough" := d.getObjValAs? String "code" | pure reply
    let some cert := PLpgSQL.TriggerFallthrough.certify definition | pure reply
    report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql.2F005","Every trigger entry reaches the end without RETURN"⟩)
      (profileName := some RoutineContract.profileName)
      (externalConditions := PLpgSQL.TriggerFallthrough.conditions)
      (extraFields := [("triggerFallthrough",cert.report)])
    else pure reply
  let reply ← if supplied && catalog.isEmpty && reply.exitCode == 3 && transaction.isNone &&
      !hasParams && fuel == 1024 && profile == .basicV37 && PLpgSQL.LocalValue.tablesOnly schema then do
    let .ok d := reply.result.getObjVal? "diagnostic" | pure reply
    let .ok reason := d.getObjValAs? String "code" | pure reply
    let some claim := PLpgSQL.TriggerPrograms.pending? definition reason | pure reply
    pure {reply with result := reply.result.setObjVal! "staticContract" claim}
    else pure reply
  unless definition.body matches .plpgsql _ do return reply
  let reply ← if supplied && transaction.isNone && !hasParams && fuel == 1024 && profile == .basicV37 then
    reportCompositeTransfer level definition catalog schema reply
    else pure reply
  let reply ← if supplied && catalog.isEmpty && transaction.isNone && !hasParams &&
      fuel == 1024 && profile == .basicV37 then
    reportForeachEntry level definition schema reply
    else pure reply
  let reply ← if supplied && catalog.isEmpty && reply.exitCode == 0 && transaction.isNone &&
      !hasParams && fuel == 1024 && profile == .basicV37 then do
    let some cert := PLpgSQL.ClosedQuery.scalarMany? schema definition | pure reply
    reportClosedEntry level cert.val.result false
    else pure reply
  let reply ← if supplied && catalog.isEmpty && reply.exitCode == 3 && transaction.isNone &&
      !hasParams && fuel == 1024 && profile == .basicV37 then
    reportSourceEntry level definition schema reply
    else pure reply
  let reply ← if supplied && catalog.isEmpty && transaction.isNone && !hasParams &&
      fuel == 1024 && profile == .basicV37 then
    reportCursorTransfer level definition schema reply
    else pure reply
  let reply ← if supplied && reply.exitCode == 3 && transaction.isNone && !hasParams &&
      fuel == 1024 && profile == .basicV37 then do
    let .ok diagnostic := reply.result.getObjVal? "diagnostic" | pure reply
    let .ok reason := diagnostic.getObjValAs? String "code" | pure reply
    let some witness := PLpgSQL.ControlEntry.closedFlow? definition schema reason | pure reply
    let some issue := witness.outcome.diagnostic | pure reply
    report level (if level == .declarative then "invalid" else "rejected") none (some issue)
      (profileName := some RoutineContract.profileName)
      (externalConditions := ["First invocation after successful installation with stock PL/pgSQL, default settings and no interfering hooks. This zero-input route reads no tables or external routines.",witness.outcome.condition])
      (extraFields := [("controlStage","function-invocation"),("controlRule",toJson witness.outcome.rule),
        ("entryFlow",witness.outcome.describe diagnostic)])
    else pure reply
  if let .ok (some _) := CallContract.decodeCreation schema then
    return {reply with result := reply.result.setObjVal! "stage" "plpgsql-installation"}
  let reply ← if supplied && catalog.isEmpty && reply.exitCode == 3 && transaction.isNone &&
      !hasParams && fuel == 1024 && profile == .basicV37 then do
    let reply ← reportRowVariable level definition schema reply
    reportScalarCall level definition schema reply
    else pure reply
  let reply ← if supplied && reply.exitCode == 3 && catalog.isEmpty && transaction.isNone &&
      !hasParams && fuel == 1024 && profile == .basicV37 then
    reportDomainCall level definition schema reply
    else pure reply
  let reply ← if supplied && transaction.isNone && !hasParams && fuel == 1024 && profile == .basicV37 then
    reportRowCall level definition catalog schema reply
    else pure reply
  let reply ← if supplied && transaction.isNone && !hasParams && reply.exitCode == 3 &&
      fuel == 1024 && profile == .basicV37 then
    match definition.body with
    | .plpgsql block => do
      match ← reportDeclarationLookup level schema block definition with
      | some answer => pure answer
      | none => reportCompileBinding level definition catalog schema reply
    | _ => pure reply
    else pure reply
  let reply ← if supplied && transaction.isNone && !hasParams && fuel == 1024 &&
      profile == .basicV37 && (reply.exitCode == 3 || reply.exitCode == 1) then do
    let .ok d := reply.result.getObjVal? "diagnostic" | pure reply
    let .ok reason := d.getObjValAs? String "code" | pure reply
    let .ok (_,expected) := decodePLRowContext schema | pure reply
    let some proof := PLpgSQL.RecordAlternatives.certify definition schema expected reason | pure reply
    let good := if level == .declarative then "valid" else "checked"
    let bad := if level == .declarative then "invalid" else "rejected"
    let name := some RoutineContract.profileName
    let conditions := PLpgSQL.RecordAlternatives.conditions
    let fields := [("recordAlternatives",proof.report)]
    match proof.outcome with
    | some .valid =>
      report level good (profileName := name)
        (externalConditions := conditions) (extraFields := fields)
    | some .mismatch =>
      report level bad none
        (some ⟨"postgresql.42804","Every reachable record disagrees with the supplied columns"⟩)
        (profileName := name) (externalConditions := conditions) (extraFields := fields)
    | some .materialization =>
      report level bad none
        (some ⟨"postgresql.0A000","SETOF record needs a materialization context"⟩)
        (profileName := name) (externalConditions := conditions) (extraFields := fields)
    | none =>
      report level "unsupported" none
        (some ⟨"plpgsql_record_assignment","The supplied columns fit only some selector values"⟩)
        (profileName := name) (extraFields := fields)
    | some .missing => pure reply
    else pure reply
  let reply ← if supplied && reply.exitCode == 3 && transaction.isNone && !hasParams &&
      catalog.isEmpty && fuel == 1024 && profile == .basicV37 then do
    let .ok d := reply.result.getObjVal? "diagnostic" | pure reply
    let .ok reason := d.getObjValAs? String "code" | pure reply
    let some c := PLpgSQL.NominalInvocation.check? source definition schema reason | pure reply
    reportNominalInvocation level c d false
    else pure reply
  let creationReport : IO AssuranceReply := do
    if let some refusal := creationFailure then
      return {refusal with result := refusal.result.setObjVal! "stage" "plpgsql-creation"}
    if supplied && transaction.isNone && !hasParams && fuel == 1024 && profile == .basicV37 then
      if let some ⟨_,plan⟩ := PLpgSQL.CreationActions.check? schema source definition then
        return ← report level (if level == .declarative then "valid" else "checked")
          (some []) none false (some []) (some LanguageRoutineContract.profileName)
          PLpgSQL.CreationActions.conditions
          (extraFields := [("stage",toJson "plpgsql-creation"),("staticContract",plan.json)])
      if let some ⟨_,cert⟩ := PLpgSQL.SignatureActions.check? schema source definition then
        let profileName := some LanguageRoutineContract.profileName
        let conditions := PLpgSQL.SignatureActions.conditions
        let fields := [("stage",toJson "plpgsql-creation"),("plpgsqlSignatureAction",cert.report)]
        if let some issue := cert.issue then
          return ← report level (if level == .declarative then "invalid" else "rejected") none
            (some issue) (profileName := profileName) (externalConditions := conditions)
            (extraFields := fields)
        return ← report level (if level == .declarative then "valid" else "checked")
          (some []) none false (some []) profileName conditions (extraFields := fields)
      if let some ⟨_,_,decision⟩ := PLpgSQL.FreshRegistration.check? schema source definition then
        let assumptions := PLpgSQL.FreshRegistration.conditions
        let profileName := some LanguageRoutineContract.profileName
        match decision with
        | .accept ok =>
          return ← report level (if level == .declarative then "valid" else "checked")
            (some []) none false (some []) profileName assumptions
            (extraFields := [("stage",toJson "plpgsql-creation"),("routineCompilation",ok.report)])
        | .reject bad =>
          return ← report level (if level == .declarative then "invalid" else "rejected")
            none (some bad.diagnostic) (profileName := profileName)
            (externalConditions := assumptions)
            (extraFields := [("stage",toJson "plpgsql-creation"),("refutation","plpgsql-registration")])
      if let some proof := RoutineContract.SQLSignature.Inventory.check? schema source definition then
        return ← report level (if level == .declarative then "invalid" else "rejected")
          none (some RoutineContract.SQLSignature.Inventory.diagnostic)
          (profileName := some LanguageRoutineContract.profileName)
          (externalConditions := RoutineContract.SQLSignature.Inventory.conditions)
          (extraFields := [("stage",toJson "plpgsql-creation"),("signatureRefusal",proof.report)])
      if let some names := DDLContract.SchemaCreate.namesOnly? schema then
        if let some request := RoutineContract.SQLSignature.certifyHeader? source definition then
          if let some refusal := RoutineContract.SQLSignature.Namespace.decide? request names then
            return ← report level (if level == .declarative then "invalid" else "rejected")
              none (some refusal.diagnostic) (profileName := some LanguageRoutineContract.profileName)
              (externalConditions := RoutineContract.SQLSignature.Namespace.conditions)
              (extraFields := [("stage",toJson "plpgsql-creation"),("signatureRefusal",refusal.report)])
        if let some ⟨denied⟩ := PLpgSQL.DeclarationLookup.denied? names definition then
          return ← report level (if level == .declarative then "invalid" else "rejected") none
            (some ⟨"postgresql.42501","The target schema lacks CREATE privilege for this role"⟩)
            (profileName := some LanguageRoutineContract.profileName)
            (externalConditions := PLpgSQL.DeclarationLookup.permissionConditions)
            (extraFields := [("stage",toJson "plpgsql-creation"),("signatureRefusal",denied.report)])
      -- These snapshots supply identities missing in the empty catalog.
      -- Compilation precedes first use, including a call with a known error.
      let registrationReport := fun (conditions : List String) (facts : List (String × Lean.Json)) =>
        report level (if level == .declarative then "valid" else "checked")
          (some []) none false (some []) (some LanguageRoutineContract.profileName)
          conditions (extraFields := [("stage",toJson "plpgsql-creation"),
            ("priorDiagnostic",diagnosticJson PostgresScript.PLDefinition.missingCatalog)] ++ facts)
      if catalog.isEmpty then
        if let some c := PLpgSQL.DomainRegistration.check? schema source definition then
          return ← registrationReport PLpgSQL.DomainRegistration.conditions [("domainRegistration",c.json)]
        if (reply.result.getObjVal? "concreteInvocation").isOk then
          if let some ⟨parsed,c⟩ := PLpgSQL.RegistryRegistration.check? schema source then
            if parsed == definition then
              return ← registrationReport c.conditions [("registryRegistration",c.json),
                ("outputRoutine",c.installed.registration.certificate.row.reportJson)]
        if (reply.result.getObjVal? "concreteInvocation").isOk ||
            (reply.result.getObjVal? "targetList").isOk then
          if let some ⟨parsed,c⟩ := RoutineContract.RegistryTargets.check? schema source then
            if parsed == definition then
              return ← registrationReport c.conditions [("registryRegistration",c.json),
                ("outputRoutine",c.installed.registration.certificate.row.reportJson)]
      if let some c := PLpgSQL.RowRegistration.check? schema source definition then
        return ← registrationReport PLpgSQL.RowRegistration.conditions [("rowRegistration",c.json)]
      if let some c := PLpgSQL.CompositeRegistration.check? schema source definition then
        return ← registrationReport PLpgSQL.CompositeRegistration.conditions [("compositeRegistration",c.json)]
    report level "unsupported" none (some PostgresScript.PLDefinition.missingCatalog)
      (profileName := some LanguageRoutineContract.profileName) (extraFields := [("stage","plpgsql-creation")])
  let creation ← creationReport
  -- A typed caller can discharge a dynamic frame only for the same
  -- registered definition. Keep the two judgments separate even when
  -- the first EXECUTE rejects a known argument.
  if supplied && reply.exitCode == 3 && creation.exitCode == 3 && creationFailure.isNone &&
      transaction.isNone && !hasParams && catalog.isEmpty && fuel == 1024 && profile == .basicV37 then
    if let .ok doc := Lean.Json.parse schema then
      if (doc.getObjVal? "routineNamedCall").isOk then
        if let some ⟨parsed,c⟩ := PLpgSQL.CommandInvocation.check? source doc then
          if parsed == definition then
            let good := if level == .declarative then "valid" else "checked"
            let reg ← report level good (some []) none false (some []) (some LanguageRoutineContract.profileName)
              c.conditions (extraFields := [("stage","plpgsql-creation"),
                ("outputRoutine",c.installed.registration.certificate.row.reportJson)])
            let fields := [("stage",toJson "plpgsql-body"),("commandInvocation",c.json)]
            let profile := some RoutineContract.profileName
            let body ← match c.issue with
              | none => report level good (some []) none false (some []) profile c.conditions (extraFields := fields)
              | some d =>
                  report level (if level == .declarative then "invalid" else "rejected")
                    none (some d) (profileName := profile) (externalConditions := c.conditions) (extraFields := fields)
            if script then return {reg with result := reg.result.setObjVal! "bodyAssurance" body.result}
            return {body with result := body.result.setObjVal! "creationAssurance" reg.result}
  let reply ← if supplied && transaction.isNone && !hasParams && fuel == 1024 && profile == .basicV37 &&
      creation.exitCode == 0 && reply.exitCode == 3 then do
    let .ok d := reply.result.getObjVal? "diagnostic" | pure reply
    let .ok reason := d.getObjValAs? String "code" | pure reply
    let some proof := PLpgSQL.RegisteredCall.check? schema source definition reason | pure reply
    if proof.handled then
      report level (if level == .declarative then "valid" else "checked") (some []) none false (some [])
        (some RoutineContract.profileName) PLpgSQL.RegisteredCall.conditions
        (extraFields := [("registeredCall",proof.report)])
    else
      report level (if level == .declarative then "invalid" else "rejected") none (some proof.diagnostic)
        (profileName := some RoutineContract.profileName) (externalConditions := PLpgSQL.RegisteredCall.conditions)
        (extraFields := [("registeredCall",proof.report)])
    else pure reply
  let body := reply.result.setObjVal! "stage" "plpgsql-body"
  if script then return {creation with result := creation.result.setObjVal! "bodyAssurance" body}
  return {reply with result := body.setObjVal! "creationAssurance" creation.result}

private def reportAtomic (level : Assurance.Level) (profile : SelectContract.Profile)
    (catalog : Advanced.Catalog) (schema : String) (transaction : Option String) (hasParams : Bool)
    (d : Advanced.RoutineDeclaration) (steps : List (Advanced.AtomicStep Advanced.Statement))
    (fuel : Nat) : IO AssuranceReply := do
  let checked : Except SelectContract.Failure Advanced.Routine := do
    let r ← StatementContract.atomicDefinition d steps
    let state ← (LanguageRoutineContract.decode schema).mapError (SelectContract.invalid "language_routine.catalog")
    discard <| LanguageRoutineContract.checkBuiltinAccess state r
    return r
  let name := some RoutineContract.profileName
  match checked with
  | .ok r => reportBuiltinRoutine level profile catalog schema transaction hasParams r fuel
  | .error (.invalid e) => report level (if level == .declarative then "invalid" else "rejected") none (some e) (profileName := name)
  | .error (.unsupported e) => report level "unsupported" none (some e) (profileName := name)
  | .error (.inconclusive e) => report level "inconclusive" none (some e) (profileName := name)

/-- A failed declaration can prevent a parameter namespace from existing.
Successful registrations can resolve a nominal type which the standalone
scalar expression checker cannot name. Keep creation and body distinct. -/
private def refinePLBindings (level : Assurance.Level) (source schema : String)
    (state : LanguageRoutineContract.State) (decl : Advanced.RoutineDeclaration)
    (creation body : AssuranceReply) : IO AssuranceReply := do
  let good := if level == .declarative then "valid" else "checked"
  let bad := if level == .declarative then "invalid" else "rejected"
  let profile := some RoutineContract.profileName
  let diagnostic := fun (reply : AssuranceReply) =>
    (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
  let blocked := body.exitCode == 3 && (diagnostic body).any fun code =>
    ["routine_signature","routine_plpgsql_arguments","routine_signature_type"].contains code
  if creation.exitCode == 1 && blocked then
    if let some rejection := LanguageRoutineContract.PLBindings.reject? state decl then
      let code := "postgresql." ++ rejection.code
      if diagnostic creation == some code then
        return ← report level bad none (some ⟨code,"The declaration cannot bind its PL/pgSQL parameter and result types or positional aliases"⟩)
          (profileName := profile) (extraFields := [("bindingRule","declaration-failure"),("invocationReached",toJson false)])
  let shadow := decl.result == .voidFunction && state.closedTypes &&
    state.types.any (fun t => t.name == "void" && t.oid != 2278)
  let nominal := body.exitCode == 0 && state.closedTypes && state.searchPath.head? != some "pg_catalog" &&
    decl.arguments.length == 1 && (decl.result matches .scalar _)
  unless creation.exitCode == 0 && (blocked || shadow || nominal) do return body
  match parsed : Advanced.parse source with
  | .ok (.routine r) =>
    let assumptions := LanguageRoutineContract.PLBindings.conditions
    if let some c := LanguageRoutineContract.PLBindings.direct? source state r parsed then
      unless blocked || c.shadowsBuiltin do return body
      return ← report level good (some []) none false (some []) profile assumptions
        (extraFields := LanguageRoutineContract.PLBindings.details c.registration.registration.certificate.row.result "same-input-oid")
    if let some c := LanguageRoutineContract.PLBindings.shadow? source state r parsed then
      if let some _ := LanguageRoutineContract.PLBindings.assignment? c schema then
        return ← report level good (some []) none false (some []) profile assumptions
          (extraFields := LanguageRoutineContract.PLBindings.details c.target.oid "int4-domain")
      return ← report level "unsupported" none
        (some ⟨"routine_domain_assignment", "The visible type named void requires its own result assignment evidence"⟩)
        (profileName := profile) (extraFields := LanguageRoutineContract.PLBindings.details c.target.oid "shadowed-void")
    return body
  | _ => return body

private def arrayJsonFunction (name : String) : Bool :=
  (SelectContract.jsonKeyTypes name).isSome || SelectContract.fixedArrayJsonFunction name

/-- Inspect ordinary and explicitly marked function calls in the public
AST, including nested queries, procedure bodies and ordering expressions.
Exhausting the traversal budget cannot justify a stock lookup. -/
private def anyScalarCall (test : List String → Bool) : Nat → Lean.Json → Bool
  | 0, _ => true
  | fuel + 1, .arr children => children.any (anyScalarCall test fuel)
  | fuel + 1, .obj fields =>
    let node := Lean.Json.obj fields
    let hit := match (node.getObjValAs? String "constructor").toOption with
      | some "call" | some "namedCall" =>
        (node.getObjValAs? (List String) "name").toOption.any test
      | some "pgScalar" =>
        let call := node.getObjVal? "form" >>= (·.getObjVal? "quantifiedCall")
        call.toOption.any fun form =>
          (form.getObjValAs? String "style").toOption == some "variadic" &&
            (form.getObjValAs? (List String) "names").toOption.any test
      | _ => false
    hit || fields.toList.any fun entry => anyScalarCall test fuel entry.2
  | _, _ => false

/-- Resolve inner arguments before the enclosing function. A VALUES
source can stop the family checker before it reaches a nested call. -/
private def exactScalarCall : Nat → Advanced.Expr → Bool
  | fuel + 1, .call name args =>
    (SelectContract.builtinName name).any (fun n =>
      arrayJsonFunction n || SelectContract.fixedTextNumericFunction n) || args.any (exactScalarCall fuel)
  | fuel + 1, .pgScalar (.quantifiedCall .variadic name ..) args =>
    (SelectContract.builtinName name).any (fun n =>
      arrayJsonFunction n || SelectContract.fixedTextNumericFunction n ||
        !(SelectContract.exactBuiltinCatalog n).isEmpty) || args.any (exactScalarCall fuel)
  | _, _ => false

/-- A projected call needed an implicit conversion before the checker
could continue to later subqueries. This test selects the catalog checker.
Only a derivation of the whole query may supply its result. -/
private def implicitCatalogCall (e : Advanced.Expr) : Bool := Id.run do
  let .call path args := e | return false
  let some name := SelectContract.builtinName path | return false
  let .ok typed := SelectContract.checkExprList 1024 [] .empty args | return false
  let inputs := SelectContract.scalarInputs args typed.types
  return (SelectContract.resolveExactBuiltin name inputs).isNone &&
    (SelectContract.rankedBuiltins name inputs matches [_])

/-- Preserve unknown input through COLLATE and use the same pg_catalog
cast targets for direct projections and nested expressions. -/
private def exactCastInput (arg : Advanced.Expr) (target : Advanced.DataType) : Bool :=
  (arg matches .collate ..) ||
    ((SelectContract.concreteType target).isNone && (SelectContract.expressionScalarType target).isSome)

/-- The coarse checker can reject named cast targets, lose the SQLSTATE
of a contextual literal, or erase the element type required by anyarray.
Retry these projections with exact types in the original environment.
An unsupported exact check cannot justify acceptance. -/
private def exactProjectionRetry (query : Advanced.Query) (fuel : Nat) : Bool :=
  let target := fun (t : SelectContract.ScalarType) =>
    t.singleRange?.isSome || t == .catalogAtom .tsquery || t == .catalogAtom .tsvector
  let named := fun name => (SelectContract.builtinName name).any fun n =>
    (SelectContract.CatalogAtom.fromName n).any fun atom => target (.catalogAtom atom)
  match query.body with
  | .select s => s.items.any fun
    | .expression (.cast arg t) _ =>
      exactCastInput arg t || ((arg matches .literal (.text _)) && (SelectContract.concreteType t).any target)
    | .expression (.isNull (.cast arg t) _) _ => exactCastInput arg t
    | .expression (e@(.pgScalar (.quantifiedCall .variadic ..) _)) _ => exactScalarCall fuel e
    | .expression (e@(.call name args)) _ =>
      ((args matches [.literal (.text _)]) && named name) || exactScalarCall fuel e
    | .expression (.concat (.call name _) (.literal (.text _))) _
    | .expression (.concat (.literal (.text _)) (.call name _)) _ =>
      (SelectContract.builtinName name).any fun n =>
        ["tsquery", "tsvector", "plainto_tsquery", "to_tsquery", "phraseto_tsquery",
         "websearch_to_tsquery", "to_tsvector"].contains n
    | .expression (.binary _ (.call name _) (.literal (.text _))) _
    | .expression (.binary _ (.literal (.text _)) (.call name _)) _
    | .expression (.overlap (.call name _) (.literal (.text _))) _
    | .expression (.overlap (.literal (.text _)) (.call name _)) _
    | .expression (.containment (.call name _) (.literal (.text _)) _) _
    | .expression (.containment (.literal (.text _)) (.call name _) _) _ => named name
    | _ => false
  | _ => false

private def collatedLogical (query : Advanced.Query) : Bool :=
  match query.body with
  | .select s => s.items.any fun
    | .expression (.binary op a b) _ =>
      (op == .and || op == .or) && ((a matches .collate ..) || (b matches .collate ..))
    | _ => false
  | _ => false

private def statementReportCore (options : Options) (level : Assurance.Level) (source : String)
    (statement : Advanced.Statement) (schemaInput : Option String := none)
    (reduction : Option PostgresGrammar.ReductionErrors.Failure := PostgresScript.reductionError? source) : IO AssuranceReply := do
  if options.tablespaceState.isSome && !(statement matches .tablespaceDDL _) then
    return optionError "--tablespace-state requires tablespace DDL"
  if options.commentState.isSome && !(statement matches .commentOn _ | .catalogObject (.comment ..)) then
    return optionError "--comment-state requires COMMENT ON"
  if options.sequenceState.isSome && !(statement matches .sequenceDDL _ | .defaultPrivileges _) then
    return optionError "--sequence-state requires sequence DDL or ALTER DEFAULT PRIVILEGES"
  if options.gucState.isSome && !(statement matches .guc _) then
    return optionError "--guc-state requires a setting command"
  if options.preparedState.isSome && level == .executable &&
      !(statement matches .prepared _ | .executeInto _ | .explainCommand _ (.executeInto _)) then
    return optionError "--prepared-state at the checked tier requires a prepared command or CREATE TABLE AS EXECUTE"
  if options.preparedState.isSome && !(statement matches .prepared _ | .executeInto _ | .explainCommand _ (.executeInto _) | .explainCommand _ (.execute ..)) then
    return optionError "--prepared-state requires PREPARE, EXECUTE or DEALLOCATE"
  let runningModes := match statement with
    | .guc cmd => TransactionContract.Modes.read? cmd
    | _ => none
  if options.transactionState.isSome && runningModes.isNone && !(statement matches .transaction _ | .twoPhase _ | .maintenance _ | .indexMaintenance _ | .systemConfig _ | .doBlock _ | .doOptions _ | .routine _ | .routineDeclaration _ | .quotedRoutine .. | .atomicRoutine ..) then
    return optionError "--transaction-state requires a transaction, running mode assignment, maintenance command, ALTER SYSTEM, DO block or routine"
  if level == .syntax then
    if let .roleDDL cmd := statement then
      if let some code := RoleContract.roleAction cmd then
        return ← report level "rejected" none (some ⟨"postgresql." ++ code,"PostgreSQL role grammar action rejected the name or option"⟩)
    return ← report level "parsed"
  let schemaSource ← match schemaInput,options.schemaFile with
    | some raw,_ => pure raw
    | none,some path => IO.FS.readFile path
    | none,none => pure "{\"tables\":[]}"
  let statementProfile := match level, statement with
    | .declarative, .createTable _ | .declarative, .alterTable .. | .declarative, .dropTable .. =>
        some DDLContract.profileName
    | _, .twoPhase _ => some TwoPhaseContract.profileName
    | _, .transaction _ => some TransactionContract.profileName
    | _, .transactionControl _ => some TransactionControlContract.profileName
    | _, .cursor _ => some CursorContract.profileName
    | _, .indexDefinition _ => some IndexDefinitionContract.profileName
    | _, .createIndex _ => some IndexContract.profileName
    | _, .dropRoutine _ => some CallContract.dropProfileName
    | _, .objectRemoval _ => some ObjectDropContract.profileName
    | _, .routineRemoval _ => some RoutineDropContract.profileName
    | _, .procedureCall _ => some CallContract.profileName
    | _, .securityLabel _ => some SecurityLabelContract.profileName
    | _, .relationSettings _ => some RelationSettingsContract.profileName
    | _, .catalogObject c => some (catalogObjectProfile c)
    | _, .objectRename _ => some RenameContract.profileName
    | _, .objectOwner _ => some ObjectOwnerContract.profileName
    | _, .handlerDDL _ => some HandlerContract.profileName
    | _, .textSearch _ => some TextSearchContract.profileName
    | _, .rule _ => some RuleContract.profileName
    | _, .createTrigger _ => some TriggerContract.profileName
    | _, .copyCommand _ => some CopyContract.profileName
    | _, .callableDefinition _ => some CallableDefinitionContract.profileName
    | _, .createCollation _ => some CollationDefinitionContract.profileName
    | _, .searchDefinition _ => some SearchDefinitionContract.profileName
    | _, .structuredType _ => some StructuredTypeContract.profileName
    | _, .baseType _ => some BaseTypeContract.profileName
    | _, .mutationTree _ => some MutationTreeContract.profileName
    | _, .relationAlteration _ => some RelationAlterContract.profileName
    | _, .writtenDomain _ => some WrittenDomainContract.profileName
    | _, .typeDefinition _ => some TypeDefinitionContract.profileName
    | _, .queryInto _ => some QueryMaterialization.profileName
    | _, .executeInto _ => some PreparedMaterialization.profileName
    | _, .materialization _ => some MaterializationContract.profileName
    | _, .conversionDDL _ => some ConversionContract.profileName
    | _, .extensionDDL _ => some ExtensionContract.profileName
    | _, .tablespaceDDL _ => some TablespaceContract.profileName
    | _, .commentOn _ => some CommentContract.profileName
    | _, .defaultPrivileges _ => some DefaultPrivilegeContract.profileName
    | _, .sequenceDDL _ => some SequenceContract.profileName
    | _, .databaseDDL _ => some DatabaseContract.profileName
    | _, .systemConfig _ => some SystemConfigContract.profileName
    | _, .statistics _ => some StatisticsContract.profileName
    | _, .rowPolicy _ => some RowPolicyContract.profileName
    | _, .eventTrigger _ => some EventTriggerContract.profileName
    | _, .replicationDDL _ => some ReplicationContract.profileName
    | _, .operatorObject _ => some OperatorObjectContract.profileName
    | _, .writtenOpFamily _ => some OperatorFamilyDefinitionContract.profileName
    | _, .opFamily _ => some OpFamilyContract.profileName
    | _, .foreignTable _ => some ForeignTableContract.profileName
    | _, .foreignDDL _ => some ForeignContract.profileName
    | _, .indexMaintenance _ => some MaintenanceContract.Indexes.profileName
    | _, .maintenance _ => some MaintenanceContract.profileName
    | _, .refreshCollation _ => some CollationVersionContract.profileName
    | _, .routineDeclaration _ | _, .quotedRoutine .. | _, .doOptions _ => some LanguageRoutineContract.profileName
    | _, .loadLibrary _ => some LibraryLoadContract.profileName
    | _, .routineProperties _ => some RoutinePropertyContract.profileName
    | _, .schemaMove _ => some SchemaMoveContract.profileName
    | _, .alterObject _ => some AlterObjectContract.profileName
    | _, .ownedCommand _ => some OwnershipContract.profileName
    | _, .extendedPrivileges _ => some ExtendedPrivilegeContract.profileName
    | _, .objectPrivileges _ => some PrivilegeContract.profileName
    | _, .roleDDL _ => some RoleContract.profileName
    | _, .enumDDL _ => some EnumContract.profileName
    | _, .schemaElements .. => some SchemaElementContract.profileName
    | _, .createSchema _ => some SchemaContract.profileName
    | _, .misplacedInto .. | _, .selectInto .. => some SelectIntoContract.profileName
    | _, .view (.define _) => some ViewDefinitionContract.profileName
    | _, .view _ => some ViewContract.profileName
    | _, .withStatement _ => some WithContract.profileName
    | _, .guc _ =>
      if let .ok (some _) := SessionGucContract.decode schemaSource then some SessionGucContract.profileName
      else some GucContract.profileName
    | _, .prepared _ => some PreparedContract.profileName
    | .declarative, .truncate _ => some TruncateContract.profileName
    | _, .routine _ | _, .atomicRoutine .. => some RoutineContract.profileName
    | _, .explainCommand .. | .declarative, .explain .. => some ExplainContract.profileName
    | .declarative, .createAssertion _ => some AssertionContract.profileName
    | _, .doBlock _ => some PLpgSQL.profileName
    | .declarative, .utility _ => some UtilityContract.profileName
    | .declarative, .merge _ | .declarative, .delete _ | .declarative, .update _ | .declarative, .insert _ =>
        some "sqlean-pg16-mutation-v0.1"
    | _, _ => none
  if let some failed := reduction then
    let bad := if level == .declarative then "invalid" else "rejected"
    return ← report level bad none (some ⟨"postgresql." ++ failed.reason.sqlstate,failed.reason.description⟩)
      (profileName := statementProfile) (extraFields := [("refutation",toJson "postgresql-raw-action"),("productionId",toJson failed.production)])
  -- Only the default, empty catalog closes the text-search namespace.
  if schemaInput.isNone && options.schemaFile.isNone && options.parameterTypes.isNone && options.maxDepth.isNone then
    if let .query q := statement then
      if let some ⟨dictionary,_,_⟩ := SelectContract.SearchObject.refute? q then
        let object := if dictionary then "dictionary" else "configuration"
        return ← report level (if level == .declarative then "invalid" else "rejected") none
          (some ⟨"postgresql.42704","The text search " ++ object ++ " is absent from the stock catalog"⟩)
          (profileName := some SelectContract.Profile.basicV37.name)
          (externalConditions := ["Only the stock PostgreSQL 16 text search objects are visible."])
          (extraFields := [("refutation",toJson "text-search-object")])
  if let .createAssertion a := statement then return ← reportAssertion level a
  if let some code := StatementContract.rawDefinitionError statement then
    let bad := if level == .declarative then "invalid" else "rejected"
    return ← report level bad none (some ⟨"postgresql." ++ code,"PostgreSQL rejects this definition during its grammar reductions"⟩)
      (profileName := statementProfile) (extraFields := [("refutation",toJson "postgresql-raw-action")])
  let catalog ← match Advanced.decodeCatalogJson schemaSource with
    | .ok catalog => pure catalog
    | .error error =>
      return ← report level (if level == .declarative then "invalid" else "rejected") none
        (some ⟨"environment.decode", error⟩) (profileName := statementProfile)
  if (schemaInput.isSome || options.schemaFile.isSome) && options.parameterTypes.isNone &&
      options.transactionState.isNone && options.maxDepth.isNone && options.sequenceState.isNone &&
      options.tablespaceState.isNone && options.commentState.isNone && options.gucState.isNone &&
      options.preparedState.isNone then
    if let .callableDefinition cmd := statement then
      if let .ok doc := Lean.Json.parse schemaSource then
        if let some c := RoutineContract.PolymorphicAggregateCalls.create? doc cmd then
          let name := some CallableDefinitionContract.profileName
          let conditions := RoutineContract.PolymorphicAggregateCalls.conditions
          if let some (phase,code) := c.decision.issue then
            return ← report level (if level == .declarative then "invalid" else "rejected") none
              (some ⟨"postgresql." ++ code,"Aggregate state or support signature failed to resolve"⟩)
              (profileName := name) (externalConditions := conditions)
              (extraFields := [("sqlAggregate",c.plan.report phase)])
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none
            false (some []) name conditions (extraFields := [("sqlAggregate",c.plan.report "created")])
    if let .query q := statement then
      if let .ok doc := Lean.Json.parse schemaSource then
        if (doc.getObjVal? "aggregateDefinition").isOk then
          if let .ok tables := doc.getObjVal? "tables" then
            if ordinaryTablesOnly (Lean.Json.mkObj [("tables",tables)]).compress then
              if let .ok profile := SelectContract.decodeProfileJson schemaSource then
                if let some c := RoutineContract.PolymorphicAggregateCalls.direct? profile catalog doc q then
                  let cols := c.checked.columns
                  return ← report level (if level == .declarative then "valid" else "checked")
                    (some (cols.map contractColumnJson)) none true
                    (some (cols.map (·.collation.map CollationId.label))) (some AggregateContract.profileName)
                    RoutineContract.PolymorphicAggregateCalls.conditions (extraFields := [("sqlAggregate",c.report)])
    if let some _ := UtilityAccess.fromSource? schemaSource statement then
      let refusal ← report level (if level == .declarative then "invalid" else "rejected") none
        (some ⟨"postgresql.25006","This statement requires a writable transaction"⟩)
        (profileName := if statement matches .roleDDL _ then some RoleContract.profileName
          else some "sqlean-pg16-utility-access-v0.1")
        (externalConditions := ["The active transaction and effective session settings describe this backend at command entry."])
        (extraFields := [("refutation",toJson "transaction-read-only")])
      -- For direct PL/pgSQL checks the body and CREATE have separate judgments.
      if let .routine r := statement then
        if r.body matches .plpgsql _ then
          if let .ok none := LanguageRoutineContract.decode schemaSource then
            if let .ok profile := SelectContract.decodeProfileJson schemaSource then
              return ← reportUnregisteredRoutine options.postgresTyped source level profile catalog
                schemaSource none false r 1024 true (some refusal)
      return refusal
  let heapAction := statement matches .insert .. | .update .. | .delete .. | .alterTable .. | .dropTable ..
  let identityEdit := statement matches .relationAlteration ..
  if (level == .declarative || (level == .executable && (heapAction || identityEdit))) && !(statement matches .createTable _) then
    match DDLContract.TableStorage.decode schemaSource with
    | .error err =>
      if level == .declarative then
        return ← report level "invalid" none (some ⟨"environment.table_storage",err⟩) (profileName := statementProfile)
    | .ok (some st) =>
      let blocked := DDLContract.TableStorage.blocksPlainContract st statement
      let identity := identityEdit || (blocked && heapAction &&
        st.stored.any (fun t => t.properties.attributes.any (·.identity.isSome)))
      if identity && (options.parameterTypes.getD "").isEmpty then
        if let some result ← reportIdentity? level catalog st statement schemaSource then return result
      if blocked && (identity || level == .declarative) then
        return ← report level "unsupported" none (some ⟨"ddl.storage_sensitive_target","A mutation or dependent DDL transition for this storage snapshot needs table-specific rules"⟩)
          (profileName := statementProfile)
    | .ok none => pure ()
  let fuel := options.maxDepth.getD 1024
  if let some req := MergeFieldContract.request? statement then
    if let some t := MergeFieldContract.resolve catalog req.table req.schema then
      if (statement matches .merge _) || t.columns.any (fun c => c.type.name.scalarBase matches .named ..) then
        return ← reportCompositeInsert level schemaSource catalog (options.parameterTypes.getD "") statement fuel
  if level != .syntax && (schemaInput.isSome || options.schemaFile.isSome) &&
      options.parameterTypes.isNone then
    if let .query q := statement then
      if let some cert := SuppliedWindow.check? schemaSource q fuel then
        let name := some WindowContract.profileName
        if cert.accepted then
          return ← report level (if level == .declarative then "valid" else "checked")
            (some (cert.output.map contractColumnJson)) none true
            (some (cert.output.map (fun c => c.collation.map CollationId.label))) name
            SuppliedWindow.conditions
        return ← report level (if level == .declarative then "invalid" else "rejected") none
          (some ⟨"postgresql.42803","The window key is ungrouped and the grouping columns do not determine it"⟩)
          (profileName := name) (externalConditions := SuppliedWindow.conditions)
          (extraFields := [("refutation",toJson "window-grouping")])
      if let some proof := SuppliedField.check? schemaSource q fuel then
        let name := some SuppliedField.profileName
        if let some (binding,field) := proof.val then
          return ← report level (if level == .declarative then "valid" else "checked")
            (some [contractColumnJson field]) none true (some [field.collation.map CollationId.label])
            name SuppliedField.conditions (extraFields := [("qualifiedBinding",toJson binding)])
        return ← report level (if level == .declarative then "invalid" else "rejected") none
          (some ⟨"postgresql.42703","No visible column or whole-row function has this name"⟩)
          (profileName := name) (externalConditions := SuppliedField.conditions)
          (extraFields := [("refutation",toJson "missing-qualified-field")])
      if let some _ := SuppliedSubquery.refute? schemaSource q fuel then
        return ← report level (if level == .declarative then "invalid" else "rejected") none
          (some ⟨"postgresql.42703","The inner alias has no such field or visible whole-row function"⟩)
          (profileName := some CorrelatedContract.profileName)
          (externalConditions := SuppliedSubquery.conditions)
          (extraFields := [("refutation",toJson "inner-alias-field")])
  if level != .syntax && (schemaInput.isSome || options.schemaFile.isSome) &&
      options.parameterTypes.isNone && options.maxDepth.isNone then
    if let .query q := statement then
      if let some _ := SuppliedSeries.check? schemaSource q fuel then
        return ← report level (if level == .declarative then "invalid" else "rejected") none
          (some ⟨"postgresql.42725","The integer, bigint and numeric generate_series overloads are tied"⟩)
          (profileName := some SuppliedSeries.profileName) (externalConditions := SuppliedSeries.conditions)
          (extraFields := [("refutation",toJson "supplied-series-overload")])
  let modified := match statement with
    | .query q => TypeModifierContract.appliesQuery q
    | .createTable t => TypeModifierContract.appliesTable t
    | _ => false
  if !modified && options.parameterTypes.isNone && (schemaInput.isSome || options.schemaFile.isSome) then
    if let .query q := statement then
      if let .select s := q.body then
        if s.items.any AggregateContract.direct || !s.groupBy.isEmpty then
          if let .ok fields := Lean.Json.parse schemaSource >>= Lean.Json.getObj? then
            if fields.toList.all (fun x => ["tables","routineRegistry"].contains x.1) then
              if let .ok profile := SelectContract.decodeProfileJson schemaSource then
                let stock := match CallContract.decodeRegistry schemaSource with
                  | .ok (some reg) => reg.searchPath == ["public"] && reg.definitions.isEmpty
                  | _ => false
                if stock || (fields.get? "routineRegistry").isNone then
                  if let some proof := AggregateContract.Resolution.refute? stock profile catalog fuel q then
                    return ← report level (if level == .declarative then "invalid" else "rejected")
                      none (some proof.fault.issue) (profileName := some AggregateContract.profileName)
                      (externalConditions := ["The supplied table definitions include all primary keys. Stock PostgreSQL aggregates, operators and collations apply. Overload failures require the complete routine inventory."])
                  if level == .executable && AggregateContract.Resolution.extended q then
                    if let .ok _ := AggregateContract.check profile catalog [] q fuel then
                      return ← reportAggregate level profile catalog [] q fuel
  if modified then
    let name := some TypeModifierContract.profileName
    let bad := if level == .declarative then "invalid" else "rejected"
    let good := if level == .declarative then "valid" else "checked"
    let failure := fun (f : SelectContract.Failure) => match f with
      | .invalid d => report level bad none (some d) (profileName := name)
      | .unsupported d => report level "unsupported" none (some d) (profileName := name)
      | .inconclusive d => report level "inconclusive" none (some d) (profileName := name)
    let context := do
      let profile ← SelectContract.decodeProfileJson schemaSource
      let params ← Assurance.parseContractParameterTypes (options.parameterTypes.getD "")
      let snap ← NominalContract.decode? schemaSource
      return (profile,params,snap)
    let (prof,params,snap) ← match context with
      | .ok x => pure x
      | .error e => return ← failure (.invalid ⟨"environment.type_modifiers",e⟩)
    let conditions := ["Stock PostgreSQL modifier input functions and the declared application type lookup path are stable."]
    match statement with
    | .query q =>
      match TypeModifierContract.checkQuery prof catalog params snap q fuel with
      | .error e => return ← failure e
      | .ok cert =>
        let columns := cert.checked.output
        return ← report level good (some (columns.map contractColumnJson)) none true
          (some (columns.map (fun col => col.collation.map CollationId.label))) name conditions
    | .createTable cmd =>
      let env ← match Lean.Json.parse schemaSource with
        | .ok j => pure j
        | .error e => return ← failure (.invalid ⟨"environment.type_modifiers",e⟩)
      if (env.getObjVal? "tableNamespace").isOk || (env.getObjVal? "tableStorage").isOk then
        -- A missing type precedes modifier input. An application type or
        -- incomplete inventory still needs a combined storage transition.
        if snap.isNone && (env.getObjVal? "tableStorage").isOk then
          if let .ok (some setup) := DDLContract.SchemaCreate.decode schemaSource then
            let registered ← reportRegisteredCreate level prof catalog params setup cmd schemaSource fuel
            if (registered.result.getObjVal? "declarationFailure").toOption == some (toJson true) then
              return registered
        return ← failure (.unsupported ⟨"type_modifier_namespace","Registered namespaces require a combined storage transition"⟩)
      match TypeModifierContract.checkTable prof catalog params snap cmd fuel with
      | .error e => return ← failure e
      | .ok cert =>
        let after := cert.checked.outputCatalog
        return ← report level good (some []) none (after == catalog) (some []) name conditions
          (some (ddlCatalogJson after schemaSource))
    | _ => pure ()
  let singletonDrop := match statement with
    | .dropTable n g k => some (ObjectDropContract.singleTable n g k)
    | .view (.drop ns n g k) => some (ObjectDropContract.singleView ns n g k)
    | _ => none
  if let some cmd := singletonDrop then
    match ObjectDropContract.GraphReuse.objects schemaSource cmd with
    | .ok none =>
      if ObjectDropContract.Lookup.requested schemaSource then
        return ← reportObjectRemoval level schemaSource (!(options.parameterTypes.getD "").isEmpty) cmd fuel true
    | _ => return ← reportObjectRemoval level schemaSource (!(options.parameterTypes.getD "").isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
  let declarationWithBody := match statement with
    | .routineDeclaration d | .quotedRoutine d _ => some d
    | _ => none
  if let some d := declarationWithBody then
    if let .ok (some state) := LanguageRoutineContract.decode schemaSource then
      if (statement matches .quotedRoutine ..) || PostgresScript.windowRegistrationApplies (some state) d then
        let bad := if level == .declarative then "invalid" else "rejected"
        let profile ← match SelectContract.decodeProfileJson schemaSource with
          | .ok p => pure p
          | .error msg => return ← report level bad none (some ⟨"environment.decode",msg⟩)
        let ctx : StatementContract.Context := {profile,catalog,languageRoutines := some state}
        return ← reportLanguageRoutine level schemaSource (!(options.parameterTypes.getD "").isEmpty)
          catalog options.transactionState (.inl d) fuel (PostgresScript.registeredRow? source ctx fuel)
  if let .routine r := statement then
    if let .ok (some state) := LanguageRoutineContract.decode schemaSource then
      let inlineSQL := PostgresScript.sqlInlineApplies (some state) r
      let header := if inlineSQL then some (PostgresScript.inlineHeader r) else Advanced.quotedRoutineHeader? source
      if let some header := header then
        let hasParams := !(options.parameterTypes.getD "").isEmpty
        if !state.checkFunctionBodies && !inlineSQL && !(r.body matches .plpgsql _) then
          return ← reportLanguageRoutine level schemaSource hasParams catalog options.transactionState (.inl header) fuel
        let sqlCreation := inlineSQL || PostgresScript.sqlRegistrationApplies (some state) r
        if sqlCreation || PostgresScript.PLDefinition.plRegistrationApplies (some state) r then
          let profile ← match SelectContract.decodeProfileJson schemaSource with
            | .ok p => pure p
            | .error msg => return ← report level (if level == .declarative then "invalid" else "rejected") none (some ⟨"environment.decode",msg⟩)
          let ctx : StatementContract.Context := {profile,catalog,languageRoutines := some state}
          let creation ← reportLanguageRoutine level schemaSource hasParams catalog options.transactionState
            (.inl header) fuel (PostgresScript.registeredRow? source ctx fuel)
          let stage := if sqlCreation then "sql-creation" else "plpgsql-creation"
          let mut result := creation.result.setObjVal! "stage" (toJson stage)
          if !state.checkFunctionBodies && !inlineSQL then
            return {creation with result := result.setObjVal! "checkFunctionBodies" false}
          let body ← reportBuiltinRoutine level profile catalog schemaSource options.transactionState hasParams r fuel
            (if !sqlCreation && creation.exitCode == 0 then some state else none)
            (activeSettings := if creation.exitCode == 0 then some state else none)
          let body ← if !sqlCreation && !hasParams && options.transactionState.isNone &&
              profile == .basicV37 && fuel == 1024 then
            refinePLBindings level source schemaSource state header creation body
            else pure body
          let bodyStage := if sqlCreation then "sql-body" else "plpgsql-body"
          result := result.setObjVal! "bodyAssurance" (body.result.setObjVal! "stage" (toJson bodyStage))
          if creation.exitCode == 0 then
            for key in ["functionVolatility","strictOnNullInput","securityDefiner","parallelSafety","plannerCost","plannerRows"] do
              if let .ok value := body.result.getObjVal? key then result := result.setObjVal! key value
          return {creation with result}
  if statement matches .doBlock _ | .routine _ then
    let bad := if level == .declarative then "invalid" else "rejected"
    let access : Except SelectContract.Failure Unit := do
      let state ← (LanguageRoutineContract.decode schemaSource).mapError (SelectContract.invalid "language_routine.catalog")
      match statement with
      | .doBlock _ => discard <| LanguageRoutineContract.checkPLAccess state
      | .routine r => discard <| LanguageRoutineContract.checkBuiltinAccess state r
      | _ => pure ()
    match access with
    | .ok _ => pure ()
    | .error (.invalid d) => return ← report level bad none (some d) (profileName := statementProfile)
    | .error (.unsupported d) => return ← report level "unsupported" none (some d) (profileName := statementProfile)
    | .error (.inconclusive d) => return ← report level "inconclusive" none (some d) (profileName := statementProfile)
  if let some req := runningModes then
    let field := (Lean.Json.parse schemaSource >>= (·.getObjVal? "transactionState")).toOption
    if options.transactionState.isSome || field.isSome then
      let profile := some TransactionContract.Modes.profileName
      let bad := if level == .declarative then "invalid" else "rejected"
      if (field.isSome && options.transactionState.isSome) || options.gucState.isSome ||
          (Lean.Json.parse schemaSource >>= (·.getObjVal? "sessionSettings")).isOk then
        return ← report level bad none (some ⟨"environment.transaction-state","Supply one transaction snapshot"⟩)
          (profileName := profile)
      if !(options.parameterTypes.getD "").isEmpty then
        return ← report level "unsupported" none (some ⟨"guc_parameters","GUC commands have no parameter slots"⟩)
          (profileName := profile)
      let decoded ← match field with
        | some value => pure (TransactionContract.Environment.decode value.compress)
        | none => transactionEnvironment options.transactionState
      match decoded with
      | .error msg =>
        return ← report level bad none (some ⟨"environment.transaction-state",msg⟩) (profileName := profile)
      | .ok env => return ← reportRunningModes level req env fuel
  if let .guc cmd := statement then
    match SessionGucContract.decode schemaSource with
    | .error err =>
      return ← report level (if level == .declarative then "invalid" else "rejected") none
        (some ⟨"guc.catalog",err⟩) (profileName := some SessionGucContract.profileName)
    | .ok none =>
      if let some code := GucContract.actionError cmd then
        return ← report level (if level == .declarative then "invalid" else "rejected") none
          (some ⟨"postgresql." ++ code,"PostgreSQL rejects the written configuration clause during parsing"⟩)
          (profileName := some GucContract.profileName)
    | .ok (some env) =>
      if options.gucState.isSome then
        return ← report level "invalid" none (some ⟨"guc.catalog","Supply one session settings snapshot"⟩) (profileName := some SessionGucContract.profileName)
      if !(options.parameterTypes.getD "").isEmpty then
        return ← report level "unsupported" none (some ⟨"guc_parameters","GUC commands have no parameter slots"⟩) (profileName := some SessionGucContract.profileName)
      return ← reportSessionGuc level env cmd fuel
  if let .alterTable table actions := statement then
    if let some cmd := RelationAlterContract.bindAttribute table actions then
      match RelationAlterContract.decode schemaSource with
      | .ok none => pure ()
      | _ => return ← reportRelationAlteration level schemaSource (!(options.parameterTypes.getD "").isEmpty) cmd fuel
    if let some cmd := RenameContract.tableAction table actions then
      match RenameContract.decode schemaSource with
      | .ok none => pure ()
      | _ =>
        let params ← match Assurance.parseContractParameterTypes (options.parameterTypes.getD "") with
          | .ok ps => pure ps
          | .error err =>
            return ← report level (if level == .declarative then "invalid" else "rejected") none
              (some ⟨"environment.parameters",err⟩) (profileName := some RenameContract.profileName)
        return ← reportRename level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
  if let .createTable c := statement then
    let name := some DDLContract.SchemaCreate.profileName
    let bad := if level == .declarative then "invalid" else "rejected"
    match DDLContract.SchemaCreate.decode schemaSource with
    | .error err => return ← report level bad none (some ⟨"ddl.catalog",err⟩) (profileName := name)
    | .ok none =>
      match DDLContract.TableStorage.decode schemaSource with
      | .ok none => pure ()
      | .ok (some _) => return ← report level "unsupported" none (some ⟨"ddl.table_namespace","Storage-aware table creation requires tableNamespace"⟩) (profileName := name)
      | .error err => return ← report level bad none (some ⟨"environment.table_storage",err⟩) (profileName := name)
    | .ok (some inventory) =>
      let collations ← match Advanced.decodeCollationEnvJson schemaSource with
        | .ok cs => pure cs
        | .error err => return ← report level bad none (some ⟨"environment.collations.decode",err⟩) (profileName := name)
      let params ← match Assurance.parseContractParameterTypes (options.parameterTypes.getD "") with
        | .ok ps => pure ps
        | .error err => return ← report level bad none (some ⟨"environment.parameters",err⟩) (profileName := name)
      return ← reportRegisteredCreate level (SelectContract.Profile.basicV37.withCollations collations)
        catalog params inventory c schemaSource fuel
  -- The expanded checker cannot resolve schema-qualified relations.
  -- Use the mutation checker on the same compact catalog as the contract.
  if level == .executable && catalog.schemaAware &&
      (statement matches .merge _ | .insert _ | .update _ | .delete _) then
    if let .ok obj := Lean.Json.parse schemaSource >>= Lean.Json.getObj? then
      if obj.toList.all (fun field => ["tables","collations","rawModeVariables"].contains field.1) then
        let name := some "sqlean-pg16-mutation-v0.1"
        let profile ← match SelectContract.decodeProfileJson schemaSource with
          | .ok profile => pure profile
          | .error error => return ← report level "rejected" none (some ⟨"environment.collations.decode",error⟩) (profileName := name)
        let exact ← match Assurance.parseContractParameterTypes (options.parameterTypes.getD "") with
          | .ok ps => pure ps
          | .error error => return ← report level "rejected" none (some ⟨"environment.parameters",error⟩) (profileName := name)
        return ← reportBaseMutation level profile catalog exact statement fuel
  if level == .declarative then
    let profile ← match SelectContract.decodeProfileJson schemaSource with
      | .ok profile => pure profile
      | .error error => return ← report level "invalid" none (some ⟨"environment.collations.decode", error⟩) (profileName := statementProfile)
    let params ← match Assurance.parseContractParameterTypes (options.parameterTypes.getD "") with
      | .ok params => pure params
      | .error error => return ← report level "invalid" none (some ⟨"environment.parameters", error⟩) (profileName := statementProfile)
    match statement with
    | .mutationTree tree => reportMutationTargets level profile catalog params tree fuel
    | .withStatement cmd => reportWith level profile catalog params schemaSource cmd fuel
    | .transactionControl cmd => reportControl level catalog schemaSource cmd fuel
    | .cursor cmd => reportCursor (schemaInput.isSome || options.schemaFile.isSome) level profile catalog params schemaSource source (options.parameterTypes.getD "") cmd fuel
    | .indexDefinition cmd => reportIndexDefinition level profile catalog schemaSource cmd fuel
    | .createIndex cmd => reportCreateIndex level profile catalog schemaSource cmd fuel (schemaInput.isSome || options.schemaFile.isSome) options.transactionState.isSome
    | .objectRemoval cmd => reportObjectRemoval level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .routineRemoval cmd => reportRoutineRemoval level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .dropRoutine cmd => reportDropRoutine level profile catalog schemaSource cmd fuel (!params.isEmpty) (schemaInput.isSome || options.schemaFile.isSome)
    | .procedureCall cmd => reportProcedureCall level profile catalog params schemaSource cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .securityLabel cmd => reportSecurityLabel level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .relationSettings cmd => reportRelationSettings level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .schemaMove cmd => reportSchemaMove level schemaSource (!params.isEmpty) cmd fuel
    | .catalogObject cmd => reportCatalogObject level schemaSource options.commentState (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .objectRename cmd => reportRename level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .objectOwner cmd => reportObjectOwner level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .handlerDDL cmd => reportHandler level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .textSearch cmd => reportTextSearch level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .rule cmd => reportRule level catalog schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .createTrigger cmd => reportTrigger level catalog schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .copyCommand cmd => reportCopy level catalog schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .callableDefinition cmd => reportCallableDefinition level schemaSource (!params.isEmpty) cmd fuel
    | .createCollation cmd => reportCreateCollation level schemaSource (!params.isEmpty) cmd fuel
    | .searchDefinition cmd => reportSearchDefinition level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .structuredType cmd => reportStructuredType level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .baseType cmd => reportBaseType level schemaSource (!params.isEmpty) cmd fuel
    | .relationAlteration cmd => reportRelationAlteration level schemaSource (!params.isEmpty) cmd fuel
    | .writtenDomain cmd => reportWrittenDomain level schemaSource (!params.isEmpty) cmd fuel
    | .typeDefinition cmd => reportTypeDefinition level schemaSource (!params.isEmpty) cmd fuel
    | .explainCommand opts child => reportExplainedCommand level catalog schemaSource (options.parameterTypes.getD "") options.preparedState opts child fuel
    | .misplacedInto site target child => misplacedDestination level site target child
    | .selectInto t q => reportSelectInto level catalog params schemaSource t q fuel
    | .queryInto c => reportQueryInto level schemaSource (!params.isEmpty) c fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .executeInto c => reportExecuteInto level schemaSource (!params.isEmpty) options.preparedState c fuel
    | .materialization cmd => reportMaterialization level schemaSource (!params.isEmpty) cmd fuel
    | .conversionDDL cmd => reportConversion level schemaSource (!params.isEmpty) cmd fuel
    | .extensionDDL cmd => reportExtension level schemaSource (!params.isEmpty) cmd fuel
    | .tablespaceDDL cmd => reportTablespace level schemaSource options.tablespaceState (!params.isEmpty) cmd fuel
    | .commentOn cmd => reportComment level schemaSource options.commentState (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .defaultPrivileges cmd => reportDefaultPrivileges level schemaSource options.sequenceState (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .sequenceDDL cmd => reportSequence level catalog schemaSource options.sequenceState (!params.isEmpty) cmd fuel
    | .databaseDDL cmd => reportDatabase level schemaSource (!params.isEmpty) cmd fuel
    | .statistics cmd => reportStatistics level profile catalog schemaSource (!params.isEmpty) cmd fuel
    | .rowPolicy cmd => reportPolicy level profile catalog schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .systemConfig cmd => reportSystemConfig level schemaSource (!params.isEmpty) options.transactionState cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .eventTrigger cmd => reportEventTrigger level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .replicationDDL cmd => reportReplication level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .operatorObject cmd => reportOperatorObject level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .writtenOpFamily cmd => reportOperatorFamilyDefinition level schemaSource (!params.isEmpty) cmd fuel
    | .opFamily cmd => reportOpFamily level schemaSource (!params.isEmpty) cmd fuel
    | .foreignTable cmd => reportForeignTable level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .foreignDDL cmd => reportForeign level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .indexMaintenance cmd => reportIndexMaintenance level schemaSource options.transactionState (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .maintenance cmd => reportMaintenance level schemaSource options.transactionState (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .refreshCollation ref => reportCollationVersion level schemaSource (!params.isEmpty) ref fuel
    | .routineDeclaration r | .quotedRoutine r _ => reportLanguageRoutine level schemaSource (!params.isEmpty) catalog options.transactionState (.inl r) fuel (supplied := schemaInput.isSome || options.schemaFile.isSome)
    | .doOptions opts => reportLanguageRoutine level schemaSource (!params.isEmpty) catalog options.transactionState (.inr opts) fuel (supplied := schemaInput.isSome || options.schemaFile.isSome)
    | .loadLibrary f => reportLibraryLoad level schemaSource (!params.isEmpty) f fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .routineProperties cmd => reportRoutineProperties level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .alterObject cmd => reportAlterObject level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .ownedCommand cmd => reportOwnership level schemaSource (!params.isEmpty) cmd fuel
    | .extendedPrivileges cmd => reportExtendedPrivileges level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .objectPrivileges cmd => reportPrivileges level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .roleDDL cmd => reportRoleWithPrerequisites level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .enumDDL cmd => reportEnum level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .schemaElements h es => reportSchemaElements level schemaSource h es fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .createSchema cmd => reportCreateSchema level schemaSource cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .view cmd => reportView level profile catalog schemaSource cmd fuel
    | .createAssertion a => reportAssertion level a
    | .guc cmd => reportGuc level cmd options.gucState params fuel
    | .twoPhase cmd => reportTwoPhase level cmd schemaSource options.transactionState fuel
    | .transaction cmd => reportTransaction level cmd options.transactionState fuel
    | .atomicRoutine d steps => reportAtomic level profile catalog schemaSource options.transactionState (!params.isEmpty) d steps fuel
    | .routine definition => reportUnregisteredRoutine options.postgresTyped source level profile catalog schemaSource options.transactionState (!params.isEmpty) definition fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .doBlock body =>
      let caller ← plCaller schemaSource options.transactionState
      let checked : Except SelectContract.Failure Bool := do
        let ctx ← caller
        let _ ← PLpgSQL.check profile fuel body catalog ctx
        return plCatalogStable ctx body
      if let .error (.unsupported issue) := checked then
        if let .ok ctx := caller then
          if ["plpgsql_record_assignment","plpgsql_row_type"].contains issue.code && (schemaInput.isSome || options.schemaFile.isSome) &&
              options.transactionState.isNone && params.isEmpty && profile == .basicV37 && fuel == 1024 then
            if let some cert := PLpgSQL.CompositeInto.check? schemaSource (ctx.anonymous catalog) body then
              return ← reportCompositeInto level cert
          if (schemaInput.isSome || options.schemaFile.isSome) && options.transactionState.isNone &&
              params.isEmpty && catalog.isEmpty && profile == .basicV37 && fuel == 1024 then
            if let some answer ← reportDeclarationLookup level schemaSource body then return answer
            if issue.code == "plpgsql_local_type" then
              if let some answer ← reportInlineType level schemaSource source body then return answer
              if let some pending := PLpgSQL.ResolvedLocals.pending? schemaSource (.doBlock body) then
                return ← report level "unsupported" none (some issue) (profileName := some PLpgSQL.profileName)
                  (extraFields := [("staticContract",pending)])
              if let some cert := PLpgSQL.ResolvedLocals.inline? schemaSource body then
                return ← reportResolvedLocal level cert.result true
              if let some c := PLpgSQL.NominalInvocation.checkInline? source body schemaSource issue.code then
                return ← reportNominalInvocation level c (diagnosticJson issue) true
              if let some cert := PLpgSQL.CompositeInto.check? schemaSource (ctx.anonymous catalog) body then
                return ← reportCompositeInto level cert
            if let some answer ← reportLocaleBody level issue body schemaSource then return answer
            if let some answer ← reportSuppliedDynamic level issue body schemaSource then return answer
            if let some cert := PLpgSQL.ClosedQuery.inline? schemaSource body issue.code then
              return ← reportClosedEntry level cert.result true (some (body,issue.code))
            if let some cert := PLpgSQL.SourceEntry.inline? body schemaSource issue.code then
              return ← reportSourceInline level cert.val
          if issue.code == "system_column" && fuel == 1024 then
            if let some contract := PLpgSQL.heapReview? profile (ctx.anonymous catalog) body then
              return ← report level "unsupported" none (some issue) (profileName := statementProfile)
                (extraFields := [("staticContract",contract.report)])
          if issue.code == "plpgsql_dynamic_sql" then
            if let some evidence := PLpgSQL.CommandArguments.inline? profile catalog ctx body schemaSource fuel then
              let fields := [("dynamicCommandBinding",toJson "locals")]
              if let some diag := evidence.diagnostic then
                return ← report level "invalid" none (some diag) (profileName := statementProfile)
                  (externalConditions := boundCommandConditions) (extraFields := fields)
              return ← report level "valid" (some []) none (plCatalogStable ctx evidence.bound) (some []) statementProfile
                boundCommandConditions (extraFields := fields)
          if let some outcome := PLpgSQL.CatalogInvocation.decideInline schemaSource source body
              profile catalog ctx fuel issue.code then
            match outcome with
            | .ok condition => return ← report level "valid" (some []) none true (some []) statementProfile [condition]
            | .error d => return ← report level "invalid" none (some d) (profileName := statementProfile)
      match checked with
      | .ok unchanged =>
        report level "valid" (some []) none unchanged (some []) statementProfile
          ["Built-in plpgsql, variable_conflict=error unless the block overrides it, default collation for PL variables, and stable ordinary table metadata. Runtime row counts, strict INTO outcomes, portal availability and scrollability, privileges and expression evaluation are external.", plExecutionConditions]
      | .error (.invalid d) => report level "invalid" none (some d) (profileName := statementProfile)
      | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := statementProfile)
      | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := statementProfile)
    | .utility command => reportUtility level command fuel
    | .prepared command => reportPrepared level profile catalog options.preparedState source command (!params.isEmpty) fuel
    | .truncate command =>
      if let .error message := TruncateContract.checkSnapshotFields schemaSource then
        return ← report level "unsupported" none (some ⟨"truncate_catalog", message⟩) (profileName := statementProfile)
      match TruncateContract.check profile catalog params command fuel with
      | .ok cert =>
        let targets := cert.targets.map fun key =>
          Lean.Json.mkObj [("schema", toJson key.schema), ("name", toJson key.name)]
        report level "valid" (some []) none true (some []) statementProfile
          ["Closed snapshot of ordinary standalone user tables, with resolved visibility, no foreign keys, partitions or inheritance edges.",
           "Table and sequence privileges, locks, triggers, row contents, owned sequence values and execution are external."]
          (extraFields := [("targetTables", toJson targets),
            ("identityMode", toJson (if command.restartIdentity then "restart" else "continue")),
            ("dropBehavior", toJson (if command.cascade then "cascade" else "restrict"))])
      | .error (.invalid d) => report level "invalid" none (some d) (profileName := statementProfile)
      | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := statementProfile)
      | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := statementProfile)
    | .explain opts query =>
      match ExplainContract.check profile catalog params opts query fuel with
      | .ok certificate => reportExplainedQuery level certificate.output
      | .error (.invalid d) => report level "invalid" none (some d) (profileName := statementProfile)
      | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := statementProfile)
      | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := statementProfile)
    | .query query => reportQueryContract level profile catalog params schemaSource query fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .merge _ | .insert _ | .update _ | .delete _ =>
      if let some code ← reportCatalogStatement? level profile catalog params schemaSource statement fuel then return code
      reportBaseMutation level profile catalog params statement fuel
    | .createTable _ | .alterTable .. | .dropTable .. =>
      -- An omitted schema is not a closed empty namespace. Even in a plain
      -- supplied catalog a pg_catalog name needs explicit resolution.
      let stockName := match statement with
        | .alterTable n _ | .dropTable n _ _ => InitialCatalog.relationNames.contains n
        | _ => false
      let closedTargets := !stockName && (schemaInput.isSome || options.schemaFile.isSome) &&
        (Lean.Json.parse schemaSource >>= Lean.Json.getObj?).toOption.any (fun fields =>
          fields.toList.all fun field => ["tables","collations","rawModeVariables"].contains field.1)
      match DDLContract.check profile catalog params statement fuel closedTargets with
      | .ok certificate =>
        report level "valid" (some []) none (catalog == certificate.outputCatalog) (some []) statementProfile
          ["Closed snapshot of standalone base tables and named key indexes; no external dependencies or namespace objects.",
           "Privileges, locks, concurrent DDL, physical attribute capacity and execution are external."]
          (some (ddlCatalogJson certificate.outputCatalog schemaSource))
      | .error (.invalid d) => report level "invalid" none (some d) (profileName := statementProfile)
      | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := statementProfile)
      | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := statementProfile)
  else
    let params ← match Advanced.parseParameterTypes (options.parameterTypes.getD "") with
      | .ok params => pure params
      | .error error => return ← report level "rejected" none (some ⟨"environment.parameters", error⟩) (profileName := statementProfile)
    match statement with
    | .mutationTree tree =>
      let collations ← match Advanced.decodeCollationEnvJson schemaSource with
        | .ok cs => pure cs
        | .error e => return ← report level "rejected" none (some ⟨"environment.collations.decode",e⟩) (profileName := statementProfile)
      let exact ← match Assurance.parseContractParameterTypes (options.parameterTypes.getD "") with
        | .ok ps => pure ps
        | .error e => return ← report level "rejected" none (some ⟨"environment.parameters",e⟩) (profileName := statementProfile)
      reportMutationTargets level (SelectContract.Profile.basicV37.withCollations collations) catalog exact tree fuel
    | .withStatement cmd =>
      let collations ← match Advanced.decodeCollationEnvJson schemaSource with
        | .ok collations => pure collations
        | .error err => return ← report level "rejected" none (some ⟨"environment.collations.decode", err⟩) (profileName := statementProfile)
      let exact ← match Assurance.parseContractParameterTypes (options.parameterTypes.getD "") with
        | .ok exact => pure exact
        | .error err => return ← report level "rejected" none (some ⟨"environment.parameters", err⟩) (profileName := statementProfile)
      reportWith level (SelectContract.Profile.basicV37.withCollations collations) catalog exact schemaSource cmd fuel
    | .transactionControl cmd => reportControl level catalog schemaSource cmd fuel
    | .cursor cmd =>
      let collations ← match Advanced.decodeCollationEnvJson schemaSource with
        | .ok cs => pure cs
        | .error msg => return ← report level "rejected" none (some ⟨"environment.collations.decode", msg⟩) (profileName := statementProfile)
      let exact ← match Assurance.parseContractParameterTypes (options.parameterTypes.getD "") with
        | .ok ps => pure ps
        | .error msg => return ← report level "rejected" none (some ⟨"environment.parameters", msg⟩) (profileName := statementProfile)
      reportCursor (schemaInput.isSome || options.schemaFile.isSome) level (SelectContract.Profile.basicV37.withCollations collations) catalog exact schemaSource source (options.parameterTypes.getD "") cmd fuel
    | .atomicRoutine d steps =>
      let profile ← match SelectContract.decodeProfileJson schemaSource with
        | .ok cs => pure cs
        | .error err => return ← report level "rejected" none (some ⟨"environment.decode",err⟩) (profileName := statementProfile)
      reportAtomic level profile catalog schemaSource
        options.transactionState (!params.isEmpty) d steps fuel
    | .routine definition =>
      let profile ← match SelectContract.decodeProfileJson schemaSource with
        | .ok cs => pure cs
        | .error err => return ← report level "rejected" none (some ⟨"environment.decode",err⟩) (profileName := statementProfile)
      reportUnregisteredRoutine options.postgresTyped source level profile catalog schemaSource
        options.transactionState (!params.isEmpty) definition fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .doBlock body =>
      let caller ← plCaller schemaSource options.transactionState
      let checked : Except SelectContract.Failure Bool := do
        let ctx ← caller
        let coll ← (Advanced.decodeCollationEnvJson schemaSource).mapError (SelectContract.invalid "environment.collations.decode")
        let _ ← PLpgSQL.check (SelectContract.Profile.basicV37.withCollations coll) fuel body catalog ctx
        return plCatalogStable ctx body
      if let .error (.unsupported issue) := checked then
        if let .ok ctx := caller then
          if let .ok coll := Advanced.decodeCollationEnvJson schemaSource then
            if ["plpgsql_record_assignment","plpgsql_row_type"].contains issue.code && (schemaInput.isSome || options.schemaFile.isSome) &&
                options.transactionState.isNone && params.isEmpty && SelectContract.Profile.basicV37.withCollations coll == .basicV37 && fuel == 1024 then
              if let some cert := PLpgSQL.CompositeInto.check? schemaSource (ctx.anonymous catalog) body then
                return ← reportCompositeInto level cert
            if (schemaInput.isSome || options.schemaFile.isSome) && options.transactionState.isNone &&
                params.isEmpty && catalog.isEmpty && SelectContract.Profile.basicV37.withCollations coll == .basicV37 && fuel == 1024 then
              if let some answer ← reportDeclarationLookup level schemaSource body then return answer
              if issue.code == "plpgsql_local_type" then
                if let some answer ← reportInlineType level schemaSource source body then return answer
                if let some pending := PLpgSQL.ResolvedLocals.pending? schemaSource (.doBlock body) then
                  return ← report level "unsupported" none (some issue) (profileName := some PLpgSQL.profileName)
                    (extraFields := [("staticContract",pending)])
                if let some cert := PLpgSQL.ResolvedLocals.inline? schemaSource body then
                  return ← reportResolvedLocal level cert.result true
                if let some c := PLpgSQL.NominalInvocation.checkInline? source body schemaSource issue.code then
                  return ← reportNominalInvocation level c (diagnosticJson issue) true
                if let some cert := PLpgSQL.CompositeInto.check? schemaSource (ctx.anonymous catalog) body then
                  return ← reportCompositeInto level cert
              if let some answer ← reportLocaleBody level issue body schemaSource then return answer
              if let some answer ← reportSuppliedDynamic level issue body schemaSource then return answer
              if let some cert := PLpgSQL.ClosedQuery.inline? schemaSource body issue.code then
                return ← reportClosedEntry level cert.result true (some (body,issue.code))
              if let some cert := PLpgSQL.SourceEntry.inline? body schemaSource issue.code then
                return ← reportSourceInline level cert.val
            if issue.code == "system_column" && fuel == 1024 then
              if let some contract := PLpgSQL.heapReview? (SelectContract.Profile.basicV37.withCollations coll) (ctx.anonymous catalog) body then
                return ← report level "unsupported" none (some issue) (profileName := (some PLpgSQL.profileName))
                  (extraFields := [("staticContract",contract.report)])
            if issue.code == "plpgsql_dynamic_sql" then
              if let some evidence := PLpgSQL.CommandArguments.inline? (SelectContract.Profile.basicV37.withCollations coll) catalog ctx body schemaSource fuel then
                let fields := [("dynamicCommandBinding",toJson "locals")]
                if let some diag := evidence.diagnostic then
                  return ← report level "rejected" none (some diag) (profileName := (some PLpgSQL.profileName))
                    (externalConditions := boundCommandConditions) (extraFields := fields)
                return ← report level "checked" (some []) none (plCatalogStable ctx evidence.bound) (some []) (some PLpgSQL.profileName)
                  boundCommandConditions (extraFields := fields)
            if let some outcome := PLpgSQL.CatalogInvocation.decideInline schemaSource source body
                (SelectContract.Profile.basicV37.withCollations coll) catalog ctx fuel issue.code then
              match outcome with
              | .ok condition => return ← report level "checked" (some []) none true (some []) (some PLpgSQL.profileName) [condition]
              | .error d => return ← report level "rejected" none (some d) (profileName := some PLpgSQL.profileName)
      match checked with
      | .ok unchanged => report level "checked" (some []) none unchanged (some []) (some PLpgSQL.profileName)
      | .error (.invalid d) => report level "rejected" none (some d) (profileName := some PLpgSQL.profileName)
      | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := some PLpgSQL.profileName)
      | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := some PLpgSQL.profileName)
    | .indexDefinition cmd =>
      let collations ← match Advanced.decodeCollationEnvJson schemaSource with
        | .ok cs => pure cs
        | .error msg => return ← report level "rejected" none (some ⟨"environment.collations.decode",msg⟩) (profileName := statementProfile)
      reportIndexDefinition level (SelectContract.Profile.basicV37.withCollations collations) catalog schemaSource cmd fuel
    | .createIndex cmd =>
      let collations ← match Advanced.decodeCollationEnvJson schemaSource with
        | .ok cs => pure cs
        | .error msg => return ← report level "rejected" none (some ⟨"environment.collations.decode", msg⟩) (profileName := statementProfile)
      reportCreateIndex level (SelectContract.Profile.basicV37.withCollations collations) catalog schemaSource cmd fuel (schemaInput.isSome || options.schemaFile.isSome) options.transactionState.isSome
    | .objectRemoval cmd => reportObjectRemoval level schemaSource (!(options.parameterTypes.getD "").isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .routineRemoval cmd => reportRoutineRemoval level schemaSource (!(options.parameterTypes.getD "").isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .prepared command =>
      let profile ← match SelectContract.decodeProfileJson schemaSource with
        | .error msg => return ← report level "rejected" none (some ⟨"environment.collations.decode",msg⟩) (profileName := statementProfile)
        | .ok p => pure p
      reportPrepared level profile catalog options.preparedState source command (!(options.parameterTypes.getD "").isEmpty) fuel
    | .dropRoutine cmd =>
      let collations ← match Advanced.decodeCollationEnvJson schemaSource with
        | .ok cs => pure cs
        | .error msg => return ← report level "rejected" none (some ⟨"environment.collations.decode", msg⟩) (profileName := statementProfile)
      reportDropRoutine level (SelectContract.Profile.basicV37.withCollations collations) catalog schemaSource cmd fuel (!(options.parameterTypes.getD "").isEmpty) (schemaInput.isSome || options.schemaFile.isSome)
    | .procedureCall cmd =>
      let collations ← match Advanced.decodeCollationEnvJson schemaSource with
        | .ok cs => pure cs
        | .error msg => return ← report level "rejected" none (some ⟨"environment.collations.decode", msg⟩) (profileName := statementProfile)
      let exact ← match Assurance.parseContractParameterTypes (options.parameterTypes.getD "") with
        | .ok ps => pure ps
        | .error msg => return ← report level "rejected" none (some ⟨"environment.parameters", msg⟩) (profileName := statementProfile)
      reportProcedureCall level (SelectContract.Profile.basicV37.withCollations collations) catalog exact schemaSource cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .securityLabel cmd => reportSecurityLabel level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .relationSettings cmd => reportRelationSettings level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .schemaMove cmd => reportSchemaMove level schemaSource (!params.isEmpty) cmd fuel
    | .catalogObject cmd => reportCatalogObject level schemaSource options.commentState (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .objectRename cmd => reportRename level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .objectOwner cmd => reportObjectOwner level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .handlerDDL cmd => reportHandler level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .textSearch cmd => reportTextSearch level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .rule cmd => reportRule level catalog schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .createTrigger cmd => reportTrigger level catalog schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .copyCommand cmd => reportCopy level catalog schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .callableDefinition cmd => reportCallableDefinition level schemaSource (!params.isEmpty) cmd fuel
    | .createCollation cmd => reportCreateCollation level schemaSource (!params.isEmpty) cmd fuel
    | .searchDefinition cmd => reportSearchDefinition level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .structuredType cmd => reportStructuredType level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .baseType cmd => reportBaseType level schemaSource (!params.isEmpty) cmd fuel
    | .relationAlteration cmd => reportRelationAlteration level schemaSource (!params.isEmpty) cmd fuel
    | .writtenDomain cmd => reportWrittenDomain level schemaSource (!params.isEmpty) cmd fuel
    | .typeDefinition cmd => reportTypeDefinition level schemaSource (!params.isEmpty) cmd fuel
    | .explainCommand opts child => reportExplainedCommand level catalog schemaSource (options.parameterTypes.getD "") options.preparedState opts child fuel
    | .misplacedInto site target child => misplacedDestination level site target child
    | .selectInto t q =>
      let exact ← match Assurance.parseContractParameterTypes (options.parameterTypes.getD "") with
        | .ok ps => pure ps
        | .error e => return ← report level "rejected" none (some ⟨"environment.parameters",e⟩) (profileName := statementProfile)
      reportSelectInto level catalog exact schemaSource t q fuel
    | .queryInto c => reportQueryInto level schemaSource (!params.isEmpty) c fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .executeInto c => reportExecuteInto level schemaSource (!params.isEmpty) options.preparedState c fuel
    | .materialization cmd => reportMaterialization level schemaSource (!params.isEmpty) cmd fuel
    | .conversionDDL cmd => reportConversion level schemaSource (!params.isEmpty) cmd fuel
    | .extensionDDL cmd => reportExtension level schemaSource (!params.isEmpty) cmd fuel
    | .tablespaceDDL cmd => reportTablespace level schemaSource options.tablespaceState (!params.isEmpty) cmd fuel
    | .commentOn cmd => reportComment level schemaSource options.commentState (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .defaultPrivileges cmd => reportDefaultPrivileges level schemaSource options.sequenceState (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .sequenceDDL cmd => reportSequence level catalog schemaSource options.sequenceState (!params.isEmpty) cmd fuel
    | .databaseDDL cmd => reportDatabase level schemaSource (!params.isEmpty) cmd fuel
    | .statistics cmd =>
      match Advanced.decodeCollationEnvJson schemaSource with
      | .ok collations => reportStatistics level (SelectContract.Profile.basicV37.withCollations collations) catalog schemaSource (!params.isEmpty) cmd fuel
      | .error err => report level "rejected" none (some ⟨"environment.collations.decode",err⟩) (profileName := statementProfile)
    | .rowPolicy cmd =>
      match Advanced.decodeCollationEnvJson schemaSource with
      | .ok collations => reportPolicy level (SelectContract.Profile.basicV37.withCollations collations) catalog schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
      | .error err => report level "rejected" none (some ⟨"environment.collations.decode",err⟩) (profileName := statementProfile)
    | .systemConfig cmd => reportSystemConfig level schemaSource (!params.isEmpty) options.transactionState cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .eventTrigger cmd => reportEventTrigger level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .replicationDDL cmd => reportReplication level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .operatorObject cmd => reportOperatorObject level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .writtenOpFamily cmd => reportOperatorFamilyDefinition level schemaSource (!params.isEmpty) cmd fuel
    | .opFamily cmd => reportOpFamily level schemaSource (!params.isEmpty) cmd fuel
    | .foreignTable cmd => reportForeignTable level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .foreignDDL cmd => reportForeign level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .indexMaintenance cmd => reportIndexMaintenance level schemaSource options.transactionState (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .maintenance cmd => reportMaintenance level schemaSource options.transactionState (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .refreshCollation ref => reportCollationVersion level schemaSource (!params.isEmpty) ref fuel
    | .routineDeclaration r | .quotedRoutine r _ => reportLanguageRoutine level schemaSource (!params.isEmpty) catalog options.transactionState (.inl r) fuel (supplied := schemaInput.isSome || options.schemaFile.isSome)
    | .doOptions opts => reportLanguageRoutine level schemaSource (!params.isEmpty) catalog options.transactionState (.inr opts) fuel (supplied := schemaInput.isSome || options.schemaFile.isSome)
    | .loadLibrary f => reportLibraryLoad level schemaSource (!params.isEmpty) f fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .routineProperties cmd => reportRoutineProperties level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .alterObject cmd => reportAlterObject level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .ownedCommand cmd => reportOwnership level schemaSource (!params.isEmpty) cmd fuel
    | .extendedPrivileges cmd => reportExtendedPrivileges level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .objectPrivileges cmd => reportPrivileges level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .roleDDL cmd => reportRoleWithPrerequisites level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .enumDDL cmd => reportEnum level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .schemaElements h es => reportSchemaElements level schemaSource h es fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .createSchema cmd => reportCreateSchema level schemaSource cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .view cmd =>
      match Advanced.decodeCollationEnvJson schemaSource with
      | .ok collations => reportView level (SelectContract.Profile.basicV37.withCollations collations) catalog schemaSource cmd fuel
      | .error err => report level "rejected" none (some ⟨"environment.collations.decode", err⟩) (profileName := statementProfile)
    | .createAssertion a => reportAssertion level a
    | .twoPhase cmd => reportTwoPhase level cmd schemaSource options.transactionState fuel
    | .transaction cmd => reportTransaction level cmd options.transactionState fuel
    | .utility command => reportUtility level command fuel
    | .query query =>
      let aggregate := AggregateContract.decoratedQuery query && AggregateContract.handles query
      if aggregate || (WindowContract.needsBinding query && WindowContract.handles query) then
        let .ok exact := Assurance.parseContractParameterTypes (options.parameterTypes.getD "")
          | return ← report level "rejected" none (some ⟨"environment.parameters","Invalid external parameter declarations"⟩)
        let profile ← match SelectContract.decodeProfileJson schemaSource with
          | .ok cs => pure cs
          | .error msg => return ← report level "rejected" none (some ⟨"environment.collations.decode",msg⟩)
        if aggregate then return ← reportAggregate level profile catalog exact query fuel
        return ← reportWindow level profile catalog exact query fuel
      if WindowContract.handles query then
        if let .ok exact := Assurance.parseContractParameterTypes (options.parameterTypes.getD "") then
          if let .ok profile := SelectContract.decodeProfileJson schemaSource then
            if WindowContract.refinesExpanded profile catalog exact query fuel then
              return ← reportWindow level profile catalog exact query fuel
      let expanded := Assurance.checkExpanded catalog params query fuel
      -- VALUES and some cast targets are outside the coarse family checker.
      -- Only reuse a zero-slot failure reached in the independent traversal.
      -- A missing source or type can fail before binding the target.
      if let .rejected d := expanded then
        if d.code == "expanded.rejected" &&
            (Advanced.queryParameters fuel query).contains (.numbered 0) then
          if let .ok exact := Assurance.parseContractParameterTypes (options.parameterTypes.getD "") then
            if let .ok p := SelectContract.decodeProfileJson schemaSource then
              if let .invalid issue := Assurance.checkContract p catalog exact query fuel then
                if issue.code == "postgresql.42P02" then
                  return ← report level "rejected" none (some issue) (profileName := some p.name)
      -- A family-level success can hide an ambiguous catalog call. For
      -- example, smallint fits both integer and bigint inputs to to_hex.
      -- Retry in the supplied environment so column bindings are preserved.
      let catalogCall := anyScalarCall (fun path =>
        (SelectContract.builtinName path).any fun n => !(SelectContract.exactBuiltinCatalog n).isEmpty)
        fuel (toJson query)
      let retry := ((schemaInput.isSome || options.schemaFile.isSome) && collatedLogical query) ||
        ((expanded matches .rejected _) && exactProjectionRetry query fuel)
      if catalogCall || retry then
        if let .ok exact := Assurance.parseContractParameterTypes (options.parameterTypes.getD "") then
          if let .ok p := SelectContract.decodeProfileJson schemaSource then
            match Assurance.checkContract p catalog exact query fuel with
            | .valid cert =>
              return ← report level "checked" (some (cert.output.map contractColumnJson)) none true
                (some (cert.output.map fun c => c.collation.map CollationId.label))
                (some SelectContract.Profile.basicV37.name)
            | .invalid diag =>
              -- A table-only relation lookup is inconclusive for stock
              -- tables. Let their own checker resolve the column OIDs.
              if retry || diag.code.startsWith "postgresql." then
                return ← report level "rejected" none (some diag) (profileName := some SelectContract.Profile.basicV37.name)
            | _ => pure ()
      if (schemaInput.isSome || options.schemaFile.isSome) &&
          (expanded matches .rejected _) && physicalCandidate query then
        if let .ok exact := Assurance.parseContractParameterTypes (options.parameterTypes.getD "") then
          if let .ok p := SelectContract.decodeProfileJson schemaSource then
            if let .unsupported d := Assurance.checkContract p catalog exact query fuel then
              if let some reply ← reportPhysical? level p catalog exact schemaSource query fuel d then
                return reply
      if (schemaInput.isSome || options.schemaFile.isSome) &&
          (!query.ctes.isEmpty || !query.locking.isEmpty ||
            ((DerivedQuery.lateral? query).isSome && (expanded matches .rejected _))) then
        if let .ok exact := Assurance.parseContractParameterTypes (options.parameterTypes.getD "") then
          if let .ok p := SelectContract.decodeProfileJson schemaSource then
            if let .unsupported diagnostic := Assurance.checkContract p catalog exact query fuel then
              if let some reply ← reportCycleType? level catalog schemaSource query diagnostic then return reply
              if let some reply ← reportDerivedQuery? level p catalog exact schemaSource query fuel diagnostic then
                return reply
      match expanded with
      | .checked certificate => report level "checked" (some (certificate.output.map expandedColumnJson)) none true
      | .rejected diagnostic =>
        if (schemaInput.isSome || options.schemaFile.isSome) &&
            (NestedAggregateContract.hasLink query || CorrelatedContract.handles query) then
          if let .ok exact := Assurance.parseContractParameterTypes (options.parameterTypes.getD "") then
            if let .ok p := SelectContract.decodeProfileJson schemaSource then
              if NestedAggregateContract.hasLink query then
                if let some r ← reportNestedAggregate? level p catalog exact query fuel then return r
              if CorrelatedContract.handles query then
                match CorrelatedContract.check p catalog exact query fuel with
                | .ok c =>
                  return ← report level "checked" (some (c.output.map contractColumnJson)) none true
                    (some (c.output.map (fun col => col.collation.map CollationId.label))) CorrelatedContract.profileName
                    ["EXISTS targets and predicates bind in the nearest scope. Row counts remain execution dependent."]
                | .error (.invalid d) =>
                  if ["postgresql.42804","postgresql.42P10"].contains d.code then
                    return ← report level "rejected" none (some d) (profileName := some CorrelatedContract.profileName)
                | .error (.unsupported d) =>
                  if d.code == "whole_row_function" && (SuppliedSubquery.field? query).isSome then
                    return ← report level "unsupported" none (some d) (profileName := some CorrelatedContract.profileName)
                | _ => pure ()
        -- ParameterEnv in the expanded checker has already erased exact
        -- type identities. Retry with the original declarations, including
        -- nullability. A truncated list must still fail parameter lookup.
        if !params.isEmpty && Advanced.predicateRequiresDescriptor diagnostic.message then
          if let .ok exact := Assurance.parseContractParameterTypes (options.parameterTypes.getD "") then
            if let .ok profile := SelectContract.decodeProfileJson schemaSource then
              match Assurance.expandedPredicateOutput profile catalog exact query fuel ⟨diagnostic.message⟩ with
              | .ok cols => return ← report level "checked" (some (cols.map expandedColumnJson)) none true
              | .error e =>
                if e.message == "advanced validation depth exhausted" then
                  return ← report level "inconclusive" none (some ⟨"resource.depth",e.message⟩)
        let deferred := diagnostic.message == Advanced.rangeRequiresDescriptor || (match
          Advanced.checkQueryFuel fuel catalog.toSchema params [] query with
          | .error e => e.message == Advanced.rangeRequiresDescriptor | .ok _ => false)
        if deferred then
          let .ok exact := Assurance.parseContractParameterTypes (options.parameterTypes.getD "")
            | return ← report level "rejected" none (some diagnostic)
          let profile ← match SelectContract.decodeProfileJson schemaSource with
            | .ok cs => pure cs
            | .error msg => return ← report level "rejected" none (some ⟨"environment.collations.decode",msg⟩)
          match Assurance.expandedRangeOutput profile catalog exact query fuel with
          | .ok cols => report level "checked" (some (cols.map expandedColumnJson)) none true
          | .error (.invalid d) => report level "rejected" none (some d)
          | .error (.unsupported d) =>
            report level (if d.code == "database_reference" then "unsupported" else "rejected") none (some d)
          | .error (.inconclusive d) => report level "inconclusive" none (some d)
        else report level "rejected" none (some diagnostic)
      | .inconclusive diagnostic => report level "inconclusive" none (some diagnostic)
    | _ =>
      if options.maxDepth.isSome then
        return ← report level "unsupported" none
          (some ⟨"coverage.statement-budget", "custom --max-depth is available for SELECT only"⟩)
      match Advanced.checkStatementDetailed catalog params statement with
      | .ok result =>
        report level "checked" (some (result.outputTypes.map (fun type => expandedColumnJson ⟨"", type⟩)))
      | .error error =>
          if error.message == "advanced validation depth exhausted" then
            report level "inconclusive" none (some ⟨"resource.depth", error.message⟩)
          else report level "rejected" none (some ⟨"expanded.rejected", error.message⟩)

deriving instance Lean.ToJson for InitialCatalog.Access.Row
deriving instance Lean.ToJson for InitialCatalog.Access.Output
deriving instance Lean.ToJson for InitialCatalog.Replication.PublisherPlan
deriving instance Lean.ToJson for InitialCatalog.Operators.Output, InitialCatalog.OperatorDDL.Added
deriving instance Lean.ToJson for InitialCatalog.Descriptions.Change
deriving instance Lean.ToJson for InitialCatalog.Objects.Grant, InitialCatalog.Objects.Change
instance : Lean.ToJson InitialCatalog.Objects.Row where
  toJson r := Lean.Json.mkObj ([("skipped",toJson r.skipped),("kind",toJson r.kind),
    ("name",toJson r.name),("detail",toJson r.detail)] ++
    (if r.initOptions.isEmpty then []
     else if r.kind == "parser" || r.kind == "template" then [("methods",toJson r.initOptions)]
     else [("initOptions",toJson r.initOptions)]))
deriving instance Lean.ToJson for InitialCatalog.TypeCreation.Created, InitialCatalog.Administration.Effect

private def initialAccess (level : Assurance.Level) (statement : Advanced.Statement)
    (prior : AssuranceReply) : IO (Option AssuranceReply) := do
  let ok := if level == .declarative then "valid" else "checked"
  let bad := if level == .declarative then "invalid" else "rejected"
  let reject := fun profile assumes code => report level bad none
    (some ⟨"postgresql." ++ code,"Object lookup or definition failed in the initial catalog"⟩)
    (profileName := some profile) (externalConditions := assumes)
  if let .opFamily cmd := statement then
    let some r := InitialCatalog.Definitions.decide? (InitialCatalog.Operators.evaluate cmd) | return none
    let profile := OpFamilyContract.profileName
    let assumes := InitialCatalog.Operators.conditions
    match r with
    | .reject code _ => return some (← reject profile assumes code)
    | .accept row _ =>
      return some (← report level ok (some []) none row.skipped (some []) (some profile) assumes
        (extraFields := [("outputOperatorObject",toJson row)]))
  if let .callableDefinition cmd := statement then
    let some r := InitialCatalog.Callable.decide? cmd | return none
    let profile := CallableDefinitionContract.profileName
    let assumes := InitialCatalog.Callable.conditions
    match r with
    | .reject code _ => return some (← reject profile assumes code)
    | .accept row _ =>
      return some (← report level ok (some []) none false (some []) (some profile) assumes
        (extraFields := [("outputCallableDefinitionState",toJson row.after),("aggregateSupportOids",toJson row.extra)]))
  if let some r := InitialCatalog.Definitions.decide? (InitialCatalog.Descriptions.evaluate statement) then
    let profile := InitialCatalog.Objects.profileName
    let assumes := InitialCatalog.Descriptions.conditionsFor statement
    match r with
    | .reject code _ => return some (← reject profile assumes code)
    | .accept change _ =>
      let same := change.before == change.after
      return some (← report level ok (some []) none same (some []) (some profile) assumes
        (extraFields := [("outputInitialDescription",toJson change)]))
  if let some r := InitialCatalog.Objects.change? statement then
    return some (← report level ok (some []) none r.val.unchanged (some [])
      (some InitialCatalog.Objects.profileName) InitialCatalog.Objects.changeConditions
      (extraFields := [("outputInitialChange",toJson r.val)]))
  if let some r := InitialCatalog.Definitions.decide? (InitialCatalog.Objects.evaluate statement) then
    -- Preserve the original catalog certificate when it already settles
    -- a DROP, RENAME or SET SCHEMA on an absent object.
    if (InitialCatalog.analyze statement).isSome then return none
    let profile := InitialCatalog.Objects.profileName
    let assumes := InitialCatalog.Objects.conditionsFor statement
    match r with
    | .reject code _ => return some (← reject profile assumes code)
    | .accept row _ =>
      return some (← report level ok (some []) none row.skipped (some []) (some profile) assumes
        (extraFields := [("outputInitialObject",toJson row)]))
  let some r := InitialCatalog.Access.decide? statement | return none
  let .ok profile := prior.result.getObjVal? "profile" >>= Lean.Json.getStr? | return none
  let assumes := InitialCatalog.Access.conditionsFor statement
  match r with
  | .reject code _ => return some (← reject profile assumes code)
  | .accept row _ =>
    return some (← report level ok (some []) none false (some []) (some profile) assumes
      (extraFields := [("outputInitialPrivileges",toJson row)]))

/-- Only the implicit fresh cluster has closed namespaces and empty user catalogs.
Keep an unresolved command open if a projection does not give a certificate
or an exact PostgreSQL error. -/
private def initialDefinition (level : Assurance.Level) (statement : Advanced.Statement)
    (prior : AssuranceReply) : IO (Option AssuranceReply) := do
  let assumptions := InitialCatalog.Definitions.conditionsFor statement
  let ok := if level == .declarative then "valid" else "checked"
  let bad := if level == .declarative then "invalid" else "rejected"
  let reject := fun profile code => report level bad none
    (some ⟨"postgresql." ++ code,"Object definition failed in the initial catalog"⟩)
    (profileName := some profile) (externalConditions := assumptions)
  if let .sequenceDDL cmd := statement then
    let some r := InitialCatalog.Definitions.decide? (InitialCatalog.Definitions.sequence cmd) | return none
    let profile := SequenceContract.profileName
    match r with
    | .reject code _ => return some (← reject profile code)
    | .accept row _ =>
      return some (← report level ok (some []) none false (some []) (some profile) assumptions
        (extraFields := [("outputSequence",toJson row)]))
  if let .enumDDL cmd := statement then
    let profile := EnumContract.profileName
    if let some ⟨code,_⟩ := InitialCatalog.Definitions.enumRejection? cmd then return some (← reject profile code)
    let .create _ := cmd.edit | return none
    unless cmd.schema.all (· == "public") && cmd.database.isNone do return none
    let snapshot : NominalContract.Snapshot :=
      {searchPath := ["pg_catalog","public"], enums := [], relations := []
       closedNamespaces := ["public"], creationSchema := some "public", database := some "postgres"}
    match EnumContract.check (some snapshot) cmd 1024 with
    | .ok cert =>
      return some (← report level ok (some []) none false (some []) (some profile) assumptions
        (extraFields := [("outputEnumCatalog",EnumContract.outputJson (Lean.Json.mkObj []) cert.output)]))
    | _ => return none
  if statement matches .typeDefinition _ | .writtenDomain _ then
    let domain := match statement with
      | .typeDefinition cmd => WrittenDomainContract.ofTypeDefinition cmd
      | .writtenDomain cmd => some cmd
      | _ => none
    if let some cmd := domain then
      let some state := InitialCatalog.Definitions.domainState cmd | return none
      let profile := WrittenDomainContract.profileName
      match WrittenDomainContract.check state cmd with
      | .ok cert =>
        return some (← report level ok (some []) none false (some []) (some profile) assumptions
          (extraFields := [("outputDomainState",toJson cert.after)]))
      | .error (.rejected code) => return some (← reject profile code)
      | .error (.uncovered _) =>
        let some (.reject code _) := InitialCatalog.Definitions.decide?
          (InitialCatalog.Definitions.domainLookup cmd) | return none
        return some (← reject profile code)
    let .typeDefinition cmd := statement | return none
    let some r := InitialCatalog.Definitions.decide? (InitialCatalog.Definitions.composite cmd) | return none
    let profile := TypeDefinitionContract.profileName
    match r with
    | .reject code _ => return some (← reject profile code)
    | .accept row _ =>
      return some (← report level ok (some []) none false (some []) (some profile) assumptions
        (extraFields := [("outputComposite",toJson row)]))
  unless statement matches .createSchema _ | .schemaElements .. do return none
  let source := (Lean.Json.mkObj [("schemaState",RoleContract.schemaJson InitialCatalog.roleState.schema),
                 ("tableNamespace",toJson (InitialCatalog.tableNamespace false))]).compress
  let result ← match statement with
    | .createSchema cmd => reportCreateSchema level source cmd 1024
    | .schemaElements h es => reportSchemaElements level source h es 1024
    | _ => return none
  let code := result.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?
  if result.exitCode == 0 then return some (withAssumptions result assumptions)
  let .ok diagnostic := code | return none
  let .ok profile := prior.result.getObjVal? "profile" >>= Lean.Json.getStr? | return none
  if let .schemaElements h es := statement then
    if let some proof := InitialCatalog.SchemaChildren.refute? h es then
      return some (← reject profile proof.code)
    if let some cert := InitialCatalog.SchemaChildren.check h es then
      let c := cert.checked
      let views := c.after.views.views.map fun v => Lean.Json.mkObj [
        ("name",toJson v.name),("columns",toJson (v.columns.map (·.name)))]
      return some (← report level ok (some []) none false (some []) (some profile)
        (assumptions ++ InitialCatalog.SchemaChildren.conditions)
        (extraFields := [("schemaCreated",toJson true),("outputNamespaces",SchemaContract.namespacesJson c.header.after),
          ("schemaTables",ddlCatalogJson c.after.tables "{}"),("schemaRegistration",toJson cert.physical.tables),
          ("schemaViews",toJson views),("schemaIndexes",toJson (c.after.indexes.map (·.name)))]))
  match diagnostic with
  | "schema.role" | "schema.authorization" => return some (← reject profile "42704")
  | "schema.reserved" => return some (← reject profile "42939")
  | "schema.duplicate" => return some (← reject profile "42P06")
  | "postgresql.42P15" | "postgresql.42P16" => return some (withAssumptions result assumptions)
  | _ => return none

/-- A body certificate never changes the CREATE result or claims that a
specific unknown string was supplied. Keep a failed explicit family request
open as a whole, even if a separate single command would typecheck. -/
private def dynamicEntry? (script : Bool) (level : Assurance.Level) (source : String)
    (statement : Advanced.Statement) (body : Lean.Json) (creation : AssuranceReply)
    (request : Option Lean.Json) : IO (Option AssuranceReply) := do
  let reason := (body.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
  let finish := fun (answer : AssuranceReply) =>
    if script then {creation with result := creation.result.setObjVal! "bodyAssurance" answer.result}
    else {answer with result := answer.result.setObjVal! "creationAssurance" creation.result}
  if reason == some "plpgsql_dynamic_sql" then
    if let some cert := PLpgSQL.DynamicInvocationContext.certify? source statement request then
      let .ok fields := body.getObj? | return none
      let pending := Lean.Json.obj (fields.erase "creationAssurance")
      let answer ← report level (if level == .declarative then "valid" else "checked")
        (some []) none false (some []) (some RoutineContract.profileName)
        cert.conditions (extraFields := cert.fields pending)
      return some (finish answer)
  if request.isSome then
    let answer ← report level "unsupported" none
      (some ⟨"plpgsql_command_bindings","Expected a supported dynamic frame and a nonempty list of individually verified command environments"⟩)
      (profileName := some RoutineContract.profileName) (extraFields := [("stage",toJson "plpgsql-body")])
    return some (finish answer)
  return none

/-- The supplied-table path assumes installation. For initial declarations
the installation proof must also agree with the separate CREATE result. -/
private def sqlEntry? (level : Assurance.Level) (source : String) (statement : Advanced.Statement)
    (pending : Lean.Json) (creation : Option Lean.Json) : IO (Option AssuranceReply) := do
  let some cert := RoutineContract.EntryFamily.certify? source statement | return none
  if let some result := creation then
    if cert.installation.suppliedSchema then
      let .ok code := result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?
        | return none
      unless code == "postgresql.3F000" do return none
    else
      let .ok row := result.getObjVal? "outputRoutine" | return none
      unless (row.getObjVal? "schema").toOption == some (toJson cert.installation.schema) do return none
  let some fields := cert.fields? pending creation.isNone | return none
  let assumptions := cert.conditions creation.isNone
  if cert.missing then
    return some (← report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql.42P01","The FROM relation is absent at first use of this SQL body"⟩)
      (profileName := some RoutineContract.profileName)
      (externalConditions := assumptions) (extraFields := fields))
  return some (← report level (if level == .declarative then "valid" else "checked")
    (some []) none false (some []) (some RoutineContract.profileName) assumptions (extraFields := fields))

/-- A script checks CREATE first. Direct assurance checks the body first.
A conditional body certificate preserves any unresolved concrete caller. -/
private def initialRegistration (script : Bool) (level : Assurance.Level) (source : String)
    (statement : Advanced.Statement) (reply : AssuranceReply) : IO (Option AssuranceReply) := do
  let pl := match statement with
    | .routine r => (r.body matches .plpgsql _)
    | _ => false
  let prior := if pl && !script then (reply.result.getObjVal? "creationAssurance").toOption else some reply.result
  let some prior := prior | return none
  let reason := prior.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?
  let deferred := match statement with
    | .routine r =>
      reason.toOption == some "routine_polymorphic_invocation" && PostgresScript.rawPolymorphicBody r
    | _ => false
  let some d := (match statement with
    | .routine _ =>
      if deferred || (pl && reason.toOption == some "plpgsql.creation_catalog") then
        Advanced.quotedRoutineHeader? source else none
    | .routineDeclaration d =>
      if reason.toOption == some "language_routine.catalog" then some d else none
    | _ => none) | return none
  let temporary := pl && d.schema == some "pg_temp"
  let external := !pl && d.languages != ["sql"]
  let state := if deferred then
      (InitialCatalog.polymorphicCreation? d).orElse fun _ =>
        RoutineContract.InformationSQL.inventory? d InitialCatalog.initialRoutineState
    else if temporary then InitialCatalog.temporaryPLCreation? d
    else if external then InitialCatalog.externalCreation? d
    else InitialCatalog.creation? d
  let some state := state | return none
  let ctx : StatementContract.Context := {profile := .basicV37, catalog := [], languageRoutines := some state}
  let row ← match PostgresScript.registeredRow? source ctx 1024 with
    | some (.error (.unsupported _)) =>
      unless pl && !temporary do return none
      let some answer := PLpgSQL.InitialValidator.row? source state | return none
      pure answer
    | some row => pure row
    | none =>
      if pl || deferred then return none
      pure ((LanguageRoutineContract.check (some state) d [] 1024).map (·.certificate.row))
  let registered ← reportLanguageRoutine level "{}" false [] none (.inl d) 1024 (some row)
  unless registered.exitCode == 0 || registered.exitCode == 1 do return none
  let conditions := if temporary then
      ["The session can allocate a fresh temporary namespace. The output schema pg_temp denotes its backend-assigned name."]
    else if d.languages == ["c"] then InitialCatalog.cCreationConditions
    else if external then
      ["Only the four stock languages are installed. Internal symbols refer to the stock PostgreSQL binary. Registration checks the link name only. No function invocation or calling convention is certified."]
    else []
  let creation := withAssumptions registered (InitialCatalog.creationConditions ++ conditions)
  let stage := if pl then "plpgsql-creation" else if external then "language-creation" else "sql-creation"
  let result := creation.result.setObjVal! "stage" (toJson stage)
  let result := if temporary then result.setObjVal! "temporaryNamespace" "backend-assigned" else result
  if let some name := LanguageRoutineContract.shellResult? state d then
    if registered.exitCode == 0 then
      let .ok proc := result.getObjVal? "outputRoutine" | return none
      let shell := Lean.Json.mkObj [("schema","public"),("name",toJson name),("defined",false),("allocation","fresh-shell")]
      let allocated := result.setObjVal! "outputRoutine" (proc.setObjVal! "result" shell)
      let array := match d.result with
        | .scalar t | .setOf t => t.name.isArray
        | _ => false
      if array then
        let diff := Lean.Json.mkObj [("release", "REL_16_15"),("grammarSourceCommit", "f0595c3d839debdb140903621c1b44a4f4d86256"),
          ("sourceSqlstate","42704")]
        return some {creation with result := allocated.setObjVal! "arrayShellResolution" diff}
      return some {creation with result := allocated}
  if !pl && !deferred then return some {creation with result}
  let body := if deferred then some (reply.result.setObjVal! "stage" "sql-body")
    else if script then (reply.result.getObjVal? "bodyAssurance").toOption
    else some reply.result
  let some body := body | return none
  if pl then
    if let some response ← dynamicEntry? script level source statement body
        {creation with result} none then return some response
  if deferred && !pl && registered.exitCode == 0 then
    if let some cert := InitialCatalog.ArrayBody.certify? source statement then
      if let some fields := cert.fields? body then
        let answer ← report level (if level == .declarative then "valid" else "checked")
          (some []) none false (some []) (some RoutineContract.profileName)
          cert.conditions (extraFields := fields)
        if !script then return some {answer with result := answer.result.setObjVal! "creationAssurance" result}
        return some {creation with result := result.setObjVal! "bodyAssurance" answer.result}
    if let some cert := RoutineContract.InitialFamily.certify? source statement then
      if let some fields := cert.fields? body then
        let answer ← report level (if level == .declarative then "valid" else "checked")
          (some []) none false (some []) (some RoutineContract.profileName)
          cert.conditions (extraFields := fields)
        if !script then return some {answer with result := answer.result.setObjVal! "creationAssurance" result}
        return some {creation with result := result.setObjVal! "bodyAssurance" answer.result}
  let body := if deferred && !pl && registered.exitCode == 0 then
      match statement with
      | .routine r =>
        match RoutineContract.PolymorphicFamily.report? r with
        | some family => body.setObjVal! "polymorphicFamily" family
        | none => body
      | _ => body
    else body
  let body := if deferred && !pl then
      match statement with
      | .routine r =>
        let fail := (result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        match RoutineContract.Invocation.supplement? r (registered.exitCode == 0) fail with
        | some fact => body.setObjVal! "independentBody" fact
        | none => body
      | _ => body
    else body
  if deferred && !pl then
    if let some answer ← sqlEntry? level source statement body (some result) then
      if !script then return some {answer with result := answer.result.setObjVal! "creationAssurance" result}
      return some {creation with result := result.setObjVal! "bodyAssurance" answer.result}
  if pl && !temporary && registered.exitCode == 0 &&
      (body.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption == some "plpgsql_query_shape" then
    if let .routine r := statement then
      if let some cert := PLpgSQL.ScalarQueries.check? r none then
        let answer ← report level (if level == .declarative then "invalid" else "rejected")
          none (some cert.result.diagnostic) (profileName := some RoutineContract.profileName)
          (externalConditions := InitialCatalog.creationConditions ++ PLpgSQL.ScalarQueries.conditions)
          (extraFields := ("stage",toJson "plpgsql-body") :: cert.fields)
        if !script then return some {answer with result := answer.result.setObjVal! "creationAssurance" result}
        return some {creation with result := result.setObjVal! "bodyAssurance" answer.result}
  if pl && !temporary && registered.exitCode == 0 &&
      (body.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption == some "routine_property" then
    if let .routine r := statement then
      if let some denied := RoutineContract.LocalSettings.denied? r [] {} state then
        let answer ← report level (if level == .declarative then "invalid" else "rejected")
          none (some denied.issue) (profileName := some RoutineContract.profileName)
          (externalConditions := InitialCatalog.creationConditions ++ RoutineContract.LocalSettings.conditions)
          (extraFields := ("stage",toJson "plpgsql-body") :: denied.fields)
        if !script then return some {answer with result := answer.result.setObjVal! "creationAssurance" result}
        return some {creation with result := result.setObjVal! "bodyAssurance" answer.result}
      if let some cert := RoutineContract.LocalSettings.check? r [] {} (some state) then
        let answer ← report level (if level == .declarative then "valid" else "checked")
          (some []) none false (some []) (some RoutineContract.profileName)
          (InitialCatalog.creationConditions ++ RoutineContract.LocalSettings.conditions)
          (extraFields := ("stage",toJson "plpgsql-body") :: cert.fields)
        if !script then return some {answer with result := answer.result.setObjVal! "creationAssurance" result}
        return some {creation with result := result.setObjVal! "bodyAssurance" answer.result}
  if !script then return some {reply with result := body.setObjVal! "creationAssurance" result}
  return some {creation with result := result.setObjVal! "bodyAssurance" body}

private def entryFlowReply (script : Bool) (level : Assurance.Level) (reply : AssuranceReply)
    (body : Lean.Json) (o : PLpgSQL.EntryFlow.Outcome) (temporary := false) : IO AssuranceReply := do
  let .ok profile := body.getObjVal? "profile" >>= Lean.Json.getStr? | return reply
  let .ok prior := body.getObjVal? "diagnostic" | return reply
  let fields := [("entryFlow",o.describe prior)]
  let conditions := if temporary then
      ["Fresh PostgreSQL 16.15 database with stock PL/pgSQL, bootstrap access, default settings and search path, no hooks, sufficient resources and a newly allocated temporary namespace.",o.condition]
    else ["Fresh PostgreSQL 16.15 database with stock PL/pgSQL, bootstrap access, default settings and search path, no hooks or preexisting user or session objects. Use the qualified public function, sufficient resources and only the specified additional environment.",o.condition]
  let answer ← match o.diagnostic with
    | some d =>
      report level (if level == .declarative then "invalid" else "rejected")
        none (some d) (profileName := some profile) (externalConditions := conditions) (extraFields := fields)
    | none =>
      report level (if level == .declarative then "valid" else "checked")
        (some []) none false (some []) (some profile) conditions (extraFields := fields)
  let result := answer.result.setObjVal! "stage" "plpgsql-body"
  if script then return {reply with result := reply.result.setObjVal! "bodyAssurance" result}
  let .ok creation := reply.result.getObjVal? "creationAssurance" | return reply
  return {answer with result := result.setObjVal! "creationAssurance" creation}

/-- Require an independent registration proof for the argument plan. The
unbound caller can describe another layout or stricter domain constraints.
Never transfer its observed SQLSTATE to the installed call. -/
private def installedArgument? (source : String) (r : Advanced.Routine) (reason : Option String) :
    Option (Lean.Json × Lean.Json × List String) := do
  let caller ← match reason with
    | some "routine_signature" => PLpgSQL.InputBinding.report? source (.routine r)
    | some "routine_plpgsql_arguments" => PLpgSQL.ValueEntry.report? source (.routine r)
    | _ => none
  if let some ⟨parsed,c⟩ := PLpgSQL.DomainEntry.certify? source then
    guard (parsed == r)
    return (c.entry.report,caller,c.conditions)
  if let some ⟨parsed,c⟩ := PLpgSQL.CompositeArgument.certify? source then
    guard (parsed == r)
    return (c.entry.report,caller,c.conditions)
  let ⟨parsed,c⟩ ← PLpgSQL.ScalarArgument.certify? source
  guard (parsed == r)
  return (c.entry.report,caller,c.conditions)

/-- Recover the caller independently of the proposed installation. A
trigger can have both a descriptor obligation from the direct checker
and a conditional transfer from the typed script. Preserve both. -/
private def installedBody (level : Assurance.Level) (profile : String) (prior caller entry : Lean.Json)
    (conditions : List String) (diagnostic : Option SelectContract.Diagnostic) : IO (Option AssuranceReply) := do
  let .ok obj := prior.getObj? | return none
  let fact := (obj.get? "independentBody").toList.map fun f => ("independentBody", f)
  let pending := (Lean.Json.obj (obj.erase "creationAssurance")).setObjVal! "staticContract" caller
  let direct := (obj.get? "staticContract").filter (· != caller)
  let fields := [("stage",toJson "plpgsql-body"),("installedBody",entry),
    ("invocationAssurance",pending)] ++ fact ++ direct.toList.map (fun c => ("directContract",c))
  let status := if diagnostic.isSome then (if level == .declarative then "invalid" else "rejected")
    else if level == .declarative then "valid" else "checked"
  return some (← report level status (diagnostic := diagnostic)
    (profileName := some profile) (externalConditions := conditions) (extraFields := fields))

private def installedRoutine? (source : String) (r : Advanced.Routine) (reason rejected : Option String) :
    Option (Lean.Json × Lean.Json × List String × Option SelectContract.Diagnostic) := do
  if rejected == some "postgresql.3F000" then
    let ⟨parsed,c⟩ ← PLpgSQL.SchemaEntry.certify? source
    guard (parsed == r && reason == some c.reason)
    let caller ← match c.action with
      | .fallthrough f =>
        -- Nonempty silent programs have a transfer obligation but no
        -- separate defect fact. Preserve that caller without inventing one.
        PLpgSQL.LocalEntry.report? (.routine r) <|> some f.program.program.report
      | _ => PLpgSQL.SiteEntry.report? (.routine r)
    let diagnostic := c.issue.map fun code =>
      (⟨"postgresql." ++ code, if code == "2F005" then "The fired trigger reaches its end without RETURN."
        else if code == "42703" then "PL/pgSQL has no field datum for this unquoted NEW field."
        else "The first CREATE EXTENSION finds the extension already installed."⟩ : SelectContract.Diagnostic)
    return (caller,c.report,c.conditions,diagnostic)
  guard (rejected == some "postgresql.42704" && reason == some "routine_signature")
  let ⟨parsed,c⟩ ← PLpgSQL.DiagnosticTarget.certify? source
  guard (parsed == r)
  let caller ← PLpgSQL.InputBinding.report? source (.routine r)
  let message := if c.shadowed then "A visible parameter shadows a GET DIAGNOSTICS keyword."
    else "GET DIAGNOSTICS requires a scalar target."
  return (caller,c.report,c.conditions,some ⟨"postgresql.42601",message⟩)

/-- Keep the initial registration error and the original caller. Only
judge an invocation after checking that the same source installs with
the indicated type bindings in a separate catalog. -/
private def installedEntryReply? (script : Bool) (level : Assurance.Level) (source : String)
    (r : Advanced.Routine) (reason rejected : Option String) (reply : AssuranceReply)
    (detail : Lean.Json) : IO (Option AssuranceReply) := do
  let .ok profile := detail.getObjVal? "profile" >>= Lean.Json.getStr? | return none
  if let some (caller,entry,conditions,diagnostic) := installedRoutine? source r reason rejected then
    let some answer ← installedBody level profile detail caller entry conditions diagnostic | return none
    if script then return some {reply with result := reply.result.setObjVal! "bodyAssurance" answer.result}
    let .ok creation := reply.result.getObjVal? "creationAssurance" | return none
    return some {answer with result := answer.result.setObjVal! "creationAssurance" creation}
  unless rejected == some "postgresql.42704" do return none
  let .ok prior := detail.getObj? | return none
  let some fact := prior.get? "independentBody" | return none
  let (field,contract,conditions,diagnostic) ←
    if let some (entry,contract,conditions) := installedArgument? source r reason then
      pure (("argumentEntry",entry), contract, conditions, (none : Option SelectContract.Diagnostic))
    else match reason with
      | some "routine_signature" =>
        let some cert := PLpgSQL.SignatureEntry.certify? source | return none
        unless cert.routine == r do return none
        pure (("signatureEntry",cert.report), InitialCatalog.SignatureObligation.describe cert.pending,
          cert.conditions, (none : Option SelectContract.Diagnostic))
      | some "routine_plpgsql_arguments" =>
        let some ⟨parsed,cert⟩ := PLpgSQL.CompositeReturn.certify? source | return none
        unless parsed == r do return none
        let some contract := cert.stock.report? | return none
        let diagnostic := cert.entry.issue.map fun code =>
          (⟨"postgresql." ++ code,
            "The named composite call fails under the displayed result descriptor and relation inventory."⟩ :
            SelectContract.Diagnostic)
        pure (("compositeReturn",cert.report), contract, cert.conditions, diagnostic)
      | _ => return none
  let pending := (Lean.Json.obj (prior.erase "creationAssurance")).setObjVal! "staticContract" contract
  let fields := [("stage",toJson "plpgsql-body"), field,
    ("independentBody",fact), ("invocationAssurance",pending)]
  let status := if diagnostic.isSome then (if level == .declarative then "invalid" else "rejected")
    else if level == .declarative then "valid" else "checked"
  let answer ← report level status (diagnostic := diagnostic)
    (profileName := some profile) (externalConditions := conditions) (extraFields := fields)
  if script then return some {reply with result := reply.result.setObjVal! "bodyAssurance" answer.result}
  let .ok creation := reply.result.getObjVal? "creationAssurance" | return none
  return some {answer with result := answer.result.setObjVal! "creationAssurance" creation}

private def initialPLBody (script : Bool) (level : Assurance.Level) (source : String) (statement : Advanced.Statement)
    (reply : AssuranceReply) : IO AssuranceReply := do
  let named := statement matches .routine _
  let body := if named && script then reply.result.getObjVal? "bodyAssurance" else .ok reply.result
  let .ok body := body | return reply
  let status := (body.getObjVal? "status" >>= Lean.Json.getStr?).toOption
  let typed := if named && (status == some "valid" || status == some "checked") then
    PLpgSQL.Initial.typedInvocation? statement else none
  let diagnostic := (body.getObjVal? "diagnostic").toOption
  let reason := diagnostic.bind fun d => (d.getObjVal? "code" >>= Lean.Json.getStr?).toOption
  let stock := if (status == some "invalid" || status == some "rejected") &&
      reason == some "relation_binding" then PLpgSQL.StockRelations.certify? statement else none
  unless status == some "unsupported" || typed.isSome || stock.isSome do return reply
  if named then
    let creation := if script then .ok reply.result else reply.result.getObjVal? "creationAssurance"
    let .ok registered := creation >>= (·.getObjVal? "status") >>= Lean.Json.getStr? | return reply
    unless registered == "valid" || registered == "checked" do
      -- Independent body facts do not change registration or count as invocations.
      if status == some "unsupported" && (registered == "invalid" || registered == "rejected") then
        let .routine r := statement | return reply
        let rejected := (creation >>= (·.getObjVal? "diagnostic") >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if let some blocker := PLpgSQL.EntryFlow.blocked? source r reason rejected then
          match blocker.report with
          | .inr fact => return ← entryFlowReply script level reply body fact
          | .inl fact =>
            let detail := body.setObjVal! "independentBody" (PLpgSQL.BodyDefect.withConditions fact)
            if let some answer ← installedEntryReply? script level source r reason rejected reply detail then return answer
            return {reply with result := if script then reply.result.setObjVal! "bodyAssurance" detail else detail}
        let fact := PLpgSQL.BodyDefect.report? r <|> PLpgSQL.BodyTransfer.report? r <|>
          PLpgSQL.BodyDynamic.report? r <|> PLpgSQL.BodyEffects.report? r
        let detail := match fact with
          | some proof => body.setObjVal! "independentBody" (PLpgSQL.BodyDefect.withConditions proof)
          | none => body
        if let some answer ← installedEntryReply? script level source r reason rejected reply detail then return answer
        -- Require an actual stored definition with validation postponed. A
        -- failure to resolve the signature is not a failure of compilation.
        if let some ⟨parsed,cert⟩ := PLpgSQL.DelayedCompilation.check? source then
          if parsed == r && rejected == some cert.creation.code then
            let .ok prior := body.getObj? | return reply
            let fields := [("stage",toJson "plpgsql-body"),("compileFailure",cert.report),
              ("conditionalEntry",Lean.Json.obj (prior.erase "creationAssurance"))] ++
              fact.toList.map fun f => ("independentBody",PLpgSQL.BodyDefect.withConditions f)
            let answer ← report level (if level == .declarative then "invalid" else "rejected")
              none (some cert.late.issue) (profileName := some RoutineContract.profileName)
              (externalConditions := PLpgSQL.DelayedCompilation.conditions) (extraFields := fields)
            if script then return {reply with result := reply.result.setObjVal! "bodyAssurance" answer.result}
            let .ok registered := creation | return reply
            return {answer with result := answer.result.setObjVal! "creationAssurance" registered}
        return {reply with result := if script then reply.result.setObjVal! "bodyAssurance" detail else detail}
      return reply
  let .ok profile := body.getObjVal? "profile" >>= Lean.Json.getStr? | return reply
  if let .doBlock block := statement then
    -- The inline handler compiles the entire block before running its
    -- first instruction. Keep the deferred body separate from that decision.
    let some stored := Advanced.inlinePLSource? source | return reply
    let some state := InitialCatalog.initialRoutineState [] | return reply
    unless (LanguageRoutineContract.checkPLAccess (some state)).isOk do return reply
    match PostgresScript.PLDefinition.checkBlock stored block
        (PostgresScript.PLDefinition.inlineContext (some state)) with
    | .ok _ =>
      if reason == some "plpgsql_local_type" then
        if let some info := InitialCatalog.ExtensionSQL.preludeInfo block then
          if let some cert := InitialCatalog.ExtensionEntry.check? block then
            let some previous := diagnostic | return reply
            let fields := [("independentBody",info),("extensionEntry",cert.describe previous),
              ("stage",toJson "plpgsql-body")]
            let result ← match cert.diagnostic with
              | some d =>
                report level (if level == .declarative then "invalid" else "rejected")
                  none (some d) (profileName := some profile) (externalConditions := cert.conditions)
                  (extraFields := fields)
              | none =>
                report level (if level == .declarative then "valid" else "checked")
                  (some []) none false (some []) (some profile) cert.conditions (extraFields := fields)
            return {result with initialInline := true}
          return {reply with initialInline := true, result := reply.result.setObjVal! "independentBody" info}
    | .error (.invalid d) =>
      let body := match PLpgSQL.BodyTransfer.inlineReport? block with
        | some fact => body.setObjVal! "independentBody" (PLpgSQL.BodyDefect.withConditions fact)
        | none => body
      let rejected ← report level (if level == .declarative then "invalid" else "rejected")
        none (some d) (profileName := some profile)
        (externalConditions := ["Fresh PostgreSQL 16.15 database with the stock PL/pgSQL inline handler, visible types and relations, default search path and no session objects."])
        (extraFields := [("stage", toJson "plpgsql-inline-compilation"), ("bodyAssurance", body)])
      if d.code == "postgresql.42704" && reason == some "plpgsql_local_type" then
        if let some caller := PLpgSQL.LocalEntry.report? statement then
          if let some ⟨parsed,c⟩ := PLpgSQL.InlineEntry.check? source then
            unless parsed == block do return {rejected with initialInline := true}
            if let some answer ← installedBody level profile body caller c.report c.conditions c.call.result.issue then
              let result := (rejected.result.setObjVal! "initialInlineType" c.refusal.report).setObjVal!
                "bodyAssurance" answer.result
              return {rejected with initialInline := true, result}
        if let some cert := PLpgSQL.InitialInlineType.certify? source block then
          return {rejected with initialInline := true, result := rejected.result.setObjVal! "initialInlineType" cert.report}
      return {rejected with initialInline := true}
    | .error _ => return reply
  if let some fact := stock then
    -- A stock binding replaces only a failed lookup under the explicit empty
    -- catalog. No invocation receipt or claim about effects follows from it.
    let some previous := diagnostic | return reply
    let conditions := ["Fresh PostgreSQL 16.15 database with PL/pgSQL, stock catalogs and built-ins, bootstrap access, default settings and search path, no hooks, additional objects or session state.", fact.val.detail]
    let fields := [("stockRelation",fact.val.report previous)]
    let answer ← match fact.val.absent with
      | some n =>
        report level (if level == .declarative then "invalid" else "rejected")
          none (some ⟨"postgresql.42P01",(InitialCatalog.QueryLookup.Error.noRelation n).detail⟩)
          (profileName := some profile) (externalConditions := conditions) (extraFields := fields)
      | none =>
        report level (if level == .declarative then "valid" else "checked")
          (some []) none false (some []) (some profile) conditions (extraFields := fields)
    if !named then return {answer with initialInline := true}
    let result := answer.result.setObjVal! "stage" "plpgsql-body"
    if script then return {reply with result := reply.result.setObjVal! "bodyAssurance" result}
    let .ok creation := reply.result.getObjVal? "creationAssurance" | return reply
    return {answer with result := result.setObjVal! "creationAssurance" creation}
  if let .routine r := statement then
    if status == some "unsupported" then
      if let some cert := InitialCatalog.GuardedDefinitions.check? r then
        return ← entryFlowReply script level reply body cert.outcome
  let utility := match statement with
    | .doBlock b => reason.bind fun reason =>
        (PLpgSQL.InitialUtilities.check? b reason).map (·.outcome)
    | _ => none
  let some decision := (typed.map Prod.snd).orElse (fun _ =>
      (reason.bind (PLpgSQL.Initial.decide? statement)).orElse (fun _ => utility)) | do
    let .routine r := statement | return reply
    unless status == some "unsupported" do return reply
    if reason == some "function_signature" then
      if let some missing := RoutineContract.Invocation.Temporary.missing? r then
        return ← entryFlowReply script level reply body missing.outcome true
    let some fact := reason.bind (PLpgSQL.EntryFlow.derive? r) | return reply
    return ← entryFlowReply script level reply body fact.outcome
  let witness := (typed.map Prod.fst).orElse (fun _ => reason.bind (PLpgSQL.Initial.entryCondition? statement))
  let firing : Bool := match statement with
    | .routine r => RoutineContract.triggerKind? r == some .data
    | _ => false
  let assumptions := ["A fresh PostgreSQL 16.15 cluster, bootstrap superuser sqlean_test, database postgres, port 5432, default search path, stock settings, PL/pgSQL loaded, no foreign data wrappers or servers."] ++
    if let some detail := witness then [detail]
    else if firing then ["A BEFORE INSERT row trigger on a new ordinary public.probe with no transition tables, other triggers or new routine bindings."]
    else if named then ["First invocation immediately after creation, with the declared inputs and no intervening effects."]
    else []
  let checked ← match decision with
    | .error d =>
      let assumptions := assumptions ++ if firing && witness.isNone then
        ["The firing relation is public.probe(i integer)."] else []
      report level (if level == .declarative then "invalid" else "rejected")
        none (some d) (profileName := some profile) (externalConditions := assumptions)
    | .ok detail =>
      report level (if level == .declarative then "valid" else "checked")
        (some []) none (!named && reason != some "plpgsql_nested_function") (some []) (some profile) (assumptions ++ [detail])
        (extraFields := if reason == some "plpgsql_nested_function" && utility.isSome then
          [("catalogUnchanged",toJson false)] else [])
  if !named then return {checked with initialInline := true}
  let result := checked.result.setObjVal! "stage" "plpgsql-body"
  if script then return {reply with result := reply.result.setObjVal! "bodyAssurance" result}
  let .ok creation := reply.result.getObjVal? "creationAssurance" | return reply
  return {checked with result := result.setObjVal! "creationAssurance" creation}

private def reportScalarBoundary? (level : Assurance.Level) (statement : Advanced.Statement)
    (prior : AssuranceReply) (conditions : List String) : IO (Option AssuranceReply) := do
  let .query q := statement | return none
  unless prior.exitCode == 3 || collatedLogical q do return none
  let some c := InitialCatalog.ScalarBoundaries.check? q | return none
  let d := c.decision
  -- Keep the fresh catalog's collation evidence when the general
  -- Boolean derivation independently reaches the same result.
  if prior.exitCode != 3 then
    unless d.rule == "contextual-literals" do return none
    match d.result with
    | .projection .. => unless prior.exitCode == 0 do return none
    | .failure state _ =>
      let code := prior.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")
      unless code.toOption == some ("postgresql." ++ state) do return none
  let profile := some InitialCatalog.ScalarBoundaries.profileName
  let scope := conditions ++ InitialCatalog.ScalarBoundaries.conditions d
  let proof := ("scalarRule",toJson d.rule)
  match d.result with
  | .failure state detail =>
    let bad := if level == .declarative then "invalid" else "rejected"
    return some (← report level bad none (some ⟨"postgresql." ++ state,detail⟩)
      (profileName := profile) (externalConditions := scope) (extraFields := [proof]))
  | .projection output params =>
    let good := if level == .declarative then "valid" else "checked"
    return some (← report level good (some (output.map contractColumnJson)) none true
      (some (output.map (fun c => c.collation.map CollationId.label))) profile scope
      (extraFields := [proof,("inferredParameterTypes",toJson (params.map contractSqlTypeName)),
        ("sqlOutputTypes",toJson (output.map (fun c => contractSqlTypeName c.type.base)))]))

private def freshDatabaseConditions : List String :=
  ["A fresh PostgreSQL 16.15 database with the default search path, an empty public schema, stock catalogs, and no session objects or loaded extensions beyond plpgsql."]

private def reportBoundary? (options : Options) (level : Assurance.Level) (source : String)
    (statement : Advanced.Statement) (reply : AssuranceReply)
    (reduction : Option PostgresGrammar.ReductionErrors.Failure) : IO (Option AssuranceReply) := do
  let .query q := statement | return none
  let profile := (reply.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
  let expanded := level == .executable && profile == some "sqlean-expanded-v0"
  unless reply.exitCode == 3 || expanded do return none
  let some decision := BoundaryContract.check q | return none
  let prior ← if expanded then
      statementReportCore options .declarative source statement none reduction
    else pure reply
  unless prior.exitCode == 3 do return none
  let code := (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
  unless code.any (fun n => ["unknown_string_context","subscript_dimensions","function_signature",
      "geometric_input"].contains n) do return none
  let profile := some BoundaryContract.profileName
  let conditions := freshDatabaseConditions
  match decision.val with
  | .projected output =>
    let good := if level == .declarative then "valid" else "checked"
    return some (← report level good (some (output.map contractColumnJson)) none true
      (some (output.map (fun c => c.collation.map CollationId.label))) profile conditions)
  | .rejected issue =>
    -- Keep the original initial-catalog derivation when both paths prove
    -- the same absent routine, including its first-lookup diagnostic.
    if let .query child := statement then
      if issue.sqlstate == "42883" then
        if let some (.noRoutine _) := InitialCatalog.QueryLookup.refute? child then return none
    let bad := if level == .declarative then "invalid" else "rejected"
    return some (← report level bad none (some ⟨"postgresql." ++ issue.sqlstate,issue.detail⟩)
      (profileName := profile) (externalConditions := conditions))

/-- The expanded type domain erases time zones and some scalar input
details. Delegate these targets only when the precise checker can decide
the whole query, including all other projected expressions. -/
private def stockInputCast (target : Advanced.DataType) : Bool :=
  (SelectContract.concreteType target).any (fun t => match t.arrayElement with
    | .catalogAtom a => a.stockInput
    | _ => false)

private def arrayInputTarget : Advanced.Expr → Bool
  | .array _ | .arrayQuery _ => true
  | .cast _ target => target.name.isArray
  | _ => false

private def stockOutput (output : List SelectContract.OutputColumn) : Bool :=
  output.any (fun c => match c.type.base.arrayElement with
    | .catalogAtom a => a.stockInput
    | _ => false)

private def exactInputTarget : Nat → Advanced.Expr → Bool
  | 0, _ => false
  | fuel+1, e =>
    SelectContract.requiresExactScalarInput e || match e with
    | .cast arg target => exactCastInput arg target || match arg with
      | .literal (.text _) =>
        stockInputCast target || SelectContract.recordTarget target || match target.name with
        | .date | .time | .timeTZ | .timestamp | .timestampTZ | .interval | .intervalRange _
        | .array .text | .declaredArray .text .. => true
        | .named _ n => ["tstzrange","timestamptz","timetz","tsquery"].contains n
        | _ => false
      | _ => stockInputCast target || SelectContract.recordTarget target || exactInputTarget fuel arg
    | .row _ | .fieldSelect .. => true
    | .namedCall path args =>
      SelectContract.builtinName path == some "parse_ident" ||
        args.any (fun arg => exactInputTarget fuel arg.expression)
    | .array args => args.any (exactInputTarget fuel)
    | .quantifiedComparison _ _ a b => exactInputTarget fuel a || exactInputTarget fuel b
    | .inList a es => exactInputTarget fuel a || es.any (exactInputTarget fuel)
    | .quantifiedQuery _ _ (.row fields) _ | .inQuery (.row fields) _ =>
      fields.any (fun arg => (arg matches .collate ..) || exactInputTarget fuel arg)
    | .binary _ (.row xs) (.row ys) | .distinctFrom (.row xs) (.row ys) _ =>
      (xs ++ ys).any (fun arg => (arg matches .collate ..) || exactInputTarget fuel arg)
    | .arrayQuery q => match q.body with
      | .select s => s.items.any (fun item => match item with
        | .expression a _ => exactInputTarget fuel a
        | _ => false)
      | _ => false
    | .binary op a b =>
      (((op matches .add | .sub | .mul | .div | .mod) || arrayInputTarget a || arrayInputTarget b) &&
       ((SelectContract.pgStringLiteral a).isSome || (SelectContract.pgStringLiteral b).isSome)) ||
        exactInputTarget fuel a || exactInputTarget fuel b
    | .distinctFrom a b _ => exactInputTarget fuel a || exactInputTarget fuel b
    | .isNull arg _ | .unary _ arg => exactInputTarget fuel arg
    | .call path args =>
      (SelectContract.builtinName path).any (fun name =>
        SelectContract.stockScalarTarget name ||
          ["ts_headline","hash_range","hash_multirange","hash_range_extended","hash_multirange_extended"].contains name) ||
        args.any (exactInputTarget fuel)
    | .concat a b | .containment a b _ => exactInputTarget fuel a || exactInputTarget fuel b
    | _ => false

private def lateralInput : Advanced.From → Bool
  | .join _ a b _ => lateralInput a || lateralInput b
  | .rangeFunction _ _ _ lateral _ | .derivedAnonymous _ lateral | .derived _ _ _ lateral => lateral
  | .functionTable spec _ => spec.lateral
  | _ => false

private def exactInputSelect (s : Advanced.Select) : Bool :=
  s.source.any lateralInput ||
  s.source.any SelectContract.containsXmlTable || s.source.any SelectContract.containsStockTableCall ||
    s.whereClause.any (exactInputTarget 1024) ||
    s.items.any (fun item => match item with
      | .expression e _ => exactInputTarget 1024 e
      | _ => false)

private def reportOrderedAggregate? (level : Assurance.Level) (statement : Advanced.Statement)
    (prior : AssuranceReply) (conditions : List String) : IO (Option AssuranceReply) := do
  unless prior.exitCode == 3 do return none
  let code := (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
  unless code.any (fun n => ["group_by","aggregate","aggregate_signature","function_signature"].contains n) do return none
  let some decision := OrderedAggregateContract.statement? statement | return none
  let profile := some OrderedAggregateContract.profileName
  match decision.val with
  | .projected output =>
    let good := if level == .declarative then "valid" else "checked"
    return some (← report level good (some (output.map contractColumnJson)) none true
      (some (output.map (fun c => c.collation.map CollationId.label))) profile conditions)
  | .explained output => return some (← reportExplainedQuery level output)
  | .rejected issue =>
    let bad := if level == .declarative then "invalid" else "rejected"
    return some (← report level bad none (some ⟨"postgresql." ++ issue.sqlstate,issue.detail⟩)
      (profileName := profile) (externalConditions := conditions))

/-- Anonymous record values may be produced below a set operation or
propagated from a VALUES source without a row constructor in the projection. -/
private def recordQuery : Nat → Advanced.Query → Bool
  | 0, _ => false
  | fuel+1, q =>
    q.ctes.any (fun cte => recordQuery fuel cte.query) || match q.body with
    | .values rows => rows.any (fun row => row.any SelectContract.rowConstructor)
    | .set _ _ a b => recordQuery fuel a || recordQuery fuel b
    | .select s =>
      s.items.any (fun item => match item with
        | .expression (.column none n none) _ =>
          (SelectContract.sourceDerivedNames s.source).contains n ||
            match s.source with
            | some (.table name alias _ none) =>
              alias.getD name == n && q.ctes.any (·.name == name)
            | _ => false
        | .expression (.quantifiedQuery _ _ (.row fields) _) _
        | .expression (.inQuery (.row fields) _) _ => fields.any SelectContract.rowConstructor
        | .expression (.binary _ (.row _) (.scalarQuery _)) _ => true
        | .expression (.cast _ target) _ => SelectContract.recordTarget target
        | .expression (.row _) _ | .expression (.fieldSelect ..) _ => true
        | _ => false) ||
      match s.source with
      | some (.derived child ..) | some (.derivedAnonymous child _) => recordQuery fuel child
      | _ => false
    | _ => false

private def reportGrouping? (level : Assurance.Level) (statement : Advanced.Statement)
    (prior : AssuranceReply) (conditions : List String) : IO (Option AssuranceReply) := do
  unless prior.exitCode == 3 do return none
  let code := (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
  unless code.any (fun n => ["group_by","group_key_binding","aggregate_query"].contains n) do return none
  let some decision := GroupingContract.statement? statement | return none
  let profile := some GroupingContract.profileName
  match decision.val with
  | .projected output =>
    let good := if level == .declarative then "valid" else "checked"
    return some (← report level good (some (output.map contractColumnJson)) none true
      (some (output.map (fun c => c.collation.map CollationId.label))) profile conditions)
  | .explained output => return some (← reportExplainedQuery level output)
  | .rejected issue =>
    let bad := if level == .declarative then "invalid" else "rejected"
    return some (← report level bad none (some ⟨"postgresql." ++ issue.sqlstate,issue.detail⟩)
      (profileName := profile) (externalConditions := conditions))

private def reportAggregateAnalysis? (level : Assurance.Level) (statement : Advanced.Statement)
    (prior : AssuranceReply) (conditions : List String) : IO (Option AssuranceReply) := do
  unless prior.exitCode == 3 do return none
  let code := (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
  unless code.any (fun c => ["aggregate","aggregate_item","aggregate_query","aggregate_arithmetic",
      "function_signature","group_by","group_key","ungrouped_column","pg_scalar_operands",
      "set_returning_select","aggregate_signature"].contains c) do return none
  let some decision := AggregateAnalysis.statement? statement | return none
  let profile := some AggregateAnalysis.profileName
  let conditions := conditions ++ ["The server uses UTF8, C locale settings and the default DateStyle."]
  match decision.val with
  | .projected output =>
    let good := if level == .declarative then "valid" else "checked"
    return some (← report level good (some (output.map contractColumnJson)) none true
      (some (output.map (fun c => c.collation.map CollationId.label))) profile conditions)
  | .rejected state =>
    let bad := if level == .declarative then "invalid" else "rejected"
    let message := match state with
      | "42803" => "An aggregate is nested, used as a grouping key, or combined with ungrouped inputs"
      | "42883" => "The stock aggregate, function or operator has no matching signature"
      | "42804" => "The hypothetical value and sort key have incompatible type categories"
      | "XX000" => "PostgreSQL cannot find the required hypothetical input conversion"
      | _ => "A literal is invalid for the contextual aggregate or scalar input type"
    return some (← report level bad none (some ⟨"postgresql." ++ state,message⟩)
      (profileName := profile) (externalConditions := conditions))

private def reportProjection? (level : Assurance.Level) (statement : Advanced.Statement)
    (prior : AssuranceReply) (conditions : List String) : IO (Option AssuranceReply) := do
  unless prior.exitCode == 3 do return none
  let code := (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
  unless code.any (fun c => ["aggregate","aggregate_query","aggregate_arithmetic","function_signature",
      "group_by","group_key","pg_scalar_operands","aggregate_signature"].contains c) do return none
  let some decision := AggregateProjection.statement? statement | return none
  match decision.val with
  | .projected out =>
    let good := if level == .declarative then "valid" else "checked"
    return some (← report level good (some (out.map contractColumnJson)) none true
      (some (out.map (fun c => c.collation.map CollationId.label))) (some AggregateProjection.profileName) conditions)
  | .explained out => return some (← reportExplainedQuery level out)

private def reportRecord? (level : Assurance.Level) (statement : Advanced.Statement)
    (prior : AssuranceReply) (conditions : List String) : IO (Option AssuranceReply) := do
  unless prior.exitCode == 3 do return none
  let code := (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
  let legacy := code.any (fun n => ["function_signature","composite_field","pg_scalar_operands",
      "subquery_correlation","distinct_composite"].contains n)
  unless legacy || code.any (fun n => ["record_comparison","unknown_string_context",
      "literal_input","jsonpath_input","aggregate_query","row_sublink"].contains n) do return none
  let primary := if legacy then RecordContract.statement? statement else none
  let some decision := primary <|> RecordContract.closedStatement? statement | return none
  let profile := some RecordContract.profileName
  let good := if level == .declarative then "valid" else "checked"
  match decision.val with
  | .rejected state =>
    let bad := if level == .declarative then "invalid" else "rejected"
    let message := match state with
      | "42883" => "No stock operator, routine, cast or tuple field matches these arguments"
      | "42809" => "The selected column is not a composite type"
      | "XX000" => "An untyped tuple field has no conversion to a top-level text result"
      | "22P02" => "Invalid literal input for the selected row operand"
      | "0A000" => "Unsupported row comparison or anonymous composite input"
      | "42703" => "The tuple has no such field or applicable function"
      | "42702" => "More than one tuple field has this name"
      | "42601" => "Row constructors have different numbers of fields"
      | _ => "Multi-column row comparisons require a common B-tree strategy"
    return some (← report level bad none (some ⟨"postgresql." ++ state,message⟩)
      (profileName := profile) (externalConditions := conditions))
  | .cstring name =>
    let column := Lean.Json.mkObj [("name",toJson name),("type",toJson "cstring"),("nullable",toJson false)]
    return some (← report level good (some [column]) none true (some [none]) profile conditions)
  | .projected output =>
    return some (← report level good (some (output.map contractColumnJson)) none true
      (some (output.map (fun c => c.collation.map CollationId.label))) profile conditions)
  | .explained output =>
    return some (← reportExplainedQuery level output)
  | .view target columns =>
    let descriptor := columns.map fun c => Lean.Json.mkObj [
      ("name",toJson c.name),("type",toJson (contractSqlTypeName c.type.base)),
      ("nullable",toJson c.type.nullable),("collation",toJson (c.collation.map CollationId.label))]
    return some (← report level good (some []) none false (some []) profile conditions
      (extraFields := [("outputViews",ViewContract.catalogJson [target]),("viewColumns",toJson descriptor)]))

private def lateralGap (statement : Advanced.Statement) (prior : AssuranceReply) : Bool :=
  prior.exitCode == 3 &&
    ((prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption.any
      (fun name => ["lateral_source","lateral_function_scope","table_function_outer_scope",
        "table_function_descriptor","subquery_correlation"].contains name ||
        (name == "function_signature" && LateralContract.setSource statement)))

private def reportLateral? (level : Assurance.Level) (statement : Advanced.Statement)
    (conditions : List String) : IO (Option AssuranceReply) := do
  let some decision := LateralContract.statement? statement | return none
  let profile := some LateralContract.profileName
  match decision.val with
  | .projected output =>
    let good := if level == .declarative then "valid" else "checked"
    return some (← report level good (some (output.map contractColumnJson)) none true
      (some (output.map (fun c => c.collation.map CollationId.label))) profile conditions)
  | .explained output => return some (← reportExplainedQuery level output)
  | .rejected issue =>
    -- Keep the original initial-catalog derivation when both paths prove
    -- the same absent routine, including its first-lookup diagnostic.
    if let .query child := statement then
      if issue.sqlstate == "42883" then
        if let some (.noRoutine _) := InitialCatalog.QueryLookup.refute? child then return none
    let bad := if level == .declarative then "invalid" else "rejected"
    return some (← report level bad none (some ⟨"postgresql." ++ issue.sqlstate,issue.detail⟩)
      (profileName := profile) (externalConditions := conditions))

private def reportDescription (level : Assurance.Level) (conditions : List String)
    {s : Advanced.Statement} (prepared : InitialCatalog.PreparedQueries.Certificate s)
    (name := InitialCatalog.PreparedQueries.profileName)
    (fields : List (String × Lean.Json) := []) : IO AssuranceReply := do
  let profile := some name
  let assumptions := conditions ++ [
    "Parse and Describe with initially unspecified parameter types and bootstrap access to stock catalogs. Function effects, row values and execution are external."]
  match prepared.result with
  | .error err =>
    report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql." ++ err.code, err.detail⟩)
      (profileName := profile) (externalConditions := assumptions) (extraFields := fields)
  | .ok desc =>
    let cols := desc.row.map (·.column)
    let types := desc.row.map fun f => match f.domain with
      | some d => "information_schema." ++ d
      | none => contractSqlTypeName f.column.type.base
    report level (if level == .declarative then "valid" else "checked")
      (some (cols.map contractColumnJson)) none true
      (some (cols.map (fun c => c.collation.map CollationId.label))) profile assumptions
      (extraFields := fields ++ [("inferredParameterTypes",toJson (desc.parameters.map contractSqlTypeName)),
        ("sqlOutputTypes",toJson types)])

/-- Use closed initial-cluster facts only for a missing default decision.
Supplying even an empty JSON snapshot opts into the caller's environment.
An explicit role, transaction or parameter context cannot be replaced here. -/
private def initialStatementReport (options : Options) (level : Assurance.Level) (source : String)
    (statement : Advanced.Statement) (schemaInput : Option String := none)
    (reduction : Option PostgresGrammar.ReductionErrors.Failure := PostgresScript.reductionError? source) : IO AssuranceReply := do
  let reply ← statementReportCore options level source statement schemaInput reduction
  unless level != .syntax && schemaInput.isNone && options.schemaFile.isNone &&
      options.parameterTypes.isNone && options.transactionState.isNone && options.maxDepth.isNone &&
      options.sequenceState.isNone && options.tablespaceState.isNone && options.commentState.isNone &&
      options.gucState.isNone && options.preparedState.isNone do return reply
  if statement matches .routine _ | .routineDeclaration _ then
    if let some creation ← initialRegistration options.postgresTyped level source statement reply then
      if let .routine r := statement then
        if r.body matches .plpgsql _ then
          return ← initialPLBody options.postgresTyped level source statement creation
      return creation
  if let some d := (match statement with
      | .routineDeclaration d | .quotedRoutine d _ => some d
      | _ => none) then
    let reason := reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?
    if reason.toOption == some "language_routine.catalog" then
      if reply.exitCode == 3 && (statement matches .routineDeclaration _) then
        if let some refusal := InitialCatalog.UnexpandedModule.refute? d then
          return ← report level (if level == .declarative then "invalid" else "rejected") none
            (some ⟨"postgresql." ++ refusal.code,refusal.detail⟩)
            (profileName := some LanguageRoutineContract.profileName)
            (externalConditions := InitialCatalog.creationConditions ++ InitialCatalog.UnexpandedModule.conditions)
            (extraFields := [("stage",toJson "language-creation"),
              ("refutation",toJson "initial-unexpanded-module"),("moduleLookup",refusal.report)])
      if let some result := InitialCatalog.ExternalRegistration.check? source then
        let registered ← reportLanguageRoutine level "{}" false [] none (.inl d) 1024 (some result)
        if registered.exitCode == 0 || registered.exitCode == 1 then
          let checked := withAssumptions registered (InitialCatalog.creationConditions ++
            InitialCatalog.ExternalRegistration.conditions d)
          let stage := if d.languages == ["sql"] then "sql-creation" else if d.languages == ["plpgsql"] then
            "plpgsql-creation" else "language-creation"
          return {checked with result := checked.result.setObjVal! "stage" (toJson stage)}
  if let .doOptions opts := statement then
    if let [body] := LanguageRoutineContract.doBodies opts then
      if (Advanced.plStructureError? body).isSome then
        let state := InitialCatalog.initialRoutineState []
        if let .error (.invalid d) := LanguageRoutineContract.checkDo state opts .basicV37 [] {} [] 1024 then
          return ← report level (if level == .declarative then "invalid" else "rejected") none (some d)
            (profileName := some LanguageRoutineContract.profileName)
            (externalConditions := InitialCatalog.creationConditions)
            (extraFields := [("stage",toJson "inline-handler")])
  if statement matches .doBlock _ then
    return ← initialPLBody options.postgresTyped level source statement reply
  if let some decided ← reportBoundary? options level source statement reply reduction then return decided
  -- A COLLATE name must resolve before contextual function input. Preserve
  -- the more specific input diagnostic when the name is known.
  let bad := if level == .declarative then "invalid" else "rejected"
  let conditions := freshDatabaseConditions
  -- Preserve an existing fresh-cluster CYCLE refutation when the
  -- independent mark derivation reaches the same first error.
  if reply.exitCode == 1 && reduction.isNone then
    if let .query q := statement then
      if q.ctes.any (fun c => c.options.cycle.isSome) then
        let reason := reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?
        if let some refutation := InitialCatalog.Recursive.refute? statement then
          if reason.toOption == some ("postgresql." ++ refutation.val) then
            return ← report level bad none
              (some ⟨"postgresql." ++ refutation.val, "Invalid recursive dependency, mark type, aggregate or target relation"⟩)
              (profileName := some InitialCatalog.Recursive.profileName) (externalConditions := conditions)
              (extraFields := [("refutation",toJson "recursive-with")])
  -- The declared-binding checker can reject a CTE before reaching its
  -- parameter casts. Only replace it with a complete inferred signature.
  if let .query q := statement then
    if !q.ctes.isEmpty && reply.exitCode != 0 then
      if let some cert := InitialCatalog.PreparedQueries.check? statement then
        if let .ok desc := cert.result then
          if !desc.parameters.isEmpty then return ← reportDescription level conditions cert
  if let some decided ← reportScalarBoundary? level statement reply conditions then return decided
  if let some decided ← reportOrderedAggregate? level statement reply conditions then return decided
  if let some decided ← reportGrouping? level statement reply conditions then return decided
  if let some decided ← reportRecord? level statement reply conditions then return decided
  let mut lexical := lateralGap statement reply
  if let some decided ← reportProjection? level statement reply conditions then return decided
  if let some decided ← reportAggregateAnalysis? level statement reply conditions then return decided
  let callContextGap := fun (r : AssuranceReply) =>
    r.exitCode == 3 && (r.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>=
      Lean.Json.getStr?).toOption.any (fun k => ["function_signature","pg_scalar_operands",
        "named_function_signature","array_element_operator","geometric_input"].contains k)
  let mut callGap := callContextGap reply
  let mut catalogGap := false
  -- The initial session also supplies the concrete successor of CLOSE ALL.
  let projectClose := reply.exitCode == 0 && (statement matches .cursor (.close none))
  if reply.exitCode != 3 && !projectClose then
    let profile := (reply.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
    let prior ← if level == .executable && profile == some "sqlean-expanded-v0" &&
        ((statement matches .query _ | .explain .. | .guc _ | .createTable _ | .dropTable .. | .alterTable ..) ||
          ((statement matches .truncate _) && (InitialCatalog.Administration.evaluate statement).isSome)) then
        statementReportCore options .declarative source statement schemaInput reduction
      else pure reply
    if let some decided ← reportScalarBoundary? level statement prior conditions then return decided
    if let some decided ← reportOrderedAggregate? level statement prior conditions then return decided
    if let some decided ← reportGrouping? level statement prior conditions then return decided
    if let some decided ← reportRecord? level statement prior conditions then return decided
    lexical := lexical || lateralGap statement prior
    callGap := callGap || callContextGap prior
    if let some decided ← reportProjection? level statement prior conditions then return decided
    if let some decided ← reportAggregateAnalysis? level statement prior conditions then return decided
    if let .explain opts q := statement then
      if level == .executable && profile == some "sqlean-expanded-v0" && prior.exitCode == 0 then
        let stockTable := match q.body with
          | .select s => s.source.any SelectContract.containsStockTableCall
          | _ => false
        let stockSet := match q.body with
          | .set .. =>
            match SelectContract.checkQuery .basicV37 [] [] q 1024 with
            | .ok cert => stockOutput cert.output
            | _ => false
          | _ => false
        if stockTable || stockSet || WindowContract.handles q || AggregateContract.handles q ||
            recordQuery 1024 q then
          if let .ok cert := ExplainContract.check .basicV37 [] [] opts q 1024 then
            return ← reportExplainedQuery level cert.output
    if let .query q := statement then
      if level == .executable && profile == some "sqlean-expanded-v0" then
        let exact := match q.body with
          | .select s => exactInputSelect s || q.ctes.any (fun cte => match cte.query.body with
              | .select child => exactInputSelect child
              | _ => false)
          | _ => false
        let priorProfile := (prior.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
        if prior.exitCode == 0 && reply.exitCode == 1 then
          if priorProfile == some AggregateContract.profileName then
            return ← reportAggregate level .basicV37 [] [] q 1024
          if priorProfile == some WindowContract.profileName then
            return ← reportWindow level .basicV37 [] [] q 1024
        if priorProfile == some SetReturningContract.profileName then
          match SetReturningContract.check 1024 .basicV37 [] [] q with
          | .ok cert =>
            if prior.exitCode == 0 && (exact || reply.exitCode == 1 ||
                cert.output.any (fun c => c.type.base == .catalogAtom .anonymousRecord)) then
              return ← report level "checked" (some (cert.output.map contractColumnJson)) none true
                (some (cert.output.map (fun c => c.collation.map CollationId.label))) priorProfile
          | .error (.invalid diagnostic) =>
            if prior.exitCode == 1 && exact && diagnostic.code.startsWith "postgresql." then
              return ← report level bad none (some diagnostic) (profileName := priorProfile)
          | _ => pure ()
        let targeted := exact || recordQuery 1024 q
        if (targeted || (prior.exitCode == 0 && reply.exitCode == 1)) &&
            priorProfile == some SelectContract.Profile.basicV37.name then
          match SelectContract.checkQuery .basicV37 [] [] q 1024 with
          | .ok cert =>
            -- A set operation may expose the exact type only in its derived
            -- output. Keep ordinary coarse-tier comparison boundaries intact.
            if prior.exitCode == 0 && (targeted || stockOutput cert.output) then
              return ← report level "checked" (some (cert.output.map contractColumnJson)) none true
                (some (cert.output.map (fun c => c.collation.map CollationId.label))) priorProfile
          | .error (.invalid diagnostic) =>
            if prior.exitCode == 1 && diagnostic.code.startsWith "postgresql." then
              return ← report level bad none (some diagnostic) (profileName := priorProfile)
          | _ => pure ()
      -- The expanded checker delegates exact SUBSTRING overloads to the
      -- independent query checker. Keep the result's bit typmod from it.
      if level == .executable && reply.exitCode == 1 then
        if let .select s := q.body then
          if let [.expression (.substring ..) _] := s.items then
            if let .ok cert := SelectContract.checkQuery .basicV37 [] [] q 1024 then
              return ← report level "checked" (some (cert.output.map contractColumnJson)) none true
                (some (cert.output.map (fun c => c.collation.map CollationId.label)))
                (some SelectContract.Profile.basicV37.name)
      if let .ok d := prior.result.getObjVal? "diagnostic" then
        -- The empty application catalog cannot refute a stock relation.
        -- This filter only withdraws a diagnosis. Positive answers still
        -- require a complete derivation, including any CTE shadowing.
        let code := (d.getObjVal? "code" >>= Lean.Json.getStr?).toOption
        if q.recursive && level == .executable && code == some "postgresql.0A000" then
          return ← report level bad none
            (some ⟨"postgresql.0A000",(d.getObjVal? "message" >>= Lean.Json.getStr?).toOption.getD "Invalid recursive query"⟩)
            (profileName := (prior.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption)
        if code == some "relation_binding" then
          catalogGap := (Advanced.queryTableReferences 1024 q).any fun (ns,n) =>
            ns == some "information_schema" ||
              (ns.all (· == "pg_catalog") && InitialCatalog.relationNames.contains n)
          -- The contextual ON rule now checks the two sources first.
          -- Retain the stock lookup refutation for a missing join input.
          if !catalogGap then
            if let .select s := q.body then
              if let some (.join _ _ _ (.on e)) := s.source then
                if (SelectContract.functionStringLiteral e).isSome then
                  if let some (.noRelation n) := InitialCatalog.QueryLookup.refute? q then
                    let issue := InitialCatalog.QueryLookup.Error.noRelation n
                    return ← report level bad none (some ⟨"postgresql." ++ issue.code, issue.detail⟩)
                      (profileName := some InitialCatalog.profileName) (externalConditions := conditions)
          -- Resolve stock relations first. For an absent user relation the
          -- aggregate source judgment already gives the specific diagnostic.
          if !catalogGap && level == .executable && profile == some "sqlean-expanded-v0" &&
              (prior.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption == some AggregateContract.profileName then
            return ← reportAggregate level .basicV37 [] [] q 1024
        if code == some "system_catalog_snapshot" then catalogGap := true
        -- FROM is transformed before a duplicate WINDOW specification.
        if code == some "postgresql.42P20" && (q.body matches .namedWindows ..) then
          if let some (.noRelation n) := InitialCatalog.QueryLookup.refute? q then
            let issue := InitialCatalog.QueryLookup.Error.noRelation n
            return ← report level bad none (some ⟨"postgresql." ++ issue.code, issue.detail⟩)
              (profileName := some InitialCatalog.profileName) (externalConditions := conditions)
        if code == some "postgresql.22P02" then
          if let some cert := InitialCatalog.CollatedSelect.decide? q then
            if let .error n := cert.result then
              return ← report level bad none (some ⟨"postgresql.42704",s!"No visible collation '{n}' for UTF8"⟩)
                (profileName := some InitialCatalog.CollatedSelect.profileName)
                (externalConditions := conditions ++ InitialCatalog.CollatedSelect.conditions)
          if level == .executable && reply.exitCode == 1 then
            if let .select s := q.body then
              if let [.expression (.call _ args) _] := s.items then
                if args.any (· matches .collate ..) then
                  return ← report level bad none
                    (some ⟨"postgresql.22P02",(d.getObjVal? "message" >>= Lean.Json.getStr?).toOption.getD "Invalid input"⟩)
                    (profileName := (prior.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption)
    -- The empty user-table projection cannot settle a DROP on a
    -- system object. Retain only exact stock decisions.
    let stockTarget := reduction.isNone && (statement matches .dropTable ..) &&
      (InitialCatalog.Administration.evaluate statement).isSome
    unless prior.exitCode == 3 || catalogGap || stockTarget do return reply
  let reply ← if catalogGap then
      report level "unsupported" none (some ⟨"system_catalog_snapshot",
        "The query needs a complete stock catalog derivation"⟩)
        (profileName := some PgCatalogContract.profileName) (externalConditions := conditions)
    else pure reply
  if let some proof := InitialCatalog.EarlyUtility.refute? statement then
    return ← report level bad none
      (some ⟨"postgresql." ++ proof.val, "A required utility option, name or input is invalid"⟩)
      (profileName := some InitialCatalog.profileName)
      (externalConditions := conditions ++ InitialCatalog.EarlyUtility.conditions statement)
      (extraFields := [("refutation",toJson "initial-utility")])
  if let some cert := InitialCatalog.WindowCall.refuteColumn? statement then
    return ← report level bad none (some ⟨"postgresql." ++ cert.val,
      "A column reference failed while binding the joined window target"⟩)
      (profileName := some InitialCatalog.profileName) (externalConditions := conditions)
      (extraFields := [("refutation",toJson "initial-window-column")])
  if let some cert := InitialCatalog.WindowCall.refute? statement then
    let failure := InitialCatalog.QueryLookup.Error.noRoutine cert.val
    return ← report level bad none (some ⟨"postgresql." ++ failure.code,failure.detail⟩)
      (profileName := some InitialCatalog.profileName) (externalConditions := conditions)
      (extraFields := [("refutation",toJson "initial-window-call")])
  if let some cert := InitialCatalog.QueryChild.refute? statement then
    return ← report level bad none (some ⟨"postgresql." ++ cert.error.code, cert.error.detail⟩)
      (profileName := some InitialCatalog.profileName) (externalConditions := conditions)
      (extraFields := [("refutation",toJson "initial-query-child")])
  if let some cert := InitialCatalog.QueryRegistration.explained statement then
    return ← reportExplainedQuery level cert.val
  if let some cert := InitialCatalog.QueryRegistration.check statement then
    return ← report level (if level == .declarative then "valid" else "checked") (some []) none false (some [])
      (some InitialCatalog.QueryRegistration.profileName)
      (conditions ++ InitialCatalog.QueryRegistration.conditions)
      (extraFields := [("queryRegistration",toJson cert.val)])
  if let some (code,detail) := InitialCatalog.SystemRelations.viewFailure? statement then
    return ← report level bad none (some ⟨"postgresql." ++ code,detail⟩)
      (profileName := some InitialCatalog.profileName) (externalConditions := conditions)
      (extraFields := [("refutation",toJson "initial-query-child")])
  if let some refutation := InitialCatalog.Recursive.refute? statement then
    return ← report level bad none
      (some ⟨"postgresql." ++ refutation.val, "Invalid recursive dependency, mark type, aggregate or target relation"⟩)
      (profileName := some InitialCatalog.Recursive.profileName) (externalConditions := conditions)
      (extraFields := [("refutation",toJson "recursive-with")])
  if let .query q := statement then
    if let some proof := InitialCatalog.ScalarCalls.check? q then
      let profile := some InitialCatalog.ScalarCalls.profileName
      let assumes := conditions ++ ["Stock pg_proc signatures and pg_cast edges. Only Parse and Describe are covered, including pseudo-type results. No routine is executed."]
      match proof.decision with
      | .error code =>
        return ← report level bad none (some ⟨"postgresql." ++ code, "No matching call or invalid input for the selected signature"⟩)
          (profileName := profile) (externalConditions := assumes)
      | .ok cols =>
        return ← report level (if level == .declarative then "valid" else "checked")
          (some (cols.map contractColumnJson)) none true
          (some (cols.map (fun c => c.collation.map CollationId.label))) profile assumes
    if let some cert := InitialCatalog.Recursive.check? q then
      return ← report level (if level == .declarative then "valid" else "checked")
        (some (cert.val.map contractColumnJson)) none true
        (some (cert.val.map (fun c => c.collation.map CollationId.label)))
        (some InitialCatalog.Recursive.profileName)
        (conditions ++ ["The descriptor does not establish termination, row counts or runtime arithmetic bounds."])
  if let .explain opts q := statement then
    if (InitialCatalog.Recursive.explain? opts q).isSome then
      let plan ← reportExplainedQuery level [⟨"QUERY PLAN",ExplainContract.resultType opts,false⟩]
      return withAssumptions plan conditions
  if let some issue := InitialCatalog.Transfer.utilityRejection? statement then
    return ← report level bad none (some ⟨"postgresql." ++ issue.val.code,issue.val.detail⟩)
      (profileName := some InitialCatalog.profileName) (externalConditions := conditions)
      (extraFields := [("refutation",toJson "initial-utility-query")])
  if let .explainCommand opts child := statement then
    if (InitialCatalog.Transfer.catalogPlan? opts child).isSome then
      let plan := ExplainContract.resultType opts
      let col := Lean.Json.mkObj [("name", toJson "QUERY PLAN"),("type",toJson plan.name),("nullable",toJson false)]
      return ← report level (if level == .declarative then "valid" else "checked") (some [col]) none true
        (some [plan.collation.map CollationId.label]) (some ExplainContract.profileName)
        (conditions ++ InitialCatalog.Transfer.conditions ++ ["Planning only. No destination is created."])
    if let some ⟨_,cert⟩ := InitialCatalog.Transfer.explainProjection? opts child then
      let columns := cert.output.map fun col => Lean.Json.mkObj
        [("name",toJson col.name),("type",toJson col.type.name),("nullable",toJson col.nullable)]
      let extra := cert.after.toList.map (fun s => ("outputMaterializationState",MaterializationContract.encode s)) ++
        cert.placement?.toList.map (fun p => ("outputTablePlacement",toJson p))
      let extra := if cert.after.isNone then extra else ("catalogUnchanged",toJson false) :: extra
      return ← report level (if level == .declarative then "valid" else "checked") (some columns) none
        cert.after.isNone (some (cert.output.map (fun c => c.type.collation.map CollationId.label)))
        (some ExplainContract.profileName)
        (conditions ++ InitialCatalog.Transfer.conditions ++
          ["EXPLAIN ANALYZE runs the creation. The successor reflects that execution. Plan text and instrumentation are external."])
        (extraFields := extra)
  if let some cert := InitialCatalog.Transfer.decide? statement then
    let profile := some InitialCatalog.Transfer.profileName
    let assumes := conditions ++ InitialCatalog.Transfer.conditions
    match cert.result with
    | .error d => return ← report level bad none (some d) (profileName := profile) (externalConditions := assumes)
    | .ok (after,physical) =>
      if let .explainCommand opts _ := statement then
        let plan := ExplainContract.resultType opts
        let col := Lean.Json.mkObj [("name", toJson "QUERY PLAN"),("type",toJson plan.name),("nullable",toJson false)]
        return ← report level (if level == .declarative then "valid" else "checked") (some [col]) none false
          (some [plan.collation.map CollationId.label]) (some ExplainContract.profileName)
          (assumes ++ ["EXPLAIN ANALYZE runs the creation. Plan text and instrumentation are external."])
          (extraFields := [("catalogUnchanged",toJson false),("outputMaterializationState", MaterializationContract.encode after),
            ("outputTablePlacement", toJson physical)])
      return ← report level (if level == .declarative then "valid" else "checked") (some []) none false (some [])
        profile assumes (extraFields := [("outputMaterializationState", MaterializationContract.encode after),
          ("outputTablePlacement", toJson physical)])
  if let some issue := InitialCatalog.Transfer.refuteDestination? statement then
    let population := match issue.val with
      | "23514" => ["Stock information_schema.yes_or_no based on varchar(3) with the YES or NO check constraint."]
      | "2201B" => ["The stock pg_catalog.pg_class contains rows with non-null relname."]
      | _ => []
    return ← report level bad none
      (some ⟨"postgresql." ++ issue.val,"Invalid source input, query or destination in a creating utility"⟩)
      (profileName := some InitialCatalog.Transfer.profileName)
      (externalConditions := conditions ++ InitialCatalog.Transfer.conditions ++ population)
  if let some cert := InitialCatalog.LookupInputs.decide? statement then
    let profile := some InitialCatalog.LookupInputs.profileName
    let assumptions := conditions ++ InitialCatalog.LookupInputs.conditions
    match cert.result with
    | .error e =>
      return ← report level bad none (some ⟨"postgresql." ++ e.code,e.detail⟩)
        (profileName := profile) (externalConditions := assumptions)
    | .ok cols =>
      return ← report level (if level == .declarative then "valid" else "checked")
        (some (cols.map contractColumnJson)) none true
        (some (cols.map (fun c => c.collation.map CollationId.label))) profile assumptions
  if let .query q := statement then
    if let some cert := InitialCatalog.TableCalls.decide? q then
      let profile := some InitialCatalog.TableCalls.profileName
      match cert.val with
      | .error state =>
        return ← report level bad none
          (some ⟨"postgresql." ++ state, "PostgreSQL rejects this table function invocation or descriptor"⟩)
          (profileName := profile) (externalConditions := conditions)
          (extraFields := [("refutation",toJson "table-call")])
      | .ok cols =>
        return ← report level (if level == .declarative then "valid" else "checked")
          (some (cols.map contractColumnJson)) none true
          (some (cols.map (fun c => c.collation.map CollationId.label))) profile
          (conditions ++ ["Set-returning function effects, cardinality and runtime value conversions are external."])
  if let .explain opts q := statement then
    if (InitialCatalog.TableCalls.explain? opts q).isSome then
      let plan ← reportExplainedQuery level [⟨"QUERY PLAN",ExplainContract.resultType opts,false⟩]
      return withAssumptions plan conditions
  if let some cert := InitialCatalog.MaterializationRegistration.check statement then
    return ← report level (if level == .declarative then "valid" else "checked") (some []) none false (some [])
      (some InitialCatalog.MaterializationRegistration.profileName)
      (conditions ++ InitialCatalog.MaterializationRegistration.conditions)
      (extraFields := [("materializationRegistration",toJson cert.registration)])
  if let some cert := InitialCatalog.SeriesPopulation.check statement then
    return ← report level (if level == .declarative then "valid" else "checked") (some []) none false (some [])
      (some InitialCatalog.SeriesPopulation.profileName)
      (conditions ++ InitialCatalog.SeriesPopulation.conditions)
      (extraFields := [("catalogUnchanged",toJson false),("symbolicPopulation",toJson cert.val)])
  if lexical then
    if let some decided ← reportLateral? level statement conditions then return decided
  if let some cert := InitialCatalog.DescribedTable.check statement then
    return ← report level (if level == .declarative then "valid" else "checked") (some []) none false (some [])
      (some InitialCatalog.DescribedTable.profileName)
      (conditions ++ InitialCatalog.DescribedTable.conditions)
      (extraFields := [("describedSource",toJson cert.val)])
  if let some cert := InitialCatalog.DestinationAnalysis.check statement then
    let profile := some InitialCatalog.DestinationAnalysis.profileName
    let assumptions := conditions ++ InitialCatalog.DestinationAnalysis.conditions
    let valid := if level == .declarative then "valid" else "checked"
    match cert.verdict with
    | .failure code =>
      return ← report level bad none (some ⟨"postgresql." ++ code,"Invalid creating query or destination"⟩)
        (profileName := profile) (externalConditions := assumptions)
    | .registration table =>
      return ← report level valid (some []) none false (some []) profile assumptions
        (extraFields := [("destinationDescriptor",toJson table)])
    | .explanation created =>
      let col := Lean.Json.mkObj [("name","QUERY PLAN"),("type","text"),("nullable",toJson false)]
      return ← report level valid (some [col]) none created.isNone (some [some "default"]) profile assumptions
        (extraFields := [("explainedDestination",toJson created)])
  if let .copyCommand c := statement then
    let streamTable := (c.subject matches .relation ..) &&
      ((c.endpoint == .stdin && c.fromInput) || (c.endpoint == .stdout && !c.fromInput))
    unless streamTable do
      let profile := some InitialCatalog.Transfer.profileName
      let assumes := conditions ++ ["Bootstrap superuser in postgres, UTF8. Transfer data and external I/O are outside the static check."]
      if let some issue := InitialCatalog.Transfer.copyPreparation? c then
        let reason := if issue.val == "42601" then "Unrecognized COPY option" else "Division by zero while planning COPY"
        return ← report level bad none (some ⟨"postgresql." ++ issue.val,reason⟩)
          (profileName := profile) (externalConditions := assumes)
      if let some cert := InitialCatalog.Transfer.copyRejection? c then
        return ← report level bad none (some ⟨"postgresql." ++ cert.error.code,cert.error.detail⟩)
          (profileName := profile) (externalConditions := assumes)
      -- PostgreSQL transforms the query and rejects a SELECT INTO
      -- utility before opening a destination file or checking its path.
      if let .selectInto _ _ q := c.subject then
        if let .file _ := c.endpoint then
          unless !c.fromInput && c.predicate.isNone && c.options.isEmpty &&
              (SelectContract.checkQuery .basicV37 [] [] q).isOk do return reply
          return ← report level bad none (some ⟨"postgresql.0A000","COPY cannot execute SELECT INTO"⟩)
            (profileName := profile) (externalConditions := assumes)
      unless c.endpoint == .stdout || InitialCatalog.Transfer.extraCopyEndpoint c do return reply
      match CopyContract.check .basicV37 [] (some InitialCatalog.Transfer.copyState) c 1024 with
      | .ok cert =>
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none true (some [])
          profile assumes (extraFields := [("copyColumns",toJson (cert.columns.map contractColumnJson)),
            ("copyOptions",toJson cert.format)])
      | .error (.invalid d) =>
        unless d.code.startsWith "postgresql." do return reply
        return ← report level bad none (some d) (profileName := profile) (externalConditions := assumes)
      | _ => return reply
  if let some decision := InitialCatalog.Standalone.decide? statement then
    let common := "A top-level autocommit command by the bootstrap superuser on a writable primary with stock settings, no hooks, event triggers or concurrent changes."
    let (detail,premise) := if decision.val == "08006" then
      ("The subscription port is outside the libpq range.",
       "Empty replication catalogs and free replication capacity, stock libpq 16 with an empty local Unix socket directory and no host address, service or port override. Port validation precedes publisher contact.")
    else
      ("The tablespace directory does not exist.",
       "POSIX tablespace support, only pg_default and pg_global, a searchable filesystem root and no /no entry or link.")
    return ← report level bad none (some ⟨"postgresql." ++ decision.val,detail⟩)
      (profileName := some InitialCatalog.Standalone.profileName) (externalConditions := conditions ++ [common,premise])
  if let .replicationDDL cmd := statement then
    if let some cert := InitialCatalog.Replication.admission? cmd then
      return ← report level (if level == .declarative then "valid" else "checked")
        (some []) none false (some []) (some InitialCatalog.Replication.publisherProfile)
        InitialCatalog.Replication.publisherConditions
        (extraFields := [("stage",toJson "publisher-connection"),("subscriptionRequest",toJson cert.plan)])
    let some result := InitialCatalog.replication cmd | return reply
    match result with
    | .error (d,_) =>
      return ← report level bad none (some d)
        (profileName := some ReplicationContract.profileName)
        (externalConditions := InitialCatalog.replicationConditions)
    | .ok state =>
      let snapshot := (Lean.Json.mkObj [("replicationState",toJson state)]).compress
      let checked ← reportReplication level snapshot false cmd 1024
      if checked.exitCode == 3 then return reply
      return withAssumptions checked InitialCatalog.replicationConditions
  if let .foreignDDL cmd := statement then
    let some verdict := InitialCatalog.Foreign.decide? cmd | return reply
    let profile := some ForeignContract.profileName
    let assumes := InitialCatalog.Foreign.conditions
    match verdict with
    | .accepted c =>
      return ← report level (if level == .declarative then "valid" else "checked") (some []) none
        (c.after == InitialCatalog.Foreign.initial) (some []) profile assumes
        (extraFields := [("outputForeignState",toJson c.after)])
    | .rejected code _ =>
      return ← report level bad none (some ⟨"postgresql." ++ code,"Foreign catalog lookup or wrapper definition failed"⟩)
        (profileName := profile) (externalConditions := assumes)
  if let .foreignTable cmd := statement then
    let some (.rejected code _) := InitialCatalog.Foreign.refuteTable? cmd | return reply
    return ← report level bad none (some ⟨"postgresql." ++ code,"Foreign table definition or lookup failed"⟩)
      (profileName := some ForeignTableContract.profileName)
      (externalConditions := InitialCatalog.Foreign.conditions)
  if let some result ← initialAccess level statement reply then return result
  if let .callableDefinition cmd := statement then
    if let some row := InitialCatalog.Callable.projected? cmd then
      return ← report level (if level == .declarative then "valid" else "checked") (some []) none false (some [])
        (some InitialCatalog.OperatorDDL.profileName) InitialCatalog.Callable.conditions
        (extraFields := [("outputInitialOperator",toJson row.val)])
  if let some result := InitialCatalog.Definitions.decide? (InitialCatalog.OperatorDDL.evaluate statement) then
    let profile := some InitialCatalog.OperatorDDL.profileName
    let assumptions := InitialCatalog.OperatorDDL.conditions
    match result with
    | .reject code _ =>
      return ← report level bad none (some ⟨"postgresql." ++ code,"Operator family or class definition failed"⟩)
        (profileName := profile) (externalConditions := assumptions)
    | .accept rows _ =>
      return ← report level (if level == .declarative then "valid" else "checked") (some []) none false (some [])
        profile assumptions (extraFields := [("addedOperatorFamilyRows",toJson rows)])
  if let some result ← initialDefinition level statement reply then return result
  if statement matches .procedureCall _ | .withStatement _ then
    if let some cert := InitialCatalog.PreparedQueries.check? statement then
      return ← reportDescription level conditions cert
  if let .procedureCall cmd := statement then
    let some (d,proof) := InitialCatalog.Procedure.refute? cmd | return reply
    if let .inferredParameter .. := proof then
      let parse := "Extended protocol Parse and Describe with no predeclared parameter OIDs. The cast fixes $1 as integer. Simple-query analysis and a supplied procedure registry use separate contexts."
      return ← report level bad none (some d) (profileName := some CallContract.profileName)
        (externalConditions := conditions ++ [parse]) (extraFields := [
          ("refutation",toJson "initial-procedure"),("inferredParameterTypes",toJson [contractSqlTypeName .int32])])
    return ← report level bad none (some d) (profileName := some CallContract.profileName)
      (externalConditions := conditions) (extraFields := [("refutation", toJson "initial-procedure")])
  if let .roleDDL cmd := statement then
    if let some cert := InitialCatalog.RoleRegistration.check cmd then
      return ← report level (if level == .declarative then "valid" else "checked") (some []) none false
        (some []) (some RoleContract.profileName) (InitialCatalog.RoleRegistration.conditionsFor cmd)
        (extraFields := [("catalogUnchanged",toJson cert.unchanged),("outputRoleRegistration",cert.report)])
    unless InitialCatalog.useRoleCatalog cmd || InitialCatalog.RoleRegistration.missing cmd do return reply
    let checked ← reportRoleWithPrerequisites level (InitialCatalog.roleSourceFor cmd) false cmd 1024 false
    if checked.exitCode != 3 then return withAssumptions checked InitialCatalog.roleConditions
    let some decision := InitialCatalog.Definitions.decide? (InitialCatalog.RoleDefaults.evaluate cmd)
      | return reply
    let profile := some InitialCatalog.RoleDefaults.profileName
    let assumes := InitialCatalog.RoleDefaults.conditions
    match decision with
    | .reject code _ =>
      return ← report level bad none (some ⟨"postgresql." ++ code, "Invalid persistent role setting"⟩)
        (profileName := profile) (externalConditions := assumes)
    | .accept output _ =>
      return ← report level (if level == .declarative then "valid" else "checked")
        (some []) none (output == InitialCatalog.roleState) (some []) profile assumes
        (outputCatalog := some (InitialCatalog.RoleDefaults.report output))
  if let some session := InitialCatalog.Session.check statement source contractColumnJson then
    let assumptions := conditions ++ session.conditions
    if let some d := session.failure then
      return ← report level bad none (some d) (profileName := some session.profile)
        (externalConditions := assumptions) (extraFields := session.fields)
    return ← report level (if level == .declarative then "valid" else "checked") (some []) none true
      (some []) (some session.profile) assumptions (extraFields := session.fields)
  if reply.exitCode == 3 then
    if let some issue := InitialCatalog.RoutineOptions.refute? statement then
      let reason := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
      let body := statement matches .routine _
      if reason == some (if body then "routine_return" else "language_routine.catalog") then
        let profile := if body then RoutineContract.profileName else LanguageRoutineContract.profileName
        let assumptions := conditions ++
          ["Bootstrap superuser with stock language handlers and validators, check_function_bodies enabled, and no hooks or concurrent catalog changes."]
        return ← report level bad none (some ⟨"postgresql." ++ issue.val.code,issue.val.detail⟩)
          (profileName := some profile) (externalConditions := assumptions)
          (extraFields := [("refutation",toJson "initial-routine-options"),("stage",toJson issue.val.stage)])
  if let .routine r := statement then
    let code := reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?
    if let .ok reason := code then
      if reply.exitCode == 3 && ["routine_signature","operator_signature"].contains reason then
        if let some p := RoutineContract.CatalogSQL.refute? r then
          let assumptions := conditions ++ [
            "Stock PostgreSQL 16.15 resolves the SQL-standard body at definition, with check_function_bodies enabled and no altered hooks or catalogs. No routine is executed."]
          return ← report level bad none (some ⟨"postgresql." ++ p.issue.code,p.issue.detail⟩)
            (profileName := some RoutineContract.profileName) (externalConditions := assumptions)
            (extraFields := [("stage",toJson "sql-body"),("catalogSQLFailure",toJson p.issue.rule)])
        if let some cert := RoutineContract.CatalogSQL.check? r then
          let fields := if cert.signature.outColumns.isEmpty then [] else
            [("routineOutputColumns",toJson (cert.signature.outColumns.map contractColumnJson))]
          let behavior := (RoutineContract.functionBehavior r).toOption.toList.flatMap fun b =>
            [("functionVolatility",toJson b.volatility.keyword),("strictOnNullInput",toJson b.strict),
             ("securityDefiner",toJson b.securityDefiner),("parallelSafety",toJson b.parallelSafety),
             ("plannerCost",.num ⟨b.cost,b.costScale⟩),("plannerRows",.num ⟨b.rows,b.rowsScale⟩)]
          let assumptions := conditions ++ [
            "The stock SQL validator resolves pg_catalog declarations and system relation columns during definition. Function execution, privileges and result cardinality are external."]
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none false
            (some []) (some RoutineContract.profileName) assumptions
            (extraFields := [("stage",toJson "sql-body")] ++ fields ++ behavior)
      if reply.exitCode == 3 && reason == "routine_utility_execution" then
        if let some bound := RoutineContract.SessionExecution.fresh? source then
          return ← reportSessionBody level bound.cert (conditions ++ InitialCatalog.settingsConditions)
        if r.arguments.isEmpty && !r.replace && r.schema.all (· == "public") &&
            !InitialCatalog.routineNames.contains r.name && !InitialCatalog.catalogNames.contains r.name then
          if let some _ := RoutineContract.SessionExecution.missingResult? r then
            return ← report level bad none (some ⟨"postgresql.42P13","A session command cannot supply a scalar SQL function result"⟩)
              (profileName := some RoutineContract.profileName) (externalConditions := conditions)
              (extraFields := [("stage",toJson "sql-body"),("failurePhase",toJson "validation")])
      if let some body := RoutineContract.InitialExecution.check? source r reason then
        let stage := [("stage",toJson "sql-body")]
        let assumptions := conditions ++ body.conditions
        if let some failure := body.failure then
          return ← report level bad none (some failure) (profileName := some RoutineContract.profileName)
            (externalConditions := assumptions) (extraFields := stage)
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none false
          (some []) (some RoutineContract.profileName) assumptions (extraFields := stage)
      if let some d := RoutineContract.InitialCatalog.refute? r reason then
        return ← report level bad none (some d) (profileName := some RoutineContract.profileName)
          (externalConditions := if reason == "routine_property" then conditions ++ InitialCatalog.settingsConditions
                                 else conditions) (extraFields := [("refutation",toJson "initial-routine")])
      if reply.exitCode == 3 && ["cast_type","function_signature","routine_signature"].contains reason then
        if let some cert := InitialCatalog.ExtensionSQL.check? r then
          let failure := InitialCatalog.QueryLookup.Error.noRoutine cert.first.name
          return ← report level bad none (some ⟨"postgresql." ++ failure.code,failure.detail⟩)
            (profileName := some RoutineContract.profileName)
            (externalConditions := conditions ++ ["Definition-time SQL analysis with stock casts and overloads. No extension routines are present. Any newly defined overload has a different input arity."])
            (extraFields := cert.report)
      if reply.exitCode == 3 &&
          ["pg_scalar_operands","routine_property","function_signature","routine_signature"].contains reason then
        if let some cert := InitialCatalog.SQLBodies.check? r then
          let profile := some RoutineContract.profileName
          let fields := [("stage",toJson "sql-body"),("sqlDefinition",cert.info)]
          let assumptions := conditions ++ [
            "Definition-time SQL analysis under the bootstrap owner with stock validators. SQL standard bodies resolve before any other user declarations. Registration includes no call, effect or result cardinality guarantee.",
            "For anonymous record the projected shape witnesses a compatible caller descriptor. The actual caller must independently supply a matching descriptor."]
          if let some name := cert.failure? then
            let missing := InitialCatalog.QueryLookup.Error.noRoutine name
            return ← report level bad none (some ⟨"postgresql." ++ missing.code,missing.detail⟩)
              (profileName := profile) (externalConditions := assumptions) (extraFields := fields)
          return ← report level (if level == .declarative then "valid" else "checked")
            (some []) none false (some []) profile assumptions (extraFields := fields)
      if reply.exitCode == 3 && reason == "routine_signature" then
        let fields := fun n =>
          (InitialCatalog.SystemRelations.descriptors.find? (·.name == n)).map fun d => d.fields.map (·.name)
        let names : RoutineContract.InformationSQL.Names := ⟨fields,InitialCatalog.routineNames⟩
        if let some cert := RoutineContract.InformationSQL.refute? names r then
          return ← report level bad none
            (some ⟨"postgresql." ++ cert.issue.code,"Initial SQL body analysis failed"⟩)
            (profileName := some RoutineContract.profileName)
            (externalConditions := conditions ++ [
              "Stock catalog row descriptors, type and function names, casts and operators. The SQL validator checks this definition before any caller executes."])
            (extraFields := [("stage",toJson "sql-body"),("refutation",toJson "information-schema-input")])
        if let some cert := RoutineContract.InformationSQL.check? r then
          let sig := cert.signature
          unless sig.concrete do return reply
          let info := Lean.Json.mkObj [
            ("inputs",toJson (sig.inputs.map (·.label))),("results",toJson (sig.results.map (·.label))),
            ("fields",toJson sig.fields)]
          let behavior := (RoutineContract.functionBehavior r).toOption.toList.flatMap fun b =>
            [("functionVolatility",toJson b.volatility.keyword),("strictOnNullInput",toJson b.strict),
             ("securityDefiner",toJson b.securityDefiner),("parallelSafety",toJson b.parallelSafety),
             ("plannerCost",.num ⟨b.cost,b.costScale⟩),("plannerRows",.num ⟨b.rows,b.rowsScale⟩)]
          let assumptions := conditions ++ [
            "Stock SQL language, information_schema and pg_catalog definitions, with the bootstrap owner and check_function_bodies enabled. Calls, data-dependent errors, cardinality and volatility promises remain external."]
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none false
            (some []) (some RoutineContract.profileName) assumptions
            (extraFields := [("stage",toJson "sql-body"),("informationSQL",info)] ++ behavior)
        if let some cert := RoutineContract.CompositeArguments.check? true [] r then
          let assumes := conditions ++ RoutineContract.CompositeArguments.conditions
          if !cert.accepted then
            return ← report level bad none (some ⟨"postgresql.42P13","The projection cannot be assigned to the declared result type"⟩)
              (profileName := some RoutineContract.profileName) (externalConditions := assumes) (extraFields := cert.report)
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none false
            (some []) (some RoutineContract.profileName) assumes (extraFields := cert.report)
    return reply
  if let .guc cmd := statement then
    if let some cert := InitialCatalog.EarlyUtility.registry? cmd then
      let (tag,columns) := cert.val
      return ← report level (if level == .declarative then "valid" else "checked")
        (some (columns.map contractColumnJson)) none true
        (some (columns.map (fun c => c.collation.map CollationId.label))) (some InitialCatalog.profileName)
        (conditions ++ InitialCatalog.settingsConditions ++
          ["SHOW ALL describes the result columns. The complete server-specific registry and its rows are external."])
        (extraFields := [("commandTag",toJson tag)])
    let assumptions := conditions ++ InitialCatalog.settingsConditions
    if let some state := InitialCatalog.settings cmd then
      let assumptions := if state.entries.any (·.name == "server_version") then
          assumptions ++ ["The PostgreSQL build is the pinned Ubuntu 16.15-0ubuntu0.24.04.1 package."]
        else assumptions
      let checked ← reportSessionGuc level state cmd 1024 .bootstrap
      if checked.exitCode != 3 then
        return {checked with result := checked.result.setObjVal! "externalConditions" (toJson assumptions)}
    if let some cert := InitialCatalog.registryColumn? cmd then
      let col : SelectContract.OutputColumn := ⟨cert.val,⟨.text,false⟩,some .databaseDefault⟩
      return ← report level (if level == .declarative then "valid" else "checked")
        (some [contractColumnJson col]) none true (some [some CollationId.databaseDefault.label])
        (some InitialCatalog.profileName)
        (assumptions ++ ["SHOW describes the registered name and result type. The effective setting value remains external."])
        (extraFields := [("commandTag",toJson "SHOW")])
    let some state := InitialCatalog.settingsWithHooks cmd | return reply
    let checked ← reportSessionGuc level state cmd 1024
    if checked.exitCode == 3 then return reply
    let assumptions := assumptions ++ ["The backend has an 8 MiB stack limit and the stock setting check hooks."]
    return {checked with result := checked.result.setObjVal! "externalConditions" (toJson assumptions)}
  if let some _ := InitialCatalog.CreateTable.protectedCatalog?
      (InitialCatalog.tableNamespace false) InitialCatalog.Administration.heaps statement then
    return ← report level bad none (some ⟨"postgresql.42501","System catalog modifications are disabled"⟩)
      (profileName := some InitialCatalog.profileName)
      (externalConditions := conditions ++ ["allow_system_table_mods is off."])
      (extraFields := [("refutation",toJson "initial-system-catalog")])
  if let .createTable c := statement then
    if c.schema.any (fun ns => (ns.startsWith "pg_" && ns != "pg_temp") || ns == "information_schema") then return reply
    let temp := c.options.persistence == .temporary || c.schema == some "pg_temp"
    let env := InitialCatalog.CreateTable.declaredCollations c
    let custom := env != CollationEnv.builtin
    let source := if !custom then "{}" else
      (Lean.Json.mkObj [("collations", Lean.Json.mkObj [("encoding",toJson env.encoding),
        ("entries",toJson (env.entries.map fun e => Lean.Json.mkObj [
          ("id",toJson e.id.label),("schema",toJson e.schema),("name",toJson e.name),
          ("encoding",toJson e.encoding),("deterministic",toJson e.deterministic),
          ("exposeUnqualified",toJson e.exposeUnqualified)]))])]).compress
    let storage := {InitialCatalog.storage temp with lz4 := some true, builtinOpclasses := some true}
    let registered ← reportRegisteredCreate level (SelectContract.Profile.basicV37.withCollations env) [] []
      (InitialCatalog.tableNamespace temp) c source 1024 (some storage)
    if registered.exitCode == 3 then
      let some cert := InitialCatalog.CreateTable.refute? c | return reply
      return ← report level bad none (some ⟨"postgresql." ++ cert.error.code, cert.error.detail⟩)
        (profileName := some InitialCatalog.profileName) (externalConditions := conditions ++ cert.error.conditions)
        (extraFields := [("refutation",toJson "initial-create-table")])
    let extra := conditions ++ ["The PostgreSQL 16.15 build supports LZ4 compression."] ++
      (if temp then ["pg_temp identifies the current session's temporary schema."] else []) ++
      (if custom then InitialCatalog.CreateTable.collationConditions else [])
    return withAssumptions registered extra
  let conditions := if statement matches .indexMaintenance _ | .maintenance _ then
      conditions ++ ["A standalone command by the bootstrap superuser connected to postgres, with only pg_default and pg_global tablespaces."]
    else if statement matches .executeInto _ | .explainCommand _ (.executeInto _) then
      conditions ++ ["An empty prepared statement registry, with public and temporary table creation permitted."]
    else conditions
  let conditions := if statement matches .routineRemoval _ | .commentOn _ then
      conditions ++ ["Stock pg_catalog routine multiplicities, kinds and pin status. Only postgres, template0 and template1 databases, and pg_default and pg_global tablespaces exist."]
    else conditions
  let name := some InitialCatalog.profileName
  match InitialCatalog.analyze statement with
  | none =>
    if let some decision := InitialCatalog.Definitions.decide? (InitialCatalog.Administration.evaluate statement) then
      let profile := some InitialCatalog.Administration.profileName
      let assumptions := conditions ++ InitialCatalog.Administration.conditionsFor statement
      match decision with
      | .reject code _ =>
        return ← report level bad none (some ⟨"postgresql." ++ code,
          "Administration command failed during initial catalog or option lookup"⟩)
          (profileName := profile) (externalConditions := assumptions)
      | .accept effect _ =>
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none
          (InitialCatalog.Administration.unchangedDatabase statement effect ||
            (effect matches .absentDatabase _ | .absentTablespace _ | .tablespaceSettings _ [] | .integerCasts [] |
              .extension [] | .maintenance "move all (same tablespace)" _)) (some []) profile assumptions
          (extraFields := [("initialAdministration",toJson effect)])
    if let some decision := InitialCatalog.ObjectAlterations.decide? statement then
      let profile := some InitialCatalog.ObjectAlterations.profileName
      let assumptions := conditions ++ InitialCatalog.ObjectAlterations.conditions
      match decision.val with
      | .rejected issue =>
        return ← report level bad none (some ⟨"postgresql." ++ issue.code,issue.detail⟩)
          (profileName := profile) (externalConditions := assumptions)
      | .updated change =>
        let unchanged := change.before == change.after
        return ← report level (if level == .declarative then "valid" else "checked") (some []) none
          unchanged (some []) profile assumptions
          (extraFields := [("initialRoutineProperty",toJson change)] ++
            (if unchanged then [] else [("catalogUnchanged",toJson false)]))
    let .query q := statement | return reply
    -- A stock collation lookup with no FROM source already has a
    -- specialized rejection. Check it before the wider relation rules.
    if let some cert := InitialCatalog.CollatedSelect.decide? q then
      if let .error n := cert.result then
        return ← report level bad none (some ⟨"postgresql.42704",s!"No visible collation '{n}' for UTF8"⟩)
          (profileName := some InitialCatalog.CollatedSelect.profileName)
          (externalConditions := conditions ++ InitialCatalog.CollatedSelect.conditions)
    if let some (code,detail) := InitialCatalog.SystemRelations.refute? q then
      return ← report level bad none (some ⟨"postgresql." ++ code, detail⟩)
        (profileName := some InitialCatalog.SystemRelations.profileName)
        (externalConditions := conditions)
    if PgCatalogContract.handles [] q then
      let registry : PgCatalogContract.Registry := ⟨PgCatalogContract.relations⟩
      let ordinary := PgCatalogContract.check .basicV37 registry [] [] q 1024
      let output := (ordinary.toOption.map (·.output)) <|>
        ((CTERowsContract.check .basicV37 registry.catalog [] none q 1024).toOption.map (·.output))
      if let some cols := output then
        return ← report level (if level == .declarative then "valid" else "checked")
          (some (cols.map contractColumnJson)) none true
          (some (cols.map (fun c => c.collation.map CollationId.label)))
          (some PgCatalogContract.profileName)
          (conditions ++ ["The stock pg_class, pg_namespace and pg_stat_activity are visible. Execution and row contents are external."])
    if let some (cols,domains) := InitialCatalog.SystemRelations.information? q then
      let types := (domains.zip cols).map fun pair =>
        match pair.1 with
        | some domain => "information_schema." ++ domain
        | none => contractSqlTypeName pair.2.type.base
      return ← report level (if level == .declarative then "valid" else "checked")
        (some (cols.map contractColumnJson)) none true
        (some (cols.map (fun c => c.collation.map CollationId.label)))
        (some InitialCatalog.SystemRelations.profileName)
        (conditions ++ ["The stock information_schema views, domains and columns are visible to the bootstrap superuser. Row visibility and contents are external."])
        (extraFields := [("sqlOutputTypes",toJson types)])
    if let some cols := InitialCatalog.SystemRelations.check? q then
      return ← report level (if level == .declarative then "valid" else "checked")
        (some (cols.map contractColumnJson)) none true
        (some (cols.map (fun c => c.collation.map CollationId.label)))
        (some InitialCatalog.SystemRelations.profileName)
        (conditions ++ ["Bootstrap superuser access to the visible stock pg_catalog tables and views, with the verified PostgreSQL 16.15 column descriptors. Execution and row contents are external."])
    let diagnostic := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
    if diagnostic == some "collation_environment" || level == .executable then
      if let some cert := InitialCatalog.CollatedSelect.decide? q then
        let assumes := conditions ++ InitialCatalog.CollatedSelect.conditions
        let profile := some InitialCatalog.CollatedSelect.profileName
        match cert.result with
        | .error n =>
          return ← report level bad none (some ⟨"postgresql.42704",s!"No visible collation '{n}' for UTF8"⟩)
            (profileName := profile) (externalConditions := assumes)
        | .ok output =>
          return ← report level (if level == .declarative then "valid" else "checked")
            (some (output.map contractColumnJson)) none true
            (some (output.map (fun c => c.collation.map CollationId.label))) profile assumes
    if let some decision := InitialCatalog.Definitions.decide? (InitialCatalog.ScalarOperators.evaluate q) then
      let assumes := conditions ++ InitialCatalog.ScalarOperators.conditions
      let profile := some InitialCatalog.ScalarOperators.profileName
      match decision with
      | .reject code _ =>
        return ← report level bad none
          (some ⟨"postgresql." ++ code, "Stock scalar input, cast or operator resolution failed"⟩)
          (profileName := profile) (externalConditions := assumes)
      | .accept output _ =>
        return ← report level (if level == .declarative then "valid" else "checked")
          (some (output.map contractColumnJson)) none true
          (some (output.map (fun c => c.collation.map CollationId.label))) profile assumes
    let some cert := InitialCatalog.CheckedCalls.check? q | do
      if let some cert := InitialCatalog.Xml.decide? q then
        let assumes := conditions ++ InitialCatalog.Xml.conditions
        let profile := some InitialCatalog.Xml.profileName
        match cert.result with
        | .error code =>
          return ← report level bad none (some ⟨"postgresql." ++ code,"Invalid XML content"⟩)
            (profileName := profile) (externalConditions := assumes)
        | .ok output =>
          return ← report level (if level == .declarative then "valid" else "checked")
            (some (output.map contractColumnJson)) none true
            (some (output.map (fun c => c.collation.map CollationId.label))) profile assumes
      let some cert := InitialCatalog.Functions.check? q | do
        if let some prepared := InitialCatalog.PreparedQueries.check? statement then
          return ← reportDescription level conditions prepared
        let some proof := InitialCatalog.CallResolution.check? q | do
          if callGap then
            if let some cert := InitialCatalog.CallContexts.check? q then
              let assumptions := conditions ++ InitialCatalog.CallContexts.conditions
              let profile := some InitialCatalog.CallContexts.profileName
              match cert.result with
              | .error code =>
                return ← report level bad none
                  (some ⟨"postgresql." ++ code,"Stock function, operator or argument analysis failed"⟩)
                  (profileName := profile) (externalConditions := assumptions)
                  (extraFields := [("refutation",toJson "initial-call-context")])
              | .ok output =>
                return ← report level (if level == .declarative then "valid" else "checked")
                  (some (output.map contractColumnJson)) none true
                  (some (output.map (fun c => c.collation.map CollationId.label))) profile assumptions
          -- The executable aggregate profile can defer WITH before
          -- inspecting its sources. The same stock catalog derivation
          -- is applicable when such a CTE references a stock relation.
          let aggregateCTE := level == .executable && diagnostic == some "aggregate_query" &&
            !q.ctes.isEmpty && (Advanced.queryTableReferences 1024 q).any (fun (ns,n) =>
              ns.all (· == "pg_catalog") && InitialCatalog.relationNames.contains n)
          unless diagnostic == some "system_catalog_snapshot" || aggregateCTE ||
              ((callGap || lexical) && InitialCatalog.CatalogSelect.supplemental q) do return reply
          let assumptions := conditions ++ InitialCatalog.CatalogSelect.conditions
          let profile := some InitialCatalog.CatalogSelect.profileName
          if let some row := InitialCatalog.CatalogSelect.composite? q then
            let output := Lean.Json.mkObj [("name",toJson row.val.label),
              ("type",toJson row.val.relation.name),("nullable",toJson false)]
            return ← report level (if level == .declarative then "valid" else "checked")
              (some [output]) none true (some [none]) profile assumptions
          let some decision := InitialCatalog.CatalogSelect.check? q | return reply
          match decision.result with
          | .error code =>
            return ← report level bad none
              (some ⟨"postgresql." ++ code,InitialCatalog.CatalogSelect.failureDetail code⟩)
              (profileName := profile) (externalConditions := assumptions)
              (extraFields := [("refutation",toJson "initial-catalog-select")])
          | .ok output =>
            return ← report level (if level == .declarative then "valid" else "checked")
              (some (output.map contractColumnJson)) none true
              (some (output.map (fun c => c.collation.map CollationId.label))) profile assumptions
        let assumptions := conditions ++ InitialCatalog.CallResolution.conditions
        let profile := some InitialCatalog.CallResolution.profileName
        match proof.result with
        | .error issue =>
          return ← report level bad none (some ⟨"postgresql." ++ issue.state,issue.phase.detail⟩)
            (profileName := profile) (externalConditions := assumptions)
            (extraFields := [("refutation",toJson "initial-call-resolution")])
        | .ok output =>
          return ← report level (if level == .declarative then "valid" else "checked")
            (some (output.map contractColumnJson)) none true
            (some (output.map (fun c => c.collation.map CollationId.label))) profile assumptions
      let output := cert.result.columns
      return ← report level (if level == .declarative then "valid" else "checked")
        (some (output.map contractColumnJson)) none true
        (some (output.map (fun c => c.collation.map CollationId.label)))
        (some InitialCatalog.Functions.profileName)
        (conditions ++ ["Static call resolution and result description only. Function effects and runtime input processing are external."])
        (extraFields := [("procedureOid",toJson cert.result.oid),("returnsSet",toJson cert.result.returnsSet)])
    match cert.result with
    | .error issue =>
      report level bad none (some ⟨"postgresql." ++ issue.code, issue.detail⟩)
        (profileName := name) (externalConditions := conditions)
        (extraFields := [("refutation",toJson "initial-catalog")])
    | .ok output =>
      report level (if level == .declarative then "valid" else "checked")
        (some (output.map contractColumnJson)) none true
        (some (output.map (fun c => c.collation.map CollationId.label))) name conditions
  | some (.rejected code detail _) =>
    report level bad none (some ⟨"postgresql." ++ code, detail⟩)
      (profileName := name) (externalConditions := conditions)
      (extraFields := [("refutation",toJson "initial-catalog")])
  | some (.unchanged _) =>
    let warning := match statement with
      | .commentOn c => if c.kind == .database then [("warningSqlstate",toJson "3D000")] else []
      | _ => []
    report level (if level == .declarative then "valid" else "checked") (some []) none true (some [])
      name conditions (some (ddlCatalogJson [] "{}")) (("skipped",toJson true) :: warning)

/-- Refine only a deferred body. For a typed script the existing creation
judgment remains the outer answer. The direct API exposes the body first. -/
private def reportPLMutationRows? (script : Bool) (level : Assurance.Level) (source : String)
    (statement : Advanced.Statement) (reply : AssuranceReply) : IO (Option AssuranceReply) := do
  let routine := statement matches .routine _
  let nested := routine && script
  let .ok old := if nested then reply.result.getObjVal? "bodyAssurance" else .ok reply.result
    | return none
  let .ok "unsupported" := old.getObjValAs? String "status" | return none
  let .ok reason := old.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code") | return none
  let assignment := ["environment_type","plpgsql_mutation_rows","plpgsql_write_projection"].contains reason
  let loop := routine && ["environment_type","plpgsql_loop_mutation","plpgsql_query_binding"].contains reason
  let qualified := loop || (routine && reason == "plpgsql_qualified_loop")
  let nestedScope := routine && (statement matches .routine {body := .plpgsql (.namedBlock ..), ..})
  unless (assignment || qualified || nestedScope) && PLMutationRows.supportedSource source do return none
  let .ok ts := Advanced.decodeCatalogJson source | return none
  let .ok (rows,none) := decodePLRowContext source | return none
  let selected : Option (Option SelectContract.Diagnostic × List String × List String × String × Lean.Json) := do
    if nestedScope && rows.isEmpty then
      if let some d := PLScopedDestinations.check? .basicV37 ts statement then
        let names := d.plan.scope.outputs
        return (d.issue,names,PLScopedDestinations.conditions,"scopedDestinations",d.json)
    if loop then
      if let some d := PLLoopRows.check? .basicV37 ts rows statement then
        let names := match d with
          | .proved c => c.plan.command.site.locals.map Prod.fst
          | .rejected _ => []
        return (d.issue,names,PLLoopRows.conditions,"loopRows",d.json)
    if qualified then
      if let some d := PLQualifiedRows.check? .basicV37 ts rows statement then
        let names := match d with
          | .proved c => c.plan.outputs
          | .rejected _ => []
        return (d.issue,names,PLQualifiedRows.conditions,"qualifiedRows",d.json)
    guard assignment
    let d ← PLMutationRows.check? .basicV37 ts rows statement
    let names := match d with
      | .proved c => c.request.site.locals.map Prod.fst
      | .rejected _ => []
    return (d.issue,names,PLMutationRows.conditions,"mutationRows",d.json)
  let some (issue,names,conditions,key,detail) := selected | return none
  let profile := some (if routine then RoutineContract.profileName else PLpgSQL.profileName)
  let fields := [("stage",toJson "plpgsql-body"),(key,detail)]
  let answer ← match issue with
    | none =>
      let columns := names.map fun name => contractColumnJson {name,type := ⟨.int32,true⟩}
      let output := if routine then [("routineOutputColumns",toJson columns)] else []
      report level (if level == .declarative then "valid" else "checked") (some []) none false
        (some []) profile conditions (extraFields := output ++ fields)
    | some error =>
      report level (if level == .declarative then "invalid" else "rejected") none (some error)
        (profileName := profile) (externalConditions := conditions) (extraFields := fields)
  if nested then
    return some {reply with result := reply.result.setObjVal! "bodyAssurance" answer.result}
  if routine then
    let .ok creation := reply.result.getObjVal? "creationAssurance" | return none
    return some {answer with result := answer.result.setObjVal! "creationAssurance" creation}
  return some {answer with initialInline := reply.initialInline}

private def queryScopeGap (q : Advanced.Query) (prior : AssuranceReply) : Bool :=
  prior.exitCode == 3 && (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>=
    Lean.Json.getStr?).toOption.any (fun code =>
      ["aggregate","aggregate_item","aggregate_order_binding","aggregate_query","composite_field",
       "distinct_composite","distinct_on","group_by","group_key","group_key_binding",
       "group_key_comparison","having","lateral_source","record_comparison","row_sublink",
       "scalar_subquery_collation","set_returning_select","subquery","subquery_correlation",
       "system_view_snapshot","table_function_descriptor","table_function_outer_scope",
       "ungrouped_column","unnest_signature","window.declarations","window_query"].contains code ||
      (code == "function_signature" && !q.ctes.isEmpty))

private def expressionResolutionReport? (level : Assurance.Level) (schema : String)
    (s : Advanced.Statement) (prior : AssuranceReply) : IO (Option AssuranceReply) := do
  if prior.exitCode != 3 then return none
  let .ok diagnostic := prior.result.getObjVal? "diagnostic" | return none
  let .ok reason := diagnostic.getObjValAs? String "code" | return none
  let some cert := SelectContract.ExpressionResolution.check? schema reason s | return none
  let c := cert.result
  let profile := (prior.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
  let extras := match (prior.result.getObjVal? "staticContract").toOption with
    | some old => [("staticContract",old)]
    | none => match s with
      | .query q =>
        if reason == "function_signature" then
          (SelectContract.ObligationLookup.check? q false).toList.map (fun a => ("staticContract",a.json))
        else []
      | _ => []
  let fields := ("expressionResolution",c.json.setObjVal! "priorDiagnostic" diagnostic) :: extras
  let conditions := SelectContract.ExpressionResolution.conditions ++ c.conditions
  if let some issue := c.issue then
    return some (← report level (if level == .declarative then "invalid" else "rejected") none (some issue)
      (profileName := profile) (externalConditions := conditions) (extraFields := fields))
  return some (← report level (if level == .declarative then "valid" else "checked")
    (some (c.output.map contractColumnJson)) none c.unchanged (some (c.output.map (fun col => col.collation.map CollationId.label)))
    profile conditions (extraFields := fields))

private def tableSourceReport? (level : Assurance.Level) (schema : String)
    (s : Advanced.Statement) (prior : AssuranceReply) : IO (Option AssuranceReply) := do
  if prior.exitCode != 3 then return none
  let reason := (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
  if !reason.any (["table_function_descriptor","table_function_call"].contains ·) then return none
  let some c := SelectContract.TableSourceLookup.check? schema s | return none
  let profile := (prior.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
  let conditions := SelectContract.TableSourceLookup.conditions
  let extras := match s with
    | .query q => (SelectContract.ObligationLookup.check? q true).toList.map (fun a => ("staticContract",a.json))
    | .routine r => (RoutineContract.SQLCallee.request? r).toList.map (fun a => ("staticContract",a.report contractSqlTypeName))
    | _ => []
  let fields := ("tableSourceLookup",c.json.setObjVal! "priorReason" (toJson reason)) :: extras
  if let some issue := c.issue then
    return some (← report level (if level == .declarative then "invalid" else "rejected") none (some issue)
      (profileName := profile) (externalConditions := conditions) (extraFields := fields))
  return some (← report level (if level == .declarative then "valid" else "checked")
    (some (c.output.map contractColumnJson)) none true (some (c.output.map (fun col => col.collation.map CollationId.label)))
    profile conditions (extraFields := fields))

private def clusterLookup? (level : Assurance.Level) (schema : String)
    (statement : Advanced.Statement) (profile : String) (requirements : Lean.Json) :
    IO (Option AssuranceReply) := do
  let some decision := InitialCatalog.StandaloneUtility.cluster? schema statement | return none
  let conditions := InitialCatalog.Administration.conditionsFor statement
  let fields := [("staticContract",requirements)]
  match decision with
  | .reject code _ =>
    let evidence := Lean.Json.mkObj [("sqlstate",toJson code),("effect",.null)]
    return some (← report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql." ++ code,"Standalone cluster or library check failed"⟩)
      (profileName := some profile) (externalConditions := conditions)
      (extraFields := ("clusterLookup",evidence) :: fields))
  | .accept effect _ =>
    let evidence := Lean.Json.mkObj [("sqlstate",.null),("effect",toJson effect)]
    return some (← report level (if level == .declarative then "valid" else "checked") (some []) none
      (InitialCatalog.StandaloneUtility.unchanged statement effect) (some []) (some profile) conditions
      (extraFields := ("clusterLookup",evidence) :: fields))

/-- The table-only aggregate checker can stop before it requests the
stock descriptors needed to check a catalog query. -/
private def stockAggregateGap (q : Advanced.Query) (reply : AssuranceReply) : Bool :=
  (reply.result.getObjValAs? String "profile").toOption == some AggregateContract.profileName &&
    (reply.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption.any
      (["relation_binding","aggregate_query"].contains ·) &&
    (Advanced.queryTableReferences 1024 q).any (fun (ns,n) =>
      ns.all (· == "pg_catalog") && InitialCatalog.relationNames.contains n)

/-- Give the existing independent contracts first refusal. The coarse
expanded checker may reject supported correlation, or approximate a result
type. Replace its answer only if the original declarative judgment deferred
the same query and the stock scope analysis produces complete evidence. -/
private def baseStatementReport (options : Options) (level : Assurance.Level) (source : String)
    (statement : Advanced.Statement) (schemaInput : Option String := none)
    (reduction : Option PostgresGrammar.ReductionErrors.Failure := PostgresScript.reductionError? source) : IO AssuranceReply := do
  -- Read one schema snapshot for both the existing checker and the
  -- table-independent literal and local-value refinements.
  let closed := level != .syntax && reduction.isNone &&
    (statement matches .routine _ | .routineDeclaration _ | .doBlock _) && options.parameterTypes.isNone &&
    options.transactionState.isNone && options.maxDepth.isNone && options.sequenceState.isNone &&
    options.tablespaceState.isNone && options.commentState.isNone && options.gucState.isNone &&
    options.preparedState.isNone
  let supplied := level != .syntax && reduction.isNone &&
    (InitialCatalog.IsolationUtility.relevant statement ||
      (statement matches .query _ | .view _ | .explain .. | .withStatement _ | .prepared (.prepare _) | .loadLibrary _) || SuppliedUtility.relevant statement || StoredItems.relevant statement ||
      (statement matches .mutationTree (.common true _ (.selectQuery _ none))) ||
      DefinitionPrerequisites.relevant statement || DomainPrerequisites.relevant statement ||
      (DestinationPrerequisites.identify? statement).isSome ||
      (statement matches .transactionControl _ | .twoPhase (.finish ..)) ||
      SuppliedCatalogChecks.relevant statement ||
      (statement matches .databaseDDL _ | .tablespaceDDL _) ||
      (statement matches .extensionDDL _ | .schemaMove _ | .ownedCommand _ | .objectPrivileges _ | .defaultPrivileges _ | .commentOn _) ||
      (statement matches .createCollation _ | .refreshCollation _) ||
      (statement matches .writtenOpFamily _ | .opFamily _) ||
      (statement matches .conversionDDL _ | .createTable _ | .relationAlteration _)) &&
    (schemaInput.isSome || options.schemaFile.isSome) && options.parameterTypes.isNone &&
    options.transactionState.isNone && options.maxDepth.isNone && options.sequenceState.isNone &&
    options.tablespaceState.isNone && options.commentState.isNone && options.gucState.isNone &&
    options.preparedState.isNone
  let schemaInput ← if (closed || supplied) && schemaInput.isNone then options.schemaFile.mapM IO.FS.readFile
    else pure schemaInput
  let reply ← initialStatementReport options level source statement schemaInput reduction
  if (supplied || closed) && (statement matches .view _ | .prepared (.prepare _) | .routine _ | .withStatement _) then
    if let some schema := schemaInput then
      let current := (reply.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
      let prior ← if level == .executable && current == some "sqlean-expanded-v0" then
          statementReportCore options .declarative source statement schemaInput reduction
        else pure reply
      if let some answer ← expressionResolutionReport? level schema statement prior then return answer
      if let some answer ← tableSourceReport? level schema statement prior then return answer
  if supplied && reply.exitCode == 3 && (statement matches .loadLibrary _) then
    if let some schema := schemaInput then
      if let .ok req := reply.result.getObjVal? "staticContract" then
        if let some answer ← clusterLookup? level schema statement LibraryLoadContract.profileName req then
          return answer
  if closed then
    if let some schema := schemaInput then
      if let some answer ← reportPLMutationRows? options.postgresTyped level schema statement reply then
        return answer
  if supplied then
    if let .mutationTree t := statement then
      if reply.exitCode == 3 then
        if let some schema := schemaInput then
          if let some r := SelectContract.RequirementLookup.mutation? schema t then
            return ← report level (if level == .declarative then "invalid" else "rejected") none
              (some ⟨"select.recursive_write","A data-modifying WITH definition cannot read itself"⟩)
              (profileName := some SelectContract.RequirementLookup.profileName)
              (extraFields := [("refutation",toJson "recursive-mutation"),("binding",toJson r.name)])
    if let .withStatement cmd := statement then
      if reply.exitCode == 3 then
        if let some schema := schemaInput then
          if let some refusal := SelectContract.ScopedLookup.write? schema cmd then
            return ← report level (if level == .declarative then "invalid" else "rejected") none
              (some ⟨SelectContract.ScopedLookup.writeCode,"The target of a writable CTE is absent"⟩)
              (profileName := some SelectContract.ScopedLookup.profileName)
              (externalConditions := SelectContract.ScopedLookup.writeConditions)
              (extraFields := [("refutation",toJson "select-required-input"),("staticContract",refusal.json)])
    if statement matches .query _ | .explain .. then
      if let some schema := schemaInput then
        let profile := (reply.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
        let expanded := level == .executable && profile == some "sqlean-expanded-v0"
        if reply.exitCode == 3 || expanded then
          let prior ← if expanded then statementReportCore options .declarative source statement schemaInput reduction
            else pure reply
          let code := (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
          if prior.exitCode == 3 && code.any (SuppliedScopes.applies statement) then
            if let some cert := SuppliedScopes.check? schema statement then
              let name := some SuppliedScopes.profileName
              let conditions := SuppliedScopes.conditions
              match cert.result with
              | .projected output =>
                return ← report level (if level == .declarative then "valid" else "checked")
                  (some (output.map contractColumnJson)) none true
                  (some (output.map (fun c => c.collation.map CollationId.label))) name conditions
              | .explained output => return ← reportExplainedQuery level output conditions
              | .rejected error =>
                return ← report level (if level == .declarative then "invalid" else "rejected") none
                  (some ⟨"postgresql." ++ error.sqlstate,error.detail⟩)
                  (profileName := name) (externalConditions := conditions)
          if prior.exitCode == 3 && (code == some "function_signature" || code == some "cast_type") then
            if let some c := PrivilegeCall.check? schema statement then
              let name := some PrivilegeCall.profileName
              let conditions := PrivilegeCall.conditions
              match c.signature with
              | some p =>
                let col : SelectContract.OutputColumn := ⟨c.site.outputName,⟨.bool,true⟩,none⟩
                return ← report level (if level == .declarative then "valid" else "checked")
                  (some [contractColumnJson col]) none true (some [none]) name conditions
                  (extraFields := [("procedureOid",toJson p.procedure),("returnsSet",toJson false),
                    ("argumentTypeOids",toJson (p.parameters.map PrivilegeCall.Target.oidNumber))])
              | none =>
                return ← report level (if level == .declarative then "invalid" else "rejected") none
                  (some ⟨"postgresql.42883","No visible privilege inquiry accepts these argument types"⟩)
                  (profileName := name) (externalConditions := conditions)
            if expanded && code == some "function_signature" && PrivilegeCall.applies schema statement then
              return ← report level "unsupported" none
                (some ⟨"function_signature","Privilege inquiry arguments need additional analysis"⟩)
                (profileName := some PrivilegeCall.profileName)
          if prior.exitCode == 3 && code.any SuppliedAnalysis.applies then
            if let some cert := SuppliedAnalysis.check? schema statement then
              let name := some SuppliedAnalysis.profileName
              let conditions := SuppliedAnalysis.conditions
              let projected := fun (output : List SelectContract.OutputColumn) (extra : List (String × Lean.Json)) =>
                report level (if level == .declarative then "valid" else "checked")
                  (some (output.map contractColumnJson)) none true
                  (some (output.map (fun c => c.collation.map CollationId.label))) name conditions
                  (extraFields := extra)
              match cert.result with
              | .projected output => return ← projected output []
              | .call output oid many =>
                return ← projected output [("procedureOid",toJson oid),("returnsSet",toJson many)]
              | .explained output => return ← reportExplainedQuery level output conditions
              | .rejected state detail =>
                return ← report level (if level == .declarative then "invalid" else "rejected") none
                  (some ⟨"postgresql." ++ state,detail⟩)
                  (profileName := name) (externalConditions := conditions)
    if SuppliedCatalogChecks.relevant statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        let eligible := reply.exitCode == 3 && prior.any (fun code =>
          ["database.inventory","conversion.catalog","foreign_table.catalog","truncate_namespace",
           "language_routine.catalog"].contains code)
        if eligible || (level == .executable && prior == some "expanded.rejected" && (statement matches .truncate _)) then
          if let some cert := SuppliedCatalogChecks.check? schema statement then
            if let some partialFact := cert.conditionalReport? then
              if reply.exitCode != 3 then
                return ← report level "unsupported" none
                  (some ⟨"truncate_namespace","The current database is needed to check a qualified target"⟩)
                  (profileName := some TruncateContract.profileName)
                  (extraFields := [("staticContract",partialFact)])
              return {reply with result := reply.result.setObjVal! "staticContract" partialFact}
            let reason := cert.finding.error
            return ← report level (if level == .declarative then "invalid" else "rejected") none
              (some ⟨"postgresql." ++ reason.state,reason.message⟩)
              (profileName := some SuppliedCatalogChecks.profileName)
              (externalConditions := reason.conditions)
              (extraFields := [("refutation",toJson "catalog-check")])
    if let .commentOn cmd := statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if reply.exitCode == 3 && prior == some "comment.catalog" then
          if let some analysis := CommentContract.Prerequisites.inspect? schema cmd then
            return {reply with result := reply.result.setObjVal! "staticContract" analysis.json}
    if let .databaseDDL cmd := statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if reply.exitCode == 3 && prior == some "database.inventory" then
          if let some analysis := DatabaseContract.Prerequisites.inspect? schema cmd then
            let fields := [("staticContract",analysis.json)]
            if let some reason := analysis.result then
              let bad := if level == .declarative then "invalid" else "rejected"
              return ← report level bad none (some ⟨reason.code,reason.message⟩)
                (profileName := some DatabaseContract.profileName)
                (externalConditions := DatabaseContract.Prerequisites.conditions)
                (extraFields := ("refutation",toJson "database-declaration") :: fields)
            if let some answer ← clusterLookup? level schema statement DatabaseContract.profileName analysis.json then
              return answer
            return {reply with result := reply.result.setObjVal! "staticContract" analysis.json}
    if let .extensionDDL cmd := statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if reply.exitCode == 3 && prior == some "extension.catalog" then
          if let some analysis := ExtensionContract.Prerequisites.inspect? schema cmd then
            if analysis.failed then
              let bad := if level == .declarative then "invalid" else "rejected"
              return ← report level bad none
                (some ⟨"extension.option_conflict","Conflicting CREATE EXTENSION or UPDATE options."⟩)
                (profileName := some ExtensionContract.profileName)
                (externalConditions := ExtensionContract.Prerequisites.conditions)
                (extraFields := [("refutation",toJson "extension-declaration"),("staticContract",analysis.json)])
            if let some c := ExtensionContract.PackageActions.check? schema cmd then
              let fields := [("packageAction",c.json),("staticContract",analysis.json)]
              let name := some ExtensionContract.profileName
              let conditions := ExtensionContract.PackageActions.conditions
              if let some sqlstate := c.plan.issue then
                return ← report level (if level == .declarative then "invalid" else "rejected")
                  none (some ⟨"postgresql." ++ sqlstate,"Extension package, prerequisite or namespace lookup failed."⟩)
                  (profileName := name) (externalConditions := conditions) (extraFields := fields)
              return ← report level (if level == .declarative then "valid" else "checked")
                (some []) none (c.plan.before == c.plan.after) (some []) name conditions (extraFields := fields)
            return {reply with result := reply.result.setObjVal! "staticContract" analysis.json}
    if let .conversionDDL cmd := statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if reply.exitCode == 3 && prior == some "conversion.catalog" then
          if let some analysis := ConversionContract.Prerequisites.inspect? schema cmd then
            let fields := [("staticContract",analysis.json)]
            if let some reason := analysis.result then
              let bad := if level == .declarative then "invalid" else "rejected"
              return ← report level bad none (some ⟨reason.code,reason.message⟩)
                (profileName := some ConversionContract.profileName)
                (externalConditions := ConversionContract.Prerequisites.conditions)
                (extraFields := ("refutation",toJson "conversion-definition") :: fields)
            if let some c := ConversionContract.Transitions.check? schema cmd then
              let evidence := ("conversionTransition",c.json) :: fields
              let conditions := ConversionContract.Transitions.conditions
              if let some state := c.issue then
                return ← report level (if level == .declarative then "invalid" else "rejected") none
                  (some ⟨"postgresql." ++ state,"Conversion registration failed under the displayed catalog assumptions"⟩)
                  (profileName := some ConversionContract.profileName) (externalConditions := conditions)
                  (extraFields := evidence)
              return ← report level (if level == .declarative then "valid" else "checked")
                (some []) none c.unchanged (some []) (some ConversionContract.profileName) conditions
                (extraFields := ("catalogUnchanged",toJson c.unchanged) :: evidence)
            return {reply with result := reply.result.setObjVal! "staticContract" analysis.json}
    if let .tablespaceDDL cmd := statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if reply.exitCode == 3 && prior == some "tablespace.catalog" then
          if let some analysis := TablespaceContract.Prerequisites.inspect? schema cmd then
            let fields := [("staticContract",analysis.json)]
            if let some reason := analysis.result then
              let bad := if level == .declarative then "invalid" else "rejected"
              return ← report level bad none (some ⟨reason.code,reason.message⟩)
                (profileName := some TablespaceContract.profileName)
                (externalConditions := TablespaceContract.Prerequisites.conditions)
                (extraFields := ("refutation",toJson "tablespace-declaration") :: fields)
            if let some answer ← clusterLookup? level schema statement TablespaceContract.profileName analysis.json then
              return answer
            return {reply with result := reply.result.setObjVal! "staticContract" analysis.json}
    if let .schemaMove cmd := statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if reply.exitCode == 3 && prior == some "schema_move.catalog" then
          if let some ⟨analysis⟩ := SchemaMoveContract.Prerequisites.inspect? schema cmd then
            if let some c := SchemaMoveContract.Transitions.check? schema cmd then
              return ← reportMoveTransition level (some SchemaMoveContract.profileName) c analysis.json
            return {reply with result := reply.result.setObjVal! "staticContract" analysis.json}
    if let .createTable cmd := statement then
      if let some schema := schemaInput then
        let diagnostic := fun (r : AssuranceReply) =>
          (r.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        -- An expanded acceptance alone has no successor catalog. Refine it
        -- only when the same declaration earns the isolated storage proof.
        let accepted := level == .executable && reply.exitCode == 0 &&
          (reply.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption == some "sqlean-expanded-v0"
        let base ← if accepted || (level == .executable && diagnostic reply == some "expanded.rejected") then
            initialStatementReport options .declarative source statement schemaInput reduction
          else pure reply
        let shape := diagnostic base == some "ddl_shape"
        if base.exitCode == 3 && shape then
          if let some decision := DDLContract.IsolatedCreate.check? schema cmd then
            let good := if level == .declarative then "valid" else "checked"
            let physical := DDLContract.IsolatedCreate.heap cmd
            let heap := Lean.Json.mkObj [("table",toJson cmd.name),("persistence",toJson physical.persistence),
              ("onCommit",toJson physical.onCommit)]
            return ← report level good (some []) none false (some [])
              (some DDLContract.IsolatedCreate.profileName) DDLContract.IsolatedCreate.conditions
              (some (ddlCatalogJson decision.proof.output schema)) [("isolatedHeap",heap)]
          if let some registration := DDLContract.IsolatedRegistration.check? schema cmd then
            let good := if level == .declarative then "valid" else "checked"
            return ← report level good (some []) none false (some [])
              (some DDLContract.IsolatedRegistration.profileName) DDLContract.IsolatedRegistration.conditions
              (extraFields := [("catalogUnchanged",toJson false),
                ("tableRegistration",registration.proof.json ddlTableJson)])
        if base.exitCode == 3 && (shape || diagnostic base == some "environment_type") then
          if let some placement := DDLContract.StandalonePlacement.check? schema cmd then
            let good := if level == .declarative then "valid" else "checked"
            return ← report level good (some []) none false (some [])
              (some DDLContract.StandalonePlacement.profileName) (DDLContract.StandalonePlacement.conditions cmd)
              (extraFields := [("catalogUnchanged",toJson false),
                ("tableRegistration",placement.proof.json ddlTableJson)])
          if let some action := DDLContract.DeclarationActions.check? schema cmd then
            let requirements := (base.result.getObjVal? "staticContract").toOption <|>
              (if shape then (DDLContract.CreationPrerequisites.inspect? schema cmd).map (·.json) else none)
            let fields := ("tableDeclarationAction",action.json) ::
              requirements.toList.map (fun r => ("staticContract",r))
            let profile := some DDLContract.DeclarationActions.profileName
            let assumptions := DDLContract.DeclarationActions.conditions
            if let some issue := action.issue then
              return ← report level (if level == .declarative then "invalid" else "rejected")
                none (some issue) (profileName := profile) (externalConditions := assumptions) (extraFields := fields)
            return ← report level (if level == .declarative then "valid" else "checked")
              (some []) none false (some []) profile assumptions
              (extraFields := ("catalogUnchanged",toJson false) :: fields)
        if accepted then return reply
        if base.exitCode == 3 && (shape || diagnostic base == some "ddl_namespace") then
          if let some analysis := DDLContract.CreationPrerequisites.inspect? schema cmd then
            let fields := [("staticContract",analysis.json)]
            let profile := some DDLContract.profileName
            if shape then
              if let some reason := analysis.result then
                let bad := if level == .declarative then "invalid" else "rejected"
                return ← report level bad none (some ⟨reason.code,reason.message⟩)
                  (profileName := profile) (externalConditions := DDLContract.CreationPrerequisites.conditions)
                  (extraFields := ("refutation",toJson "table-declaration") :: fields)
              if let some failure := DDLContract.CreationPrerequisites.missingParent? schema cmd then
                let bad := if level == .declarative then "invalid" else "rejected"
                return ← report level bad none (some ⟨"ddl.parent_table",
                  "The supplied tables omit a required partition or inheritance parent."⟩)
                  (profileName := profile) (externalConditions := DDLContract.CreationPrerequisites.parentConditions)
                  (extraFields := [("refutation",toJson "table-parent"),("staticContract",failure.json analysis)])
            if let some failure := DDLContract.CreationPrerequisites.missingReference? schema cmd then
              let bad := if level == .declarative then "invalid" else "rejected"
              return ← report level bad none (some failure.diagnostic)
                (profileName := profile) (externalConditions := DDLContract.CreationPrerequisites.referenceConditions)
                (extraFields := [("refutation",toJson "foreign-key-target"),("staticContract",failure.json analysis)])
            if shape then
              return ← report level "unsupported" none
                (some ⟨"ddl_shape","Supply the table namespace and storage inventory for this declaration."⟩)
                (profileName := profile) (extraFields := fields)
    if reply.exitCode == 3 then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if let some c := PrivilegeContract.Lookup.inspect? schema statement prior then
          let profile := (reply.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
          let fields := [("staticContract",c.prerequisites),("privilegeLookup",c.json)]
          if let some d := c.issue then
            let bad := if level == .declarative then "invalid" else "rejected"
            return ← report level bad none (some d) (profileName := profile)
              (externalConditions := c.conditions) (extraFields := fields)
          return ← report level (if level == .declarative then "valid" else "checked") (some []) none
            c.unchanged (some []) profile c.conditions (extraFields := fields)
    if let .ownedCommand cmd := statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if reply.exitCode == 3 && prior == some "ownership.state" then
          if let some ⟨analysis⟩ := OwnershipContract.Prerequisites.inspect? schema cmd then
            return {reply with result := reply.result.setObjVal! "staticContract" analysis.json}
    if let .relationAlteration cmd := statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if reply.exitCode == 3 && prior == some "relation_alter.catalog" then
          if let some analysis := RelationAlterContract.Prerequisites.inspect? schema cmd then
            let fields := [("staticContract",analysis.json)]
            if let some reason := analysis.result then
              let bad := if level == .declarative then "invalid" else "rejected"
              return ← report level bad none (some ⟨reason.code,reason.message⟩)
                (profileName := some RelationAlterContract.profileName)
                (externalConditions := RelationAlterContract.Prerequisites.conditions)
                (extraFields := ("refutation",toJson "relation-alteration") :: fields)
            if let some cert := ClosedAlter.actions? schema cmd then
              return ← reportClosedAlter level (some RelationAlterContract.profileName) cert analysis.json
            return {reply with result := reply.result.setObjVal! "staticContract" analysis.json}
    if let some cmd := OperatorFamilyDefinitionContract.Prerequisites.command? statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if reply.exitCode == 3 && prior == some "opfamily.catalog" then
          if let some analysis := OperatorFamilyDefinitionContract.Prerequisites.inspect? schema cmd then
            let fields := [("staticContract",analysis.json)]
            if let some reason := analysis.result then
              let bad := if level == .declarative then "invalid" else "rejected"
              let profile := if statement matches .opFamily _ then OpFamilyContract.profileName
                else OperatorFamilyDefinitionContract.profileName
              return ← report level bad none (some ⟨reason.code,reason.message⟩)
                (profileName := some profile)
                (externalConditions := OperatorFamilyDefinitionContract.Prerequisites.conditions)
                (extraFields := ("refutation",toJson "operator-family-members") :: fields)
            if let some cert := OpFamilyContract.Transitions.check? schema cmd then
              let name := some (if statement matches .opFamily _ then OpFamilyContract.profileName
                else OperatorFamilyDefinitionContract.profileName)
              let conditions := OpFamilyContract.Transitions.conditions
              let details := ("familyTransition",cert.json) :: fields
              if let some code := cert.issue then
                return ← report level (if level == .declarative then "invalid" else "rejected") none
                  (some ⟨"postgresql." ++ code,"Operator class or family lookup and membership checks failed under the indicated catalog."⟩)
                  (profileName := name) (externalConditions := conditions) (extraFields := details)
              return ← report level (if level == .declarative then "valid" else "checked")
                (some []) none cert.unchanged (some []) name conditions (extraFields := details)
            return {reply with result := reply.result.setObjVal! "staticContract" analysis.json}
    if let .createCollation cmd := statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if reply.exitCode == 3 && prior == some "create_collation.catalog" then
          if let some analysis := CollationDefinitionContract.Prerequisites.inspect? schema cmd then
            if analysis.failed then
              let bad := if level == .declarative then "invalid" else "rejected"
              return ← report level bad none
                (some ⟨"create_collation.option_names","Duplicate or unknown CREATE COLLATION option name."⟩)
                (profileName := some CollationDefinitionContract.profileName)
                (externalConditions := CollationDefinitionContract.Prerequisites.conditions)
                (extraFields := [("refutation",toJson "collation-declaration"),("staticContract",analysis.json)])
            if let some c := CollationDefinitionContract.Bindings.create? schema cmd then
              let name := some CollationDefinitionContract.profileName
              let conditions := CollationDefinitionContract.Bindings.createConditions
              let fields := [("staticContract",analysis.json),("collationBinding",c.json)]
              if let some state := c.issue then
                return ← report level (if level == .declarative then "invalid" else "rejected") none
                  (some ⟨"postgresql." ++ state,"The collation declaration fails in the indicated host and schema environment."⟩)
                  (profileName := name) (externalConditions := conditions) (extraFields := fields)
              return ← report level (if level == .declarative then "valid" else "checked")
                (some []) none false (some []) name conditions (extraFields := fields)
            return {reply with result := reply.result.setObjVal! "staticContract" analysis.json}
    if let .refreshCollation ref := statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if reply.exitCode == 3 && prior == some "collation_version.state" then
          if let some ⟨analysis⟩ := CollationVersionContract.Prerequisites.inspect? schema ref then
            return {reply with result := reply.result.setObjVal! "staticContract" analysis.json}
    if let .query q := statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if reply.exitCode == 3 || (level == .executable &&
            prior.any (fun c => c == "expanded.rejected" || c == "cycle_mark")) then
          if let some r := QueryClauseExclusions.inspect? schema q (prior.getD "") then
            let (code,detail) := r.diagnostic
            let bad := if level == .declarative then "invalid" else "rejected"
            return ← report level bad none (some ⟨code,detail⟩)
              (profileName := some "sqlean-basic-select-v0.37") (externalConditions := r.assumptions)
              (extraFields := [("refutation",toJson "query-clause"),("staticContract",r.json)])
    if reply.exitCode == 3 && StoredItems.relevant statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if prior.any (fun c => ["index_definition.context","statistics.catalog"].contains c) then
          if let some cert := StoredItems.check? schema statement then
            let profile := some (if statement matches .indexDefinition _ then IndexDefinitionContract.profileName
              else StatisticsContract.profileName)
            let bad := if level == .declarative then "invalid" else "rejected"
            match cert.conclusion with
            | .pending =>
              if let some target := StoredTarget.check? schema statement then
                return ← reportStoredTarget level profile target
              return {reply with result := reply.result.setObjVal! "staticContract" (StoredItems.report statement none)}
            | .missing .. =>
              return ← report level bad none (some ⟨"postgresql.42P01","Source relation not found on the registered search path."⟩)
                (profileName := profile) (externalConditions := StoredItems.conditions)
                (extraFields := [("refutation",toJson "stored-relation")])
            | .misplaced _ =>
              return ← report level bad none (some ⟨"stored.default_marker","The stored expression list cannot contain this DEFAULT marker."⟩)
                (profileName := profile) (externalConditions := StoredItems.conditions)
                (extraFields := [("refutation",toJson "stored-expression"),("staticContract",StoredItems.report statement (some "stored.default_marker"))])
            | .impossible reason _ =>
              return ← report level bad none (some ⟨reason.code,reason.message⟩)
                (profileName := profile) (externalConditions := StoredItems.conditions)
                (extraFields := [("refutation",toJson "stored-definition"),
                  ("staticContract",StoredItems.report statement (some reason.code))])
    if SuppliedUtility.relevant statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        let gap := reply.exitCode == 3 && prior.any (fun code =>
          ["guc_all","guc_catalog","guc_name","index_maintenance.state","create_text_search.catalog","sequence.catalog",
           "foreign_table.catalog","callable_definition.coverage","routine_utility_execution",
           "language_routine.catalog"].contains code)
        let expanded := level == .executable && prior == some "expanded.rejected" && (statement matches .guc _)
        if gap || expanded then
          if let some proof := SuppliedUtility.check? schema statement then
            if proof.plan.site == .pendingRegistration then
              return {reply with result := reply.result.setObjVal! "staticContract" proof.contract}
            let profile := some SuppliedUtility.profileName
            let conditions := SuppliedUtility.conditions proof.plan.site
            let good := if level == .declarative then "valid" else "checked"
            match proof.outcome with
            | .show columns =>
              if proof.plan.site == .body then
                return ← report level good (some []) none false (some []) profile conditions
                  (extraFields := proof.fields)
              return ← report level good (some (columns.map contractColumnJson)) none true
                (some (columns.map (fun c => c.collation.map CollationId.label))) profile conditions
                (extraFields := [("commandTag",toJson "SHOW")])
            | .reject problem =>
              return ← report level (if level == .declarative then "invalid" else "rejected") none
                (some ⟨"postgresql." ++ problem.state,problem.message⟩) (profileName := profile)
                (externalConditions := conditions)
                (extraFields := ("refutation",toJson "utility-options") :: proof.fields)
    if let .sequenceDDL cmd := statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if reply.exitCode == 3 && prior == some "sequence.catalog" then
          if let some analysis := SequenceContract.Prerequisites.inspect? schema cmd then
            let fields := [("staticContract",analysis.json)]
            if let some reason := analysis.result then
              let bad := if level == .declarative then "invalid" else "rejected"
              return ← report level bad none (some ⟨reason.code,reason.message⟩)
                (profileName := some SequenceContract.profileName)
                (externalConditions := SequenceContract.Prerequisites.conditions)
                (extraFields := ("refutation",toJson "sequence-options") :: fields)
            if options.sequenceState.isNone then
              if let some result := SequenceContract.Target.inspect? schema cmd then
                let extra := [("staticContract",result.json analysis)]
                let conditions := SequenceContract.Target.conditions
                if let some code := result.result.code then
                  return ← report level (if level == .declarative then "invalid" else "rejected")
                    none (some ⟨code,"A required sequence or owning table is absent"⟩)
                    (profileName := some SequenceContract.profileName) (externalConditions := conditions)
                    (extraFields := ("refutation",toJson "sequence-dependency") :: extra)
                return ← report level (if level == .declarative then "valid" else "checked") (some []) none
                  true (some []) (some SequenceContract.profileName) conditions
                  (extraFields := ("skipped",toJson true) :: extra)
              if let some creation := SequenceContract.Creation.check? schema cmd then
                return ← report level (if level == .declarative then "valid" else "checked") (some []) none
                  false (some []) (some SequenceContract.profileName) SequenceContract.Creation.conditions
                  (extraFields := [("staticContract",creation.json analysis)])
            return {reply with result := reply.result.setObjVal! "staticContract" analysis.json}
    if let .guc cmd := statement then
      if let some schema := schemaInput then
        let diagnostic := fun (r : AssuranceReply) =>
          (r.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        let base ← if level == .executable && diagnostic reply == some "expanded.rejected" then
            initialStatementReport options .declarative source statement schemaInput reduction
          else pure reply
        if base.exitCode == 3 && (diagnostic base).any (fun c =>
            ["guc_catalog","guc_name","guc_all"].contains c) then
          if let some identity := SessionGucContract.Identity.report? schema cmd then
            let conditions := identity.conditions
            let name := some GucContract.profileName
            let extra := [("staticContract",identity.json)]
            if let some code := identity.result.action.issue then
              return ← report level (if level == .declarative then "invalid" else "rejected") none
                (some ⟨"postgresql." ++ code,"Session identity change rejected"⟩)
                (profileName := name) (externalConditions := conditions)
                (extraFields := ("refutation",toJson "identity-action") :: extra)
            let tag := (SessionPrerequisites.describe cmd).operation
            return ← report level (if level == .declarative then "valid" else "checked") (some []) none
              (profileName := name) (externalConditions := conditions)
              (extraFields := ("commandTag",toJson tag) :: ("resultRows",Lean.Json.arr #[]) :: extra)
          if let some result := SessionPrerequisites.inspect? schema cmd then
            let fields := [("staticContract",result.json)]
            let name := some GucContract.profileName
            if let some named := SessionGucContract.Identity.namedAssignment? cmd then
              return ← report level (if level == .declarative then "valid" else "checked") (some []) none
                (profileName := name) (externalConditions := named.conditions)
                (extraFields := [("staticContract",named.json result),
                  ("commandTag",toJson result.plan.operation),("resultRows",Lean.Json.arr #[])])
            if let some modes := SessionGucContract.ModePlan.inspect? cmd then
              let conditions := SessionGucContract.ModePlan.conditions
              let extra := [("staticContract",modes.json result)]
              if modes.plan.refused then
                return ← report level (if level == .declarative then "invalid" else "rejected") none
                  (some ⟨"postgresql.22023","Invalid transaction default"⟩)
                  (profileName := name) (externalConditions := conditions)
                  (extraFields := ("refutation",toJson "transaction-modes") :: extra)
              return ← report level (if level == .declarative then "valid" else "checked") (some []) none
                (profileName := name) (externalConditions := conditions)
                (extraFields := ("commandTag",toJson result.plan.operation) :: ("resultRows",Lean.Json.arr #[]) :: extra)
            if let some fixed := SessionGucContract.Stock.Fixed.inspect? cmd then
              return ← report level (if level == .declarative then "invalid" else "rejected") none
                (some ⟨"postgresql." ++ fixed.code,"Stock configuration assignment rejected"⟩)
                (profileName := name) (externalConditions := SessionGucContract.Stock.Fixed.conditions)
                (extraFields := [("refutation",toJson "stock-setting"),("staticContract",fixed.json result)])
            if let some stock := SessionGucContract.Stock.inspect? cmd then
              let conditions := stock.conditions
              let extra := [("staticContract",stock.json result)]
              if let some code := stock.action.issue then
                return ← report level (if level == .declarative then "invalid" else "rejected") none
                  (some ⟨"postgresql." ++ code,"Stock configuration value rejected"⟩)
                  (profileName := name) (externalConditions := conditions)
                  (extraFields := ("refutation",toJson "stock-setting") :: extra)
              return ← report level (if level == .declarative then "valid" else "checked") (some []) none
                (profileName := name) (externalConditions := conditions)
                (extraFields := ("commandTag",toJson result.plan.operation) :: ("resultRows",Lean.Json.arr #[]) :: extra)
            if result.invalidSnapshot then
              let bad := if level == .declarative then "invalid" else "rejected"
              return ← report level bad none (some ⟨"guc.snapshot","The snapshot import cannot succeed"⟩)
                (profileName := name) (externalConditions := SessionPrerequisites.conditions)
                (extraFields := ("refutation",toJson "transaction-snapshot") :: fields)
            if result.invalidReset then
              let bad := if level == .declarative then "invalid" else "rejected"
              return ← report level bad none (some ⟨"guc.reset","A transaction-local setting cannot be reset"⟩)
                (profileName := name) (externalConditions := SessionPrerequisites.conditions)
                (extraFields := ("refutation",toJson "transaction-reset") :: fields)
            if let some c := InitialCatalog.StandaloneUtility.settings? schema cmd then
              let evidence := c.json.setObjVal! "priorReason" (toJson (diagnostic base))
              let additions := ("sessionLookup",evidence) :: fields
              let conditions := InitialCatalog.StandaloneUtility.conditions
              if let some issue := c.issue then
                return ← report level (if level == .declarative then "invalid" else "rejected") none
                  (some issue) (profileName := name) (externalConditions := conditions) (extraFields := additions)
              return ← report level (if level == .declarative then "valid" else "checked")
                (some []) none true (some []) name conditions
                (extraFields := [("commandTag",toJson c.tag),("resultRows",Lean.Json.arr #[]),
                  ("warnings",toJson c.warnings)] ++ additions)
            let current := if level == .executable then
                base.result.setObjVal! "assurance" (toJson "executable")
              else base.result
            return {base with result := current.setObjVal! "staticContract" result.json}
    if reply.exitCode == 3 then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if prior.any (fun c => ["transaction_control_environment","two_phase.inventory"].contains c) then
          if let .transactionControl cmd := statement then
            if let some action := TransactionControlContract.Actions.inspect? schema cmd then
              let conditions := TransactionControlContract.Actions.conditions
              let name := some TransactionControlContract.profileName
              let extra := [("staticContract",action.json)]
              if let some code := action.result.issue then
                return ← report level (if level == .declarative then "invalid" else "rejected") none
                  (some ⟨"postgresql." ++ code,"Transaction control command rejected"⟩)
                  (profileName := name) (externalConditions := conditions)
                  (extraFields := ("refutation",toJson "transaction-action") :: extra)
              return ← report level (if level == .declarative then "valid" else "checked") (some []) none
                (profileName := name) (externalConditions := conditions)
                (extraFields := action.output ++ extra)
            if let some plan := TransactionControlContract.LockActions.inspect? schema cmd then
              return ← report level (if level == .declarative then "valid" else "checked") (some []) none
                (profileName := some TransactionControlContract.profileName)
                (externalConditions := TransactionControlContract.LockActions.conditions)
                (extraFields := [("staticContract",plan.json),("commandTag",toJson "LOCK TABLE")])
          if let some r := TransactionPrerequisites.inspect? schema statement then
            if let some c := TransactionControlContract.EmptyInventory.inspect? schema statement then
              let name := (reply.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
              let fields := [("staticContract",r.json),("transactionLookup",c.json)]
              if let some d := c.issue then
                return ← report level (if level == .declarative then "invalid" else "rejected") none
                  (some d) (profileName := name) (externalConditions := c.conditions) (extraFields := fields)
              return ← report level (if level == .declarative then "valid" else "checked")
                (some []) none true (some []) name c.conditions (extraFields := fields)
            return {reply with result := reply.result.setObjVal! "staticContract" r.json}
        if prior.any (fun c => ["materialization.catalog","query_materialization.coverage",
              "execute_into.coverage","namespace_alias","explain.creation_namespace"].contains c) then
          if let some c := DestinationRegistration.check? schema statement contractColumnJson then
            let profile := (reply.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
            let conditions := DestinationRegistration.conditions ++ DestinationPrerequisites.handlerConditions schema
            let fields := [("destinationRegistration",toJson true)]
            if let some diag := c.issue then
              return ← report level (if level == Assurance.Level.declarative then "invalid" else "rejected") none
                (some diag) (profileName := profile) (externalConditions := conditions) (extraFields := fields)
            let output : List ExplainContract.PlanColumn := match statement with
              | .explainCommand opts _ => [⟨"QUERY PLAN",ExplainContract.resultType opts,false⟩]
              | _ => []
            let columns := output.map fun col =>
              Lean.Json.mkObj [("name",toJson col.name),("type",toJson col.type.name),("nullable",toJson col.nullable)]
            let created := c.output
            let extra := if created.isEmpty then fields else ("catalogUnchanged",toJson false) :: fields ++ created
            return ← report level (if level == Assurance.Level.declarative then "valid" else "checked") (some columns) none
              created.isEmpty (some (output.map (fun col => col.type.collation.map CollationId.label))) profile
              conditions (extraFields := extra)
          let lookup := DestinationExecution.lookup? schema statement contractColumnJson
          if let some (label,issue,conditions,reason) := lookup then
            let profile := (reply.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
            let fields := [("destinationLookup",toJson label)]
            if let some code := issue then
              return ← report level (if level == Assurance.Level.declarative then "invalid" else "rejected") none
                (some ⟨code,reason⟩)
                (profileName := profile) (externalConditions := conditions) (extraFields := fields)
            let output : List ExplainContract.PlanColumn := match statement with
              | .explainCommand opts _ => [⟨"QUERY PLAN",ExplainContract.resultType opts,false⟩]
              | _ => []
            let columns := output.map fun col =>
              Lean.Json.mkObj [("name",toJson col.name),("type",toJson col.type.name),("nullable",toJson col.nullable)]
            return ← report level (if level == Assurance.Level.declarative then "valid" else "checked") (some columns) none true
              (some (output.map (fun col => col.type.collation.map CollationId.label))) profile
              conditions (extraFields := fields)
          if let some r := DestinationPrerequisites.inspect? schema statement then
            if let some (code,detail) := r.problem? then
              let bad := if level == .declarative then "invalid" else "rejected"
              let profile := (reply.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
              return ← report level bad none (some ⟨"destination." ++ code,detail⟩)
                (profileName := profile) (externalConditions := DestinationPrerequisites.conditions)
                (extraFields := [("refutation",toJson "query-destination"),("staticContract",r.json)])
            if let some miss := DestinationSources.exclude? r 1024 then
              let bad := if level == .declarative then "invalid" else "rejected"
              let profile := (reply.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
              return ← report level bad none
                (some ⟨"destination.missing_relation","A source relation or refresh target is absent from the supplied inventory"⟩)
                (profileName := profile) (externalConditions := DestinationSources.conditions)
                (extraFields := [("refutation",toJson "closed-destination-relation"),("staticContract",miss.json r)])
            if prior == some "execute_into.coverage" then
              if let some c := PreparedMaterialization.Projection.check? schema statement then
                let profile := (reply.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
                let conditions := PreparedMaterialization.Projection.conditions
                let fields := [("staticContract",r.json),("preparedProjection",c.json)]
                if let some code := c.issue then
                  return ← report level (if level == .declarative then "invalid" else "rejected") none
                    (some ⟨"postgresql." ++ code,"The source query or destination fails its catalog conditions."⟩)
                    (profileName := profile) (externalConditions := conditions) (extraFields := fields)
                let output : List ExplainContract.PlanColumn := match statement with
                  | .explainCommand opts _ => [⟨"QUERY PLAN",ExplainContract.resultType opts,false⟩]
                  | _ => []
                let columns := output.map fun col =>
                  Lean.Json.mkObj [("name",toJson col.name),("type",toJson col.type.name),("nullable",toJson col.nullable)]
                return ← report level (if level == .declarative then "valid" else "checked") (some columns) none
                  c.unchanged (some (output.map (fun col => col.type.collation.map CollationId.label))) profile
                  conditions (extraFields := ("catalogUnchanged",toJson c.unchanged) :: fields)
            if prior == some "materialization.catalog" then
              if let some c := MaterializationContract.Transitions.check? schema statement then
                let profile := some MaterializationContract.Transitions.profileName
                let conditions := MaterializationContract.Transitions.conditions
                let fields := [("staticContract",r.json),("materializationAction",c.json)]
                if let some code := c.issue then
                  return ← report level (if level == .declarative then "invalid" else "rejected") none
                    (some ⟨"postgresql." ++ code,"The source query or destination fails its catalog conditions."⟩)
                    (profileName := profile) (externalConditions := conditions) (extraFields := fields)
                let output : List ExplainContract.PlanColumn := match statement with
                  | .explainCommand opts _ => [⟨"QUERY PLAN",ExplainContract.resultType opts,false⟩]
                  | _ => []
                let columns := output.map fun col =>
                  Lean.Json.mkObj [("name",toJson col.name),("type",toJson col.type.name),("nullable",toJson col.nullable)]
                return ← report level (if level == .declarative then "valid" else "checked") (some columns) none
                  false (some (output.map (fun col => col.type.collation.map CollationId.label))) profile
                  conditions (extraFields := ("catalogUnchanged",toJson false) :: fields)
            if let some c := InitialCatalog.SchemaMaterialization.destination? schema statement then
              let name := (reply.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
              let fields := [("destinationCreation",c.json),("staticContract",r.json)]
              if let some code := c.issue then
                return ← report level (if level == .declarative then "invalid" else "rejected") none
                  (some ⟨"postgresql." ++ code,"The source query or target failed under the stated catalog assumptions."⟩)
                  (profileName := name) (externalConditions := c.conditions) (extraFields := fields)
              let output : List ExplainContract.PlanColumn := match statement with
                | .explainCommand opts _ => [⟨"QUERY PLAN",ExplainContract.resultType opts,false⟩]
                | _ => []
              let columns := output.map fun col =>
                Lean.Json.mkObj [("name",toJson col.name),("type",toJson col.type.name),("nullable",toJson col.nullable)]
              return ← report level (if level == .declarative then "valid" else "checked") (some columns) none
                c.unchanged (some (output.map (fun col => col.type.collation.map CollationId.label))) name
                c.conditions (extraFields := ("catalogUnchanged",toJson c.unchanged) :: fields)
            return {reply with result := reply.result.setObjVal! "staticContract" r.json}
    if reply.exitCode == 3 && DomainPrerequisites.relevant statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if prior.any (fun c => ["domain.catalog","type_definition.catalog"].contains c) then
          if let some cert := DomainPrerequisites.check? schema statement then
            let profile := some (if statement matches .writtenDomain _ then WrittenDomainContract.profileName
              else TypeDefinitionContract.profileName)
            let bad := if level == .declarative then "invalid" else "rejected"
            let contract := DomainPrerequisites.report statement cert.verdict
            let conditions := DomainPrerequisites.conditions
            match cert.verdict with
            | .pending =>
              if let .typeDefinition cmd := statement then
                if let some effect := TypeDefinitionContract.CompositeCreation.check? schema cmd then
                  return ← report level (if level == .declarative then "valid" else "checked") (some []) none
                    false (some []) profile TypeDefinitionContract.CompositeCreation.conditions
                    (extraFields := [("staticContract",effect.json contract)])
                if let some t := TypeDefinitionContract.Transitions.definition? schema cmd then
                  let items := [("staticContract",contract),("typeTransition",t.json)]
                  if let some state := t.issue then
                    return ← report level bad none
                      (some ⟨"postgresql." ++ state,"Type operation failed under the displayed catalog assumptions"⟩)
                      (profileName := profile) (externalConditions := t.conditions) (extraFields := items)
                  return ← report level (if level == .declarative then "valid" else "checked")
                    (some []) none false (some []) profile t.conditions (extraFields := items)
              if let some result := WrittenDomainContract.Transitions.check? schema statement then
                let extra := [("staticContract",contract),("domainTransition",result.json)]
                let assumptions := WrittenDomainContract.Transitions.conditions
                if let some code := result.issue then
                  return ← report level bad none (some ⟨"postgresql." ++ code,"Domain definition fails in the reported type and value inventory."⟩)
                    (profileName := profile) (externalConditions := assumptions) (extraFields := extra)
                return ← report level (if level == .declarative then "valid" else "checked") (some []) none
                  false (some []) profile assumptions (extraFields := extra)
              return {reply with result := reply.result.setObjVal! "staticContract" contract}
            | .exactFailure state =>
              return ← report level bad none (some ⟨"postgresql." ++ state,"The supplied type namespace determines the domain declaration failure."⟩)
                (profileName := profile) (externalConditions := conditions)
                (extraFields := [("refutation",toJson "domain-namespace")])
            | .impossible why =>
              let (code,detail) := DomainPrerequisites.diagnostic why
              return ← report level bad none (some ⟨code,detail⟩)
                (profileName := profile) (externalConditions := conditions)
                (extraFields := [("refutation",toJson "all-domain-catalogs"),("staticContract",contract)])
            | .duplicate =>
              return ← report level bad none (some ⟨"composite.duplicate","Composite fields require distinct names."⟩)
                (profileName := profile) (externalConditions := conditions)
                (extraFields := [("refutation",toJson "all-composite-catalogs"),("staticContract",contract)])
    if reply.exitCode == 3 && DefinitionPrerequisites.relevant statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if prior.any (fun c => ["base_type.coverage","callable_definition.coverage"].contains c) then
          if let some r := InitialCatalog.StandaloneDefinition.check? schema statement then
            let profile := some (if statement matches .baseType _ then BaseTypeContract.profileName else CallableDefinitionContract.profileName)
            let fields := [("definitionLookup",r.json)] ++ (if r.pending then [("staticContract",DefinitionPrerequisites.report statement none)] else [])
            if let some code := r.issue then
              return ← report level (if level == .declarative then "invalid" else "rejected") none
                (some ⟨"postgresql." ++ code,"Definition fails under the reported type and routine inventory."⟩)
                (profileName := profile) (externalConditions := r.conditions) (extraFields := fields)
            return ← report level (if level == .declarative then "valid" else "checked") (some []) none false (some []) profile r.conditions (extraFields := fields)
          if let some cert := DefinitionPrerequisites.check? schema statement then
            let profile := some (if statement matches .baseType _ then BaseTypeContract.profileName
              else CallableDefinitionContract.profileName)
            let bad := if level == .declarative then "invalid" else "rejected"
            let conditions := DefinitionPrerequisites.prerequisites
            match cert.outcome with
            | .reject reason =>
              return ← report level bad none (some ⟨"postgresql." ++ reason.state,reason.message⟩)
                (profileName := profile) (externalConditions := conditions)
                (extraFields := [("refutation",toJson "definition-namespace")])
            | .universal defect =>
              return ← report level bad none (some ⟨defect.code,defect.message⟩)
                (profileName := profile) (externalConditions := conditions)
                (extraFields := [("refutation",toJson "all-definition-catalogs"),
                  ("staticContract",DefinitionPrerequisites.report statement (some defect))])
            | .shell target after =>
              return ← report level (if level == .declarative then "valid" else "checked")
                (some []) none false (some []) profile
                (conditions ++ ["Shell registration projects the occupied type name and owner. Physical OID allocation and downstream dependencies remain external."])
                (extraFields := [("outputTypeDefinitionState",toJson after),
                  ("outputShellType",DefinitionPrerequisites.shellJson target after)])
            | .deferred =>
              return {reply with result := reply.result.setObjVal! "staticContract" (DefinitionPrerequisites.report statement none)}
          if let .callableDefinition cmd := statement then
            if let some c := CallableDefinitionContract.Actions.check? schema cmd then
              let bad := if level == .declarative then "invalid" else "rejected"
              let actionName := some CallableDefinitionContract.Actions.profileName
              let scope := CallableDefinitionContract.Actions.conditions
              let fields := [("staticContract",c.json)]
              if let some state := c.issue then
                return ← report level bad none
                  (some ⟨"postgresql." ++ state,"The definition fails under the indicated support signatures."⟩)
                  (profileName := actionName) (externalConditions := scope) (extraFields := fields)
              return ← report level (if level == .declarative then "valid" else "checked")
                (some []) none false (some []) actionName scope (extraFields := fields)
    if let .query q := statement then
      if let some schema := schemaInput then
        let profile := (reply.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
        -- A newly resolved scalar in an aggregate can expose a stock
        -- table. Recover the original snapshot obligation so the same
        -- catalog projection certificate is required at both levels.
        let expanded := level == .executable && (profile == some "sqlean-expanded-v0" ||
          (stockAggregateGap q reply && InitialCatalog.StandaloneUtility.accepts schema &&
            PgCatalogContract.handles [] q))
        -- Preserve the existing compact catalog certificate when the
        -- general signature rule can now type the same projection.
        let compact := reply.exitCode == 0 && match q.body with
          | .select s => match s.items, s.source with
            | [.expression (.call path _) _], none
            | [.all none none], some (.rangeFunction (.call path _) ..) =>
              (SelectContract.builtinName path).any fun n =>
                ["array_cat","array_replace","to_json","to_jsonb"].contains n
            | _, _ => false
          | _ => false
        if reply.exitCode == 3 || expanded || compact then
          let refined := (SuppliedBoundary.check? schema q).map (fun proof =>
            (proof.decision,SuppliedBoundary.profileName,SuppliedBoundary.conditions proof.registry,
             SuppliedBoundary.message,["subscript_dimensions","geometric_input","unknown_string_context"])) <|>
            (SuppliedCall.check? schema q).map (fun proof =>
              (proof.decision,SuppliedCall.profileName,SuppliedCall.conditions proof.snapshot,
               SuppliedCall.message,["function_signature","named_function_signature"]))
          if let some (decision,name,conditions,describe,reasons) := refined then
            let prior ← if expanded then statementReportCore options .declarative source statement schemaInput reduction
              else pure reply
            let code := (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
            if prior.exitCode == 3 && code.any reasons.contains then
              let profile := some name
              match decision with
              | .project output =>
                return ← report level (if level == .declarative then "valid" else "checked")
                  (some (output.map contractColumnJson)) none true
                  (some (output.map (fun c => c.collation.map CollationId.label))) profile conditions
              | .reject state =>
                return ← report level (if level == .declarative then "invalid" else "rejected") none
                  (some ⟨"postgresql." ++ state,describe state⟩)
                  (profileName := profile) (externalConditions := conditions)
          if let some refusal := NominalContract.CastLookup.check? schema q then
            let prior ← if expanded then statementReportCore options .declarative source statement schemaInput reduction
              else pure reply
            if prior.exitCode == 3 then
              return ← report level (if level == .declarative then "invalid" else "rejected") none
                (some ⟨NominalContract.CastLookup.code,"A required cast type is missing from the declared namespaces"⟩)
                (profileName := some NominalContract.CastLookup.profileName)
                (externalConditions := NominalContract.CastLookup.conditions)
                (extraFields := [("refutation",toJson "select-cast-type"),("staticContract",refusal.json)])
          if let some _ := SelectContract.StockCallLookup.notation? schema q then
            let prior ← if expanded then statementReportCore options .declarative source statement schemaInput reduction
              else pure reply
            let code := (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
            if prior.exitCode == 3 && code == some "table_function_call" then
              return ← report level (if level == .declarative then "invalid" else "rejected") none
                (some ⟨"select.range_argument_order","Named arguments must form a suffix and use distinct names"⟩)
                (profileName := some SelectContract.StockCallLookup.profileName)
                (extraFields := [("refutation",toJson "range-argument-order")])
          if let some c := SelectContract.StockCallLookup.xml? schema q then
            let prior ← if expanded then statementReportCore options .declarative source statement schemaInput reduction
              else pure reply
            if prior.exitCode == 3 then
              return ← report level (if level == .declarative then "valid" else "checked")
                (some [contractColumnJson c.column]) none true
                (some [c.column.collation.map CollationId.label])
                (some SelectContract.StockCallLookup.xmlProfile) SelectContract.StockCallLookup.xmlConditions
          if let some c := SelectContract.StockCallLookup.project? schema q then
            let prior ← if expanded then statementReportCore options .declarative source statement schemaInput reduction
              else pure reply
            let code := (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
            if compact || (prior.exitCode == 3 && code.any (["function_signature","table_function_descriptor"].contains ·)) then
              return ← report level (if level == .declarative then "valid" else "checked")
                (some [contractColumnJson c.column]) none true
                (some [c.column.collation.map CollationId.label])
                (some SelectContract.StockCallLookup.profileName) SelectContract.StockCallLookup.projectConditions
                (extraFields := [("stockFunction",toJson c.name)])
          if let some r := SelectContract.StockCallLookup.range? schema q then
            let prior ← if expanded then statementReportCore options .declarative source statement schemaInput reduction
              else pure reply
            let code := (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
            if prior.exitCode == 3 && code.any (["table_function_descriptor","table_function_call"].contains ·) then
              return ← report level (if level == .declarative then "invalid" else "rejected") none
                (some ⟨"select.missing_range_function","No visible routine or type can bind the range call"⟩)
                (profileName := some SelectContract.StockCallLookup.profileName)
                (externalConditions := SelectContract.StockCallLookup.rangeConditions)
                (extraFields := [("refutation",toJson "range-function"),("missingRoutine",toJson r.name)])
          if let some r := SelectContract.StockCallLookup.search? schema q then
            let prior ← if expanded then statementReportCore options .declarative source statement schemaInput reduction
              else pure reply
            let code := (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
            if prior.exitCode == 3 && code == some "literal_input" then
              return ← report level (if level == .declarative then "invalid" else "rejected") none
                (some ⟨"select.missing_search_input","The supplied inventory excludes the required text search object"⟩)
                (profileName := some SelectContract.StockCallLookup.profileName)
                (externalConditions := SelectContract.StockCallLookup.searchConditions)
                (extraFields := [("refutation",toJson "text-search-input"),
                  ("searchKind",toJson (if r.dictionary then "dictionary" else "configuration")),
                  ("missingObject",toJson r.raw.toLower)])
          if PgCatalogContract.handles [] q then
            let prior ← if expanded then statementReportCore options .declarative source statement schemaInput reduction
              else pure reply
            let code := (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
            if prior.exitCode == 3 && code == some "system_catalog_snapshot" then
              if let some cert := SelectContract.CatalogProjection.check? schema q then
                let cols := cert.analysis.output
                let conditions := SelectContract.CatalogProjection.conditions
                let contract := Lean.Json.mkObj [("kind",toJson "select-catalog-projection"),
                  ("status",toJson "valid"),("schema",toJson "pg_catalog"),
                  ("relations",toJson (SelectContract.CatalogProjection.names q)),("conditions",toJson conditions)]
                return ← report level (if level == .declarative then "valid" else "checked")
                  (some (cols.map contractColumnJson)) none true
                  (some (cols.map (fun c => c.collation.map CollationId.label)))
                  (some SelectContract.CatalogProjection.profileName) conditions
                  (extraFields := [("staticContract",contract)])
          if let some cert := SelectContract.SearchProjection.check? schema q then
            let prior ← if expanded then statementReportCore options .declarative source statement schemaInput reduction
              else pure reply
            let code := (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
            if prior.exitCode == 3 && code == some "literal_input" then
              let keys := toJson (cert.plan.keys.map SelectContract.SearchProjection.Key.json)
              let column := contractColumnJson cert.plan.column
              let collation := cert.plan.column.collation.map CollationId.label
              let assumptions := SelectContract.SearchProjection.conditions
              let name := some SelectContract.SearchProjection.profileName
              match cert.decision with
              | .ready _ _ =>
                return ← report level (if level == .declarative then "valid" else "checked")
                  (some [column]) none true (some [collation]) name assumptions
                  (extraFields := [("searchInputs",keys)])
              | .absent _ missing .. =>
                return ← report level (if level == .declarative then "invalid" else "rejected") none
                  (some ⟨"select.missing_search_input","The supplied inventory excludes a required text search object"⟩)
                  (profileName := name) (externalConditions := assumptions)
                  (extraFields := [("refutation",toJson "text-search-input"),("searchInputs",keys),
                    ("searchKind",toJson (if missing.dictionary then "dictionary" else "configuration")),
                    ("missingObject",toJson missing.raw.toLower)])
              | .unresolved _ =>
                if IndexContract.Lookup.compact schema then
                  if let some _ := cert.plan.binding? then
                    let scope := SelectContract.SearchProjection.bindingConditions
                    let plan := Lean.Json.mkObj [("kind",toJson "select-text-search"),("status",toJson "valid"),
                      ("resolution",toJson "conditional"),("binding",cert.plan.inventoryJson),
                      ("requiredCatalog",toJson "textSearchState"),("searchInputs",keys),
                      ("columnIfBound",column),("collationIfBound",toJson collation),
                      ("conditions",toJson scope)]
                    return ← report level (if level == .declarative then "valid" else "checked")
                      (some [column]) none true (some [collation]) name scope
                      (extraFields := [("searchInputs",keys),("staticContract",plan)])
                if reply.exitCode == 3 then
                  let plan := Lean.Json.mkObj [("kind",toJson "select-text-search"),("status",toJson "unsupported"),
                    ("requiredCatalog",toJson "textSearchState"),("searchInputs",keys),
                    ("columnIfBound",column),("collationIfBound",toJson collation),
                    ("conditions",toJson assumptions)]
                  return {reply with result := reply.result.setObjVal! "staticContract" plan}
          if let some c := SelectContract.RequiredCallLookup.recursive? schema q then
            let prior ← if expanded then statementReportCore options .declarative source statement schemaInput reduction
              else pure reply
            if prior.exitCode == 3 then
              let name := some SelectContract.RequiredCallLookup.profileName
              let bad := if level == .declarative then "invalid" else "rejected"
              match c.result with
              | .cycle a b _ =>
                return ← report level bad none
                  (some ⟨"select.cte_cycle","Two recursive WITH definitions require each other"⟩)
                  (profileName := name)
                  (extraFields := [("refutation",toJson "recursive-order"),("bindings",toJson [a,b])])
              | .count n _ =>
                return ← report level bad none
                  (some ⟨"select.recursive_count","A recursive term cannot aggregate its own reference"⟩)
                  (profileName := name)
                  (extraFields := [("refutation",toJson "recursive-count"),("binding",toJson n)])
              | .forward a b cols _ =>
                return ← report level (if level == .declarative then "valid" else "checked")
                  (some (cols.map contractColumnJson)) none true
                  (some (cols.map (fun col => col.collation.map CollationId.label)))
                  name SelectContract.RequiredCallLookup.forwardConditions
                  (extraFields := [("analysisOrder",toJson [a,b])])
          if let some conflict := SelectContract.RequirementLookup.conflict? schema q then
            let prior ← if expanded then statementReportCore options .declarative source statement schemaInput reduction
              else pure reply
            if prior.exitCode == 3 then
              return ← report level (if level == .declarative then "invalid" else "rejected") none
                (some ⟨"select.recursive_collation","The recursive arm conflicts with the seed collation"⟩)
                (profileName := some SelectContract.RequirementLookup.profileName)
                (extraFields := [("refutation",toJson "recursive-collation"),
                  ("collations",toJson [conflict.left,conflict.right])])
          if let some r := SelectContract.RequirementLookup.check? schema q then
            let prior ← if expanded then statementReportCore options .declarative source statement schemaInput reduction
              else pure reply
            if prior.exitCode == 3 then
              return ← report level (if level == .declarative then "invalid" else "rejected") none
                (some ⟨r.issue.1,r.issue.2⟩)
                (profileName := some SelectContract.RequirementLookup.profileName)
                (externalConditions := r.conditions) (extraFields := r.fields)
          if let some r := SelectContract.RequiredCallLookup.check? schema q then
            let prior ← if expanded then statementReportCore options .declarative source statement schemaInput reduction
              else pure reply
            if prior.exitCode == 3 then
              return ← report level (if level == .declarative then "invalid" else "rejected") none
                (some ⟨r.diagnostic.1,r.diagnostic.2⟩)
                (profileName := some SelectContract.RequiredCallLookup.profileName)
                (externalConditions := r.conditions) (extraFields := r.fields)
          if let some refusal := SelectContract.DependencyLookup.scan schema 1024 (.query q) then
            let prior ← if expanded then statementReportCore options .declarative source statement schemaInput reduction
              else pure reply
            if prior.exitCode == 3 then
              return ← report level (if level == .declarative then "invalid" else "rejected") none
                (some ⟨refusal.code,"A relation required during SELECT analysis is absent"⟩)
                (profileName := some SelectContract.DependencyLookup.profileName)
                (externalConditions := refusal.conditions)
                (extraFields := [("refutation",toJson "select-dependency"),("staticContract",refusal.json)])
          if let some refusal := SelectContract.ScopedLookup.scan schema 1024 [] (.query q) then
            let prior ← if expanded then statementReportCore options .declarative source statement schemaInput reduction
              else pure reply
            if prior.exitCode == 3 then
              return ← report level (if level == .declarative then "invalid" else "rejected") none
                (some ⟨refusal.code,"A required relation cannot be bound during SELECT analysis"⟩)
                (profileName := some SelectContract.ScopedLookup.profileName)
                (externalConditions := refusal.conditions)
                (extraFields := [("refutation",toJson "select-required-input"),("staticContract",refusal.json)])
    if statement matches .query _ | .withStatement _ | .mutationTree _ then
      if let some schema := schemaInput then
        let current := (reply.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
        let expanded := level == .executable && current == some "sqlean-expanded-v0"
        if reply.exitCode == 3 || expanded then
          let prior ← if expanded then statementReportCore options .declarative source statement schemaInput reduction
            else pure reply
          if prior.exitCode == 3 then
            let code := (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption.getD ""
            if let some c := SelectContract.JointLookup.check? schema code statement then
              if let some result := SelectContract.JointLookup.summary c.witness then
                let name := some SelectContract.JointLookup.profileName
                let conditions := SelectContract.JointLookup.conditions ++ result.conditions
                let fields := ("derivationProfile",toJson result.basis) :: result.details
                match result.decision with
                | .valid cols =>
                  return ← report level (if level == .declarative then "valid" else "checked")
                    (some (cols.map contractColumnJson)) none true
                    (some (cols.map (fun c => c.collation.map CollationId.label)))
                    name conditions (extraFields := fields)
                | .invalid reason detail =>
                  return ← report level (if level == .declarative then "invalid" else "rejected") none
                    (some ⟨reason,detail⟩) (profileName := name)
                    (externalConditions := conditions) (extraFields := fields)
            if let .query q := statement then
              if IndexContract.Lookup.compact schema then
                if let .ok [] := Advanced.decodeCatalogJson schema then
                  if ["cast_type","type_catalog_missing"].contains code then
                    if let some cert := SelectContract.ObligationLookup.project? q then
                      return ← report level (if level == .declarative then "valid" else "checked")
                        (some (cert.columns.map contractColumnJson)) none true
                        (some (cert.columns.map (fun c => c.collation.map CollationId.label)))
                        (some SelectContract.ObligationLookup.profileName) SelectContract.ObligationLookup.conditions
                        (extraFields := [("procedureOid",toJson cert.procedure)])
                  if code == "table_function_descriptor" then
                    if let some c := SelectContract.RangeProjection.check? schema q then
                      let cols := c.analysis.output
                      let app := (SelectContract.ObligationLookup.check? q true).toList.map
                        (fun a => ("application",a.json))
                      return ← report level (if level == .declarative then "valid" else "checked")
                        (some (cols.map contractColumnJson)) none true
                        (some (cols.map (fun col => col.collation.map CollationId.label)))
                        (some SelectContract.RangeProjection.profileName) SelectContract.RangeProjection.conditions
                        (extraFields := ("staticContract",c.json) :: app)
                    if let some c := SelectContract.RangeActions.check? schema q then
                      let name := some SelectContract.RangeActions.profileName
                      let conditions := SelectContract.RangeActions.conditions
                      let app := (SelectContract.ObligationLookup.check? q true).toList.map
                        (fun a => ("application",a.json))
                      let fields := ("staticContract",c.json) :: app
                      if let some state := c.issue then
                        return ← report level (if level == .declarative then "invalid" else "rejected") none
                          (some ⟨"postgresql." ++ state,"The table function cannot be analyzed under the reported PostgreSQL bindings."⟩)
                          (profileName := name) (externalConditions := conditions) (extraFields := fields)
                      return ← report level (if level == .declarative then "valid" else "checked")
                        (some c.columns) none true (some c.collations) name conditions (extraFields := fields)
                  if code == "function_signature" then
                    if let some c := SelectContract.FunctionProjection.check? schema q then
                      let app := (SelectContract.ObligationLookup.check? q false).toList.map
                        (fun a => ("application",a.json))
                      return ← report level (if level == .declarative then "valid" else "checked")
                        (some c.columns) none true (some c.collations)
                        (some SelectContract.FunctionProjection.profileName) SelectContract.FunctionProjection.conditions
                        (extraFields := ("staticContract",c.json) :: app)
                    if let some c := SelectContract.CallActions.check? schema q then
                      let name := some SelectContract.CallActions.profileName
                      let conditions := SelectContract.CallActions.conditions
                      let app := (SelectContract.ObligationLookup.check? q false).toList.map
                        (fun a => ("application",a.json))
                      let fields := ("staticContract",c.json) :: app
                      if let some state := c.issue then
                        return ← report level (if level == .declarative then "invalid" else "rejected") none
                          (some ⟨"postgresql." ++ state,"The call cannot be analyzed under the reported PostgreSQL bindings."⟩)
                          (profileName := name) (externalConditions := conditions) (extraFields := fields)
                      return ← report level (if level == .declarative then "valid" else "checked")
                        (some c.columns) none true (some c.collations) name conditions (extraFields := fields)
                    if let some c := SelectContract.CallResolution.check? schema q then
                      let name := some SelectContract.CallResolution.profileName
                      let conditions := SelectContract.CallResolution.conditions
                      let app := (SelectContract.ObligationLookup.check? q false).toList.map
                        (fun a => ("application",a.json))
                      let fields := ("staticContract",c.json) :: app
                      if let some state := c.issue then
                        return ← report level (if level == .declarative then "invalid" else "rejected") none
                          (some ⟨"postgresql." ++ state,"The call cannot be analyzed under the reported PostgreSQL bindings."⟩)
                          (profileName := name) (externalConditions := conditions) (extraFields := fields)
                      return ← report level (if level == .declarative then "valid" else "checked")
                        (some c.columns) none true (some c.collations) name conditions (extraFields := fields)
                  if ["function_signature","named_function_signature"].contains code then
                    if let some c := SelectContract.CallBindings.check? schema q then
                      let name := some SelectContract.CallBindings.profileName
                      let conditions := SelectContract.CallBindings.conditions
                      let app := (SelectContract.ObligationLookup.check? q false).toList.map
                        (fun a => ("application",a.json))
                      let fields := ("staticContract",c.json code) :: app
                      if let some state := c.issue then
                        return ← report level (if level == .declarative then "invalid" else "rejected") none
                          (some ⟨"postgresql." ++ state,"The declared routine or input binding fails during analysis."⟩)
                          (profileName := name) (externalConditions := conditions) (extraFields := fields)
                      return ← report level (if level == .declarative then "valid" else "checked")
                        (some c.columns) none true (some c.collations) name conditions (extraFields := fields)
                  if code == "cast_type" then
                    if let some c := SelectContract.ExtensionProjection.check? schema q then
                      return ← report level (if level == .declarative then "valid" else "checked")
                        (some [c.columnJson]) none true (some [c.collation])
                        (some SelectContract.ExtensionProjection.profileName) SelectContract.ExtensionProjection.conditions
                        (extraFields := [("staticContract",c.json)])
                    if let some c := SelectContract.CastActions.check? schema q then
                      return ← report level (if level == .declarative then "valid" else "checked")
                        (some c.columns) none true (some c.collations)
                        (some SelectContract.CastActions.profileName) SelectContract.CastActions.conditions
                        (extraFields := [("staticContract",c.json)])
                  if code == "type_catalog_missing" then
                    if let some c := SelectContract.TypeProjection.check? schema q then
                      let name := some SelectContract.TypeProjection.profileName
                      let conditions := SelectContract.TypeProjection.conditions
                      let fields := [("staticContract",c.json)]
                      if let some state := c.issue then
                        return ← report level (if level == .declarative then "invalid" else "rejected") none
                          (some ⟨"postgresql." ++ state,SelectContract.TypeProjection.message state⟩)
                          (profileName := name) (externalConditions := conditions) (extraFields := fields)
                      return ← report level (if level == .declarative then "valid" else "checked")
                        (some [c.columnJson]) none true (some [c.collation]) name conditions
                        (extraFields := fields)
                  if ["cast_type","type_catalog_missing"].contains code then
                    if let some c := SelectContract.TypeBindings.check? schema q then
                      let name := some SelectContract.TypeBindings.profileName
                      let conditions := SelectContract.TypeBindings.conditions
                      let fields := [("staticContract",c.json)]
                      if let some state := c.issue then
                        return ← report level (if level == .declarative then "invalid" else "rejected") none
                          (some ⟨"postgresql." ++ state,"The supplied type definitions reject this expression during parse analysis."⟩)
                          (profileName := name) (externalConditions := conditions) (extraFields := fields)
                      return ← report level (if level == .declarative then "valid" else "checked")
                        (some c.columns) none true (some c.collations) name conditions (extraFields := fields)
                  if code == "collation_environment" then
                    if let some c := CollationDefinitionContract.Bindings.select? schema q then
                      let name := some CollationDefinitionContract.Bindings.profileName
                      let conditions := CollationDefinitionContract.Bindings.selectConditions
                      let fields := [("collationBinding",c.json)]
                      return ← report level (if level == .declarative then "valid" else "checked")
                        (some (c.columns.map contractColumnJson)) none true
                        (some (c.columns.map (fun col => col.collation.map CollationId.label))) name conditions
                        (extraFields := fields)
                  if let some answer ← expressionResolutionReport? level schema statement prior then return answer
                  if let some answer ← tableSourceReport? level schema statement prior then return answer
                  let rangeSite := ["table_function_descriptor","table_function_call"].contains code
                  if reply.exitCode == 3 && (rangeSite || ["function_signature","named_function_signature"].contains code) &&
                      (reply.result.getObjVal? "staticContract").toOption.isNone then
                    if let some need := SelectContract.ObligationLookup.check? q rangeSite then
                      return {reply with result := reply.result.setObjVal! "staticContract" need.json}
    if statement matches .query _ | .view _ then
      let current := (reply.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
      let expanded := level == .executable && current == some "sqlean-expanded-v0"
      let prior ← if expanded then statementReportCore options .declarative source statement schemaInput reduction
        else pure reply
      let reason := (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
      if prior.exitCode == 3 && reason.any (["system_catalog_snapshot","system_view_snapshot"].contains ·) then
        if let some schema := schemaInput then
          if let some cert := SelectContract.SystemSources.check? schema statement then
            let profile := (prior.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
            let plan := cert.plan
            let fields := [("systemSource",plan.json.setObjVal! "priorReason" (toJson reason))]
            let assumptions := SelectContract.SystemSources.conditions
            if let some d := plan.issue then
              return ← report level (if level == .declarative then "invalid" else "rejected")
                none (some d) (profileName := profile) (externalConditions := assumptions)
                (extraFields := fields)
            let types := plan.domains.toList.map fun domains =>
              ("sqlOutputTypes",toJson ((domains.zip plan.output).map fun pair =>
                match pair.1 with
                | some domain => "information_schema." ++ domain
                | none => contractSqlTypeName pair.2.type.base))
            return ← report level (if level == .declarative then "valid" else "checked")
              (some (plan.output.map contractColumnJson)) none true
              (some (plan.output.map (fun c => c.collation.map CollationId.label)))
              profile assumptions (extraFields := fields ++ types)
      if prior.exitCode == 3 && reason == some "pg_scalar_operands" then
        if let some schema := schemaInput then
          if let some cert := SelectContract.ScalarOperands.check? schema statement then
            let profile := (prior.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
            let plan := cert.plan
            let fields := [("scalarOperands",plan.json)]
            if let some state := plan.issue then
              return ← report level (if level == .declarative then "invalid" else "rejected") none
                (some ⟨"postgresql." ++ state,"Scalar operand analysis failed under the displayed catalog assumptions"⟩)
                (profileName := profile) (externalConditions := plan.conditions) (extraFields := fields)
            return ← report level (if level == .declarative then "valid" else "checked")
              (some plan.columns) none plan.view.isNone (some plan.collations)
              profile plan.conditions (extraFields := fields)
    if statement matches .query _ | .explain .. then
      let current := (reply.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
      let expanded := level == .executable && current == some "sqlean-expanded-v0"
      let prior ← if expanded then statementReportCore options .declarative source statement schemaInput reduction
        else pure reply
      if prior.exitCode == 3 then
        let reason := (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if reason.any (SelectContract.WindowSources.applies statement) then
          if let some schema := schemaInput then
            if let some c := SelectContract.WindowSources.check? schema statement then
              let proof := c.json.setObjVal! "priorReason" (toJson reason)
              let assumptions := SelectContract.WindowSources.conditions
              if let some d := c.issue then
                let profile := (prior.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
                return ← report level (if level == .declarative then "invalid" else "rejected")
                  none (some d) (profileName := profile) (externalConditions := assumptions)
                  (extraFields := [("querySource",proof)])
              let plan ← reportExplainedQuery level c.output assumptions
              return {plan with result := plan.result.setObjVal! "querySource" proof}
  if closed && (reply.exitCode == 3 || reply.exitCode == 1) then
    if let .routine r := statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        -- A procedure-only application registry can test literal input before
        -- considering the stock regclass candidate or the required function kind.
        let retry := if reply.exitCode == 3 then
            ["function_signature","routine_return","call_overload","call_coercion","routine.default_operand"]
          else ["postgresql.22P02","postgresql.42809"]
        if prior.any retry.contains && (Advanced.decodeCatalogJson schema).toOption.any (·.isEmpty) then
          if let some cert := RoutineContract.SQLNextval.check? r schema then
            let fields := [("stage",toJson "sql-body"),("nextvalOverload",cert.detail)]
            let conditions := RoutineContract.SQLNextval.conditions
            let profile := some RoutineContract.profileName
            if let some state := cert.issue then
              return ← report level (if level == .declarative then "invalid" else "rejected")
                none (some ⟨"postgresql." ++ state,RoutineContract.SQLNextval.message state⟩)
                (profileName := profile) (externalConditions := conditions) (extraFields := fields)
            return ← report level (if level == .declarative then "valid" else "checked")
              (some []) none false (some []) profile conditions (extraFields := fields)
  if closed && reply.exitCode == 3 then
    if let .doBlock p := statement then
      let schema := schemaInput.getD "{\"tables\":[]}"
      if let .ok catalog := Advanced.decodeCatalogJson schema then
        if let some cert := PLpgSQL.ControlEntry.checkInline? catalog schema p then
          let prior := reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?
          if prior.toOption == some cert.val.reason then
            if let some issue := cert.val.issue then
              let answer ← report level (if level == .declarative then "invalid" else "rejected")
                none (some issue) (profileName := some PLpgSQL.profileName)
                (externalConditions := cert.val.conditions)
                (extraFields := ("stage",toJson "plpgsql-body") :: cert.val.fields)
              return {answer with initialInline := reply.initialInline}
  if closed && (reply.exitCode == 3 || reply.exitCode == 1) then
    if let some schema := schemaInput then
      if let .routine r := statement then
        let code := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        -- Procedure selection precedes input conversion in a function expression.
        let inputError := code.any (["postgresql.22P02","postgresql.22003","postgresql.22001"].contains ·)
        if (inputError || code.any (["function_signature","function_binding","function_result","table_function_descriptor",
              "named_function_signature"].contains ·) ||
              (code.any (["routine_return","call_overload","call_coercion"].contains ·) &&
                RoutineContract.SQLCallee.additionalPath schema)) &&
            (Advanced.decodeCatalogJson schema).toOption.any (·.isEmpty) then
          if code == some "named_function_signature" &&
              (PLpgSQL.LocalValue.tablesOnly schema || RoutineContract.SQLCallee.suppliedRegistry schema) then
            if let some refusal := RoutineContract.SQLCallee.refuse? r then
              return ← report level (if level == .declarative then "invalid" else "rejected")
                none (some refusal.issue.diagnostic) (profileName := some RoutineContract.profileName)
                (externalConditions := ["SQL body analysis with stock argument types and operators. Creation privileges and signature availability are external."])
                (extraFields := [("stage",toJson "sql-body"),("refutation",toJson "before-callee-lookup")])
          if let some req := RoutineContract.SQLCallee.request? r then
            if !inputError && PLpgSQL.LocalValue.tablesOnly schema then
              return {reply with result := reply.result.setObjVal! "staticContract" (req.report contractSqlTypeName)}
            if let some cert := (RoutineContract.SQLCallee.specialize? req schema).filter
                (fun c => !inputError || c.issue == some "42809") then
              let profile := some RoutineContract.profileName
              let conditions := RoutineContract.SQLCallee.conditions
              let fields := [("stage",toJson "sql-body"),("sqlCallee",cert.detail contractSqlTypeName)]
              if let some state := cert.issue then
                let reason := if state == "42804" then "The selected default cannot supply the declared input type"
                  else if state == "42704" then "The aggregate cannot form an array of void"
                  else SuppliedCall.message state
                return ← report level (if level == .declarative then "invalid" else "rejected")
                  none (some ⟨"postgresql." ++ state,reason⟩) (profileName := profile)
                  (externalConditions := conditions) (extraFields := fields)
              return ← report level (if level == .declarative then "valid" else "checked")
                (some []) none false (some []) profile conditions (extraFields := fields)
  if closed && reply.exitCode == 3 then
    if let some schema := schemaInput then
      if let .ok catalog := Advanced.decodeCatalogJson schema then
        let empty := catalog.isEmpty && PLpgSQL.LocalValue.tablesOnly schema
        let code := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if code.any (["routine_composite_descriptor","cast_type"].contains ·) &&
            RoutineContract.SQLRowConstructor.compact schema then
          if let .routine r := statement then
            if let .ok (composites,_) := decodePLRowContext schema then
              if let some cert := RoutineContract.SQLRowConstructor.check? (catalog ++ composites) r then
                let profile := some RoutineContract.profileName
                let conditions := RoutineContract.SQLRowConstructor.conditions
                let fields := [("stage",toJson "sql-body"),("rowConstructor",cert.report contractSqlTypeName)]
                if let some (_,problem) := cert.issue then
                  return ← report level (if level == .declarative then "invalid" else "rejected")
                    none (some ⟨"postgresql.42846",problem.message⟩)
                    (profileName := profile) (externalConditions := conditions) (extraFields := fields)
                return ← report level (if level == .declarative then "valid" else "checked")
                  (some []) none false (some []) profile conditions
                  (extraFields := ("routineOutputColumns",toJson (cert.row.columns.map contractColumnJson)) :: fields)
        if empty && code == some "language_routine.catalog" then
          if let .routineDeclaration d := statement then
            if let some refusal := RoutineContract.SQLDeclarationExclusions.exclude? d then
              return ← report level (if level == .declarative then "invalid" else "rejected")
                none (some ⟨"postgresql." ++ refusal.rule.code,refusal.rule.message⟩)
                (profileName := some LanguageRoutineContract.profileName)
                (externalConditions := RoutineContract.SQLDeclarationExclusions.conditions)
                (extraFields := [("stage",toJson "sql-creation"),("declarationExclusion",refusal.report)])
            if let some c := LanguageRoutineContract.ExternalActions.check? schema d then
              let name := some LanguageRoutineContract.profileName
              let conditions := LanguageRoutineContract.ExternalActions.conditions ++
                (if d.languages == ["c"] then InitialCatalog.cCreationConditions else [])
              let fields := [("stage",toJson "language-creation"),("languageAction",c.json)]
              if let some issue := c.issue then
                return ← report level (if level == .declarative then "invalid" else "rejected")
                  none (some issue) (profileName := name) (externalConditions := conditions) (extraFields := fields)
              return ← report level (if level == .declarative then "valid" else "checked")
                (some []) none false (some []) name conditions (extraFields := fields)
        if empty && code == some "routine_utility_execution" then
          if let .routine r := statement then
            if let some cert := RoutineContract.SQLSessionProjection.check? r then
              let profile := some RoutineContract.profileName
              let conditions := RoutineContract.SQLSessionProjection.conditions
              let fields := cert.fields ++ match RoutineContract.SQLInstallation.request? source statement with
                | some req => [("sqlInstallation",req.report)]
                | none => []
              if let some issue := cert.issue then
                return ← report level (if level == .declarative then "invalid" else "rejected")
                  none (some issue) (profileName := profile) (externalConditions := conditions)
                  (extraFields := fields)
              return ← report level (if level == .declarative then "valid" else "checked")
                (some []) none false (some []) profile conditions (extraFields := fields)
        if empty && code.any (["routine_property","maintenance.catalog","routine_utility_execution",
            "language_routine.catalog"].contains ·) then
          if let some cert := RoutineContract.SQLInstallation.request? source statement then
            if code == some "maintenance.catalog" then
              if let some c := MaintenanceContract.Catalog.analyzeBody? schema cert then
                let fields := [("stage",toJson "sql-body"),("staticContract",cert.report),
                  ("catalogMaintenance",c.json)]
                return ← report level (if level == .declarative then "valid" else "checked")
                  (some []) none false (some []) (some RoutineContract.profileName)
                  MaintenanceContract.Catalog.bodyConditions (extraFields := fields)
            return {reply with result := reply.result.setObjVal! "staticContract" cert.report}
        if let .routine r := statement then
          let profile := some RoutineContract.profileName
          if code == some "routine_signature" then
            if let .quoted _ := r.body then
              if let some proof := RoutineContract.SQLSignature.Inventory.check? schema source r then
                return ← report level (if level == .declarative then "invalid" else "rejected")
                  none (some RoutineContract.SQLSignature.Inventory.diagnostic) (profileName := profile)
                  (externalConditions := RoutineContract.SQLSignature.Inventory.conditions)
                  (extraFields := [("stage",toJson "sql-creation"),("signatureRefusal",proof.report)])
            if let some names := DDLContract.SchemaCreate.namesOnly? schema then
              if let some request := RoutineContract.SQLSignature.certify? source r then
                if let some refusal := RoutineContract.SQLSignature.Namespace.decide? request names then
                  return ← report level (if level == .declarative then "invalid" else "rejected")
                    none (some refusal.diagnostic) (profileName := profile)
                    (externalConditions := RoutineContract.SQLSignature.Namespace.conditions)
                    (extraFields := [("stage",toJson "sql-creation"),("signatureRefusal",refusal.report)])
          if empty && code == some "window.declarations" then
            if let some _ := RoutineContract.SQLInstallation.window? r then
              return ← report level (if level == .declarative then "valid" else "checked")
                (some []) none false (some []) profile
                ["Stock integer generate_series and array_agg, no shadowing overloads. The signature and namespace must be available. Frame offset values and execution remain external."]
                (extraFields := [("stage",toJson "sql-body"),("windowProjection",toJson true)])
          if code.any (["function_signature","call_environment","routine.default_operand"].contains ·) then
            if let some req := RoutineContract.SQLInputs.request? r then
              if empty then
                if code == some "call_environment" then
                  if let some c := CallContract.Transitions.body? schema req then
                    let fields := [("stage",toJson "sql-body"),("staticContract",req.report),("procedureTransition",c.json)]
                    let conditions := CallContract.Transitions.bodyConditions
                    if let some state := c.issue then
                      return ← report level (if level == .declarative then "invalid" else "rejected")
                        none (some ⟨"postgresql." ++ state,"SQL routines cannot call a procedure with output parameters"⟩)
                        (profileName := profile) (externalConditions := conditions) (extraFields := fields)
                    return ← report level (if level == .declarative then "valid" else "checked")
                      (some []) none false (some []) profile conditions (extraFields := fields)
                return {reply with result := reply.result.setObjVal! "staticContract" req.report}
              if let some cert := RoutineContract.SQLInputs.check? req schema catalog then
                let conditions := RoutineContract.SQLInputs.conditions
                let fields := [("stage",toJson "sql-body"),("boundInput",req.plan.detail.2.1)] ++
                  cert.boundRelation.toList.map (fun ns => ("boundRelationSchema",toJson ns))
                if let some state := cert.issue then
                  let reason := if state == "42P01" then "The regclass literal names no visible relation"
                    else "The composite literal has the wrong number of fields"
                  return ← report level (if level == .declarative then "invalid" else "rejected")
                    none (some ⟨"postgresql." ++ state,reason⟩) (profileName := profile)
                    (externalConditions := conditions) (extraFields := fields)
                return ← report level (if level == .declarative then "valid" else "checked")
                  (some []) none false (some []) profile conditions (extraFields := fields)
    unless PLpgSQL.LocalValue.tablesOnly (schemaInput.getD "{\"tables\":[]}") do return reply
    let .ok reason := reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?
      | return reply
    let bad := if level == .declarative then "invalid" else "rejected"
    if let .routine r := statement then
      if let some schema := schemaInput then
        if let .ok catalog := Advanced.decodeCatalogJson schema then
          if reason == "routine_polymorphic_invocation" && catalog.isEmpty then
            if let some contract := RoutineContract.SQLSignature.polymorphic? source statement then
              let pending := reply.result.setObjVal! "staticContract" contract
              if PLpgSQL.LocalValue.tablesOnly schema then
                if let some cert := InitialCatalog.ArrayBody.body? source statement then
                  return ← report level (if level == .declarative then "valid" else "checked")
                    (some []) none false (some []) (some RoutineContract.profileName)
                    cert.conditions (extraFields := [("stage",toJson "sql-body"),cert.field,
                      ("invocationAssurance",pending)])
                if let some cert := RoutineContract.InitialFamily.body? source statement then
                  return ← report level (if level == .declarative then "valid" else "checked")
                    (some []) none false (some []) (some RoutineContract.profileName)
                    cert.conditions (extraFields := [("stage",toJson "sql-body"),cert.field,
                      ("invocationAssurance",pending)])
                if let some answer ← sqlEntry? level source statement pending none then
                  return answer
              return {reply with result := pending}
          if reason == "routine_signature" then
            if let some cert := RoutineContract.SQLFilteredRows.check? catalog r then
              let profile := some RoutineContract.profileName
              let conditions := RoutineContract.SQLFilteredRows.conditions
              if let some issue := cert.issue then
                return ← report level bad none (some issue) (profileName := profile)
                  (externalConditions := conditions) (extraFields := cert.fields)
              return ← report level (if level == .declarative then "valid" else "checked")
                (some []) none false (some []) profile conditions (extraFields := cert.fields)
            if catalog.isEmpty then
              if let some request := RoutineContract.SQLSignature.certify? source r then
                let contract := RoutineContract.SQLSignature.report request
                let pending := reply.result.setObjVal! "staticContract" contract
                if let some cert := RoutineContract.SQLSignature.Actions.check? request then
                  let conditions := RoutineContract.SQLSignature.Actions.conditions
                  let fields := [("stage",toJson "sql-body"),("sqlSignatureAction",cert.report),
                    ("signatureAssurance",pending)]
                  if cert.plan.missing.isSome then
                    return ← report level bad none (some cert.plan.diagnostic)
                      (profileName := some RoutineContract.profileName) (externalConditions := conditions)
                      (extraFields := fields)
                  return ← report level (if level == .declarative then "valid" else "checked")
                    (some []) none false (some []) (some RoutineContract.profileName)
                    conditions (extraFields := fields)
                return {reply with result := pending}
      if reason == "routine_return" then
        if schemaInput.isSome then
          if let some proof := RoutineContract.SQLParameterResult.refute? r then
            return ← report level bad none
              (some ⟨"postgresql.42P13","The scalar projection does not supply the declared SQL result"⟩)
              (profileName := some RoutineContract.profileName)
              (externalConditions := ["Stock SQL validator and assignment casts. The creation namespace, input types and overload identity must be available."])
              (extraFields := [("stage",toJson "sql-body"),("parameterResultFailure",toJson proof.issue.label),
                ("requiredColumns",toJson proof.targets.length),("projectedColumns",toJson (proof.last.map List.length))])
        if let some proof := RoutineContract.FinalProjection.refute? r then
          return ← report level bad none
            (some ⟨"postgresql.42P13","The last SQL statement cannot supply the declared result columns"⟩)
            (profileName := some RoutineContract.profileName)
            (externalConditions := ["SQL body typing with stock assignment casts and validators enabled. The signature and namespace are available for creation."])
            (extraFields := [("stage",toJson "sql-body"),("projectionFailure",toJson proof.issue.label),
              ("requiredColumns",toJson proof.targets.length),("projectedColumns",toJson (proof.last.map List.length))])
        if let some c := RoutineContract.LiteralResult.refute? r then
          return ← report level bad none
            (some ⟨"postgresql.42P13","The projected literal is incompatible with the SQL routine result"⟩)
            (profileName := some RoutineContract.profileName)
            (externalConditions := ["Stock PostgreSQL 16.15 SQL result coercion, validators enabled. The routine signature and namespace must be available for creation."])
            (extraFields := [("stage",toJson "sql-body"),("assignmentTarget",toJson c.target.kind),
              ("projectedType",toJson (contractSqlTypeName c.projected)),
              ("destinationType",toJson (contractSqlTypeName c.target.base))])
    if let .doBlock p := statement then
      if let some witness := PLpgSQL.LocalValue.check? p then
        let outcome := witness.val
        if reason == outcome.reason then
          let conditions := ["Closed PL/pgSQL block with stock integer and Boolean I/O, default assignment casts and no custom hooks. The first-use judgment is separate from inline compilation."]
          let fields := [("stage",toJson "plpgsql-body"),("localValueRule",toJson outcome.rule)]
          let answer ← match outcome.diagnostic with
            | some d =>
              report level bad none (some d) (profileName := some PLpgSQL.profileName)
                (externalConditions := conditions) (extraFields := fields)
            | none =>
              report level (if level == .declarative then "valid" else "checked")
                (some []) none true (some []) (some PLpgSQL.profileName) conditions (extraFields := fields)
          return {answer with initialInline := reply.initialInline}
  let .query q := statement | return reply
  unless level != .syntax && schemaInput.isNone && options.schemaFile.isNone &&
      options.parameterTypes.isNone && options.transactionState.isNone && options.maxDepth.isNone &&
      options.sequenceState.isNone && options.tablespaceState.isNone && options.commentState.isNone &&
      options.gucState.isNone && options.preparedState.isNone do return reply
  if reduction.isNone then
    if let some resolved := InitialCatalog.QueryLookup.databaseRange? q then
      let assumptions := ["The current database is postgres, with stock PostgreSQL 16.15 catalogs and no additional relations or session objects."]
      match resolved.val with
      | .error issue =>
        return ← report level (if level == .declarative then "invalid" else "rejected") none
          (some ⟨"postgresql." ++ issue.code,issue.detail⟩)
          (profileName := some InitialCatalog.profileName) (externalConditions := assumptions)
      | .ok localQuery =>
        let bound ← initialStatementReport options level source (.query localQuery) schemaInput reduction
        return withAssumptions bound assumptions
  let expanded := level == .executable &&
    (reply.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption == some "sqlean-expanded-v0"
  if reduction.isNone && (expanded || reply.exitCode == 3) then
    if let some proof := InitialCatalog.QueryObligations.check? q then
      let prior ← if expanded then
          initialStatementReport options .declarative source statement schemaInput reduction
        else pure reply
      let code := (prior.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
      if prior.exitCode == 3 && code == some proof.reason then
        let profile := some InitialCatalog.QueryObligations.profileName
        let conditions := InitialCatalog.QueryObligations.conditions
        let fields := [("queryRule",toJson proof.rule)]
        match proof.result with
        | .error (state,detail) =>
          return ← report level (if level == .declarative then "invalid" else "rejected") none
            (some ⟨"postgresql." ++ state,detail⟩) (profileName := profile)
            (externalConditions := conditions) (extraFields := fields)
        | .ok output =>
          let calls := match proof with
            | .tableCall w => [("procedureOid",toJson w.proc.oid),("returnsSet",toJson w.proc.returnsSet),
                ("argumentProcedureOid",toJson w.producer.result.oid)]
            | _ => []
          return ← report level (if level == .declarative then "valid" else "checked")
            (some (output.map contractColumnJson)) none calls.isEmpty
            (some (output.map (fun c => c.collation.map CollationId.label)))
            profile conditions (extraFields := fields ++ calls)
  unless expanded || queryScopeGap q reply do return reply
  let some cert := InitialCatalog.QueryScopes.check? q | return reply
  if expanded then
    let prior ← initialStatementReport options .declarative source statement schemaInput reduction
    unless queryScopeGap q prior do return reply
  let profile := some InitialCatalog.QueryScopes.profileName
  let conditions := freshDatabaseConditions ++ InitialCatalog.QueryScopes.conditions
  match cert.val with
  | .error code =>
    return ← report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql." ++ code,InitialCatalog.QueryScopes.failureDetail code⟩)
      (profileName := profile) (externalConditions := conditions)
      (extraFields := [("refutation",toJson "initial-query-scope")])
  | .ok output =>
    return ← report level (if level == .declarative then "valid" else "checked")
      (some (output.map contractColumnJson)) none true
      (some (output.map (fun c => c.collation.map CollationId.label))) profile conditions

/-- Specialize an unresolved body in its own displayed environment. Never
use the ordinary-role registration result as a first-call witness. Preserve
it verbatim, including when the separately assumed installation differs. -/
private def standalonePLBody (script : Bool) (level : Assurance.Level) (source : String)
    (r : Advanced.Routine) (reply : AssuranceReply) : IO AssuranceReply := do
  let .ok body := if script then reply.result.getObjVal? "bodyAssurance" else .ok reply.result | return reply
  unless (body.getObjValAs? String "status").toOption == some "unsupported" do return reply
  let .ok plan := body.getObjVal? "staticContract" | return reply
  let .ok kind := plan.getObjValAs? String "kind" | return reply
  let .ok prior := body.getObjVal? "diagnostic" | return reply
  let .ok reason := prior.getObjValAs? String "code" | return reply
  let .ok creation := if script then .ok reply.result else reply.result.getObjVal? "creationAssurance" | return reply
  let finish := fun (site : String) (facts : Lean.Json) (answer : AssuranceReply) => Id.run do
    let info := Lean.Json.mkObj [("kind",toJson kind),("site",toJson site),("facts",facts),
      ("priorDiagnostic",prior),("independentOfCreation",toJson true)]
    let result := ((answer.result.setObjVal! "stage" "plpgsql-body").setObjVal! "staticContract" plan).setObjVal! "bodyContext" info
    if script then return {reply with result := creation.setObjVal! "bodyAssurance" result}
    return {answer with result := result.setObjVal! "creationAssurance" creation}
  let decide := fun (site : String) (facts : Lean.Json) (conditions : List String)
      (issue : Option String) (message : String) => do
    let profile := some RoutineContract.profileName
    let answer ← match issue with
      | some code =>
        report level (if level == .declarative then "invalid" else "rejected")
          none (some ⟨"postgresql." ++ code,message⟩)
          (profileName := profile) (externalConditions := conditions)
      | none =>
        report level (if level == .declarative then "valid" else "checked")
          (some []) none false (some []) profile conditions
    return finish site facts answer
  if let some ⟨parsed,installation⟩ := PLpgSQL.StandaloneInvocation.install? source then
    if parsed == r then
      -- Reuse the same typed first-use rules as the stock catalog.
      -- Supply the nested body in direct form so both CLI entry points share
      -- exactly the same derivation and body exit code.
      let direct := if script then {reply with result := body.setObjVal! "creationAssurance" creation, exitCode := 3} else reply
      let answer ← initialPLBody false level source (.routine r) direct
      if answer.exitCode == 0 || answer.exitCode == 1 then
        let .ok fields := answer.result.getObj? | return reply
        return finish installation.site installation.report
          {answer with result := Lean.Json.obj (fields.erase "creationAssurance")}
  if kind == "row-result" then
    if let some c := PLpgSQL.RowInvocation.check? r plan then
      return ← decide "row" c.report c.conditions c.issue
        "The named composite call fails under the displayed result descriptor and relation inventory."
  if ["domain-input","scalar-input","composite-input"].contains kind then
    if let some c := PLpgSQL.ArgumentInvocation.check? r plan then
      return ← decide "argument" c.report c.conditions c.issue
        "The function body fails for the stated argument and type conditions."
  if kind == "trigger-fields" then
    if let some c := PLpgSQL.DescriptorInvocation.check? r plan then
      return ← decide "descriptor" c.report c.conditions none ""
  if kind == "extension-entry" then
    if let some c := PLpgSQL.StandaloneInvocation.duplicate? r reason plan then
      return ← decide "extension" c.report c.conditions c.execution.result.state
        "The first CREATE EXTENSION finds the named extension already installed."
  if kind == "compile-binding" then
    if let some c := PLpgSQL.StandaloneInvocation.composite? r plan then
      return ← decide "composite-target" c.report PLpgSQL.StandaloneInvocation.compositeConditions
        (some c.defect.witness.issue.state) "GET DIAGNOSTICS requires a scalar target"
  if let some ⟨parsed,c⟩ := PLpgSQL.DelayedCompilation.check? source then
    if parsed == r then
      let answer ← report level (if level == .declarative then "invalid" else "rejected")
        none (some c.late.issue) (profileName := some RoutineContract.profileName)
        (externalConditions := PLpgSQL.DelayedCompilation.conditions)
      return finish "compilation" c.report answer
  return reply

private def stockStatement : Advanced.Statement → Bool
  | .textSearch _ | .catalogObject _ | .searchDefinition _ | .routineDeclaration _
  | .objectPrivileges _ | .extendedPrivileges _ | .rule _ | .writtenDomain _
  | .routineProperties _ | .opFamily _ | .writtenOpFamily _ | .operatorObject _
  | .handlerDDL (.language ..) | .conversionDDL (.createCast ..) | .objectOwner _
  | .dropRoutine _ | .foreignDDL (.wrapper true ..)
  | .typeDefinition _ | .view (.create ..) | .routine _ => true
  | _ => false

/-- One command against the initialized database. Keep any symbolic
obligation for a different installation alongside the stock decision. -/
private def stockCatalogReport? (level : Assurance.Level) (stmt : Advanced.Statement)
    (prior : Lean.Json) : IO (Option AssuranceReply) := do
  let .ok diagnostic := prior.getObjVal? "diagnostic" | return none
  let .ok reason := diagnostic.getObjValAs? String "code" | return none
  let profile := (prior.getObjValAs? String "profile").toOption
  let pending := (prior.getObjVal? "staticContract").toOption.toList.map (fun p => ("staticContract",p))
  let finish := fun (field : String) (facts : Lean.Json) (conditions : List String) (unchanged : Bool)
      (issue : Option String) (more : List (String × Lean.Json)) => do
    let fields := (field,facts.setObjVal! "priorDiagnostic" diagnostic) :: more ++ pending
    if let some code := issue then
      let message := match code with
        | "23505" => "A requested parser token already has a dictionary mapping."
        | "22023" => if stmt matches .routineProperties _ then
            "A type modifier in the routine identity is invalid."
          else "The parser token or dictionary option is invalid."
        | "F0000" => "The requested stop list is absent."
        | _ => match stmt with
          | .objectPrivileges _ | .extendedPrivileges _ => "Privilege command failed in the initial catalog."
          | .routineProperties _ => "Routine identity or input type does not resolve in the initial catalog."
          | .routineDeclaration _ => "Function registration failed in the initial catalog."
          | .opFamily _ | .writtenOpFamily _ => "Operator class or family lookup failed in the initial catalog."
          | .operatorObject _ => "Operator lookup failed in the initial catalog."
          | .handlerDDL _ => "Language declaration failed in the initial catalog."
          | .rule _ => "Rule definition failed in the initial catalog."
          | .view _ => "View definition failed in the initial catalog."
          | .routine _ => "SQL body failed in the initial catalog."
          | _ => "The text search operation fails in the stock catalog."
      some <$> report level (if level == .declarative then "invalid" else "rejected")
        none (some ⟨"postgresql." ++ code,message⟩) (profileName := profile)
        (externalConditions := conditions) (extraFields := fields)
    else
      let fields := ("catalogUnchanged",toJson unchanged) :: fields
      some <$> report level (if level == .declarative then "valid" else "checked")
        (some []) none false (some []) profile conditions (extraFields := fields)
  match stmt,reason with
  | .textSearch cmd, "textsearch.catalog" =>
    let some c := InitialCatalog.SearchStock.mapping? cmd | return none
    finish "initialTextSearch" c.json InitialCatalog.SearchStock.conditions (c.before == c.after) c.issue []
  | .catalogObject cmd, "object_address.catalog" =>
    if let some c := InitialCatalog.InstalledLanguage.comment? cmd then
      return ← finish "initialLanguage" c.json InitialCatalog.InstalledLanguage.conditions c.unchanged none []
    let some c := InitialCatalog.SearchStock.comment? cmd | return none
    finish "initialTextSearch" c.json InitialCatalog.SearchStock.conditions (c.after == some c.prior) none []
  | .searchDefinition cmd, "create_text_search.catalog" =>
    let some c := InitialCatalog.SnowballCreate.check? cmd | return none
    finish "initialTextSearch" (c.json.setObjVal! "kind" "definition") c.conditions false c.issue []
  | .routineDeclaration d, "language_routine.catalog" =>
    if let some c := InitialCatalog.InternalCreation.check? d then
      let facts := Lean.Json.mkObj [("defaults",c.defaults)]
      return ← finish "initialInternal" facts c.conditions false none
        [("stage","language-creation"),("outputRoutine",c.json)]
    if let some c := InitialCatalog.ExtensionRoutine.check? d then
      return ← finish "initialExtensionRoutine" c.json InitialCatalog.ExtensionRoutine.conditions false c.issue c.fields
    let some c := InitialCatalog.SnowballHandler.check? d | return none
    let facts := Lean.Json.mkObj [("kind","handler"),("schema","public"),("name",toJson d.name)]
    finish "initialTextSearch" facts c.conditions false c.issue [("stage","language-creation"),("outputRoutine",c.json)]
  | .objectPrivileges _, "acl.state" | .extendedPrivileges _, "extended_privilege.catalog" =>
    let some cert := InitialCatalog.StockPrivileges.decide? stmt | return none
    let fields := fun (before : InitialCatalog.StockPrivileges.Rows) =>
      Lean.Json.mkObj [("before",toJson before)]
    let conditions := InitialCatalog.StockPrivileges.conditions
    match cert with
    | .accept before after _ =>
      let output : InitialCatalog.Access.Output := {rows := after}
      finish "initialPrivileges" (fields before) conditions (before == after) none
        [("outputInitialPrivileges",toJson output)]
    | .reject code _ _ =>
      finish "initialPrivileges" (fields []) conditions false (some code) []
  | .typeDefinition _, "type_definition.catalog" | .writtenDomain _, "domain.catalog" =>
    let some c := InitialCatalog.InstalledDomain.check? stmt | return none
    finish "initialDomain" c.json c.conditions false none []
  | .routine r, "routine_signature" | .routine r, "operator_signature" =>
    let some c := InitialCatalog.InstalledSql.check? r | return none
    finish "initialSql" c.json c.conditions false c.issue c.fields
  | .view cmd@(.create ns name _ q), reason =>
    unless ["table_function_descriptor","system_catalog_snapshot","relation_binding"].contains reason do
      return none
    let some c := InitialCatalog.SystemView.decide? cmd | return none
    let facts := InitialCatalog.SystemView.facts name q
    let conditions := InitialCatalog.SystemView.conditions
    match c with
    | .accept r _ =>
      if reason == "relation_binding" && !r.projection.aggregate then return none
      let views := ViewContract.catalogJson [ViewContract.target ns name]
      finish "initialSystemView" (facts (some r)) conditions false none [("outputViews",views)]
    | .reject code _ _ =>
      if reason == "relation_binding" && code != "42803" then return none
      finish "initialSystemView" (facts none) conditions false (some code) []
  | .routineProperties cmd, "routine_property.state" =>
    let some c := InitialCatalog.ExtensionProperty.check? cmd | return none
    finish "initialParallel" c.json c.conditions c.unchanged c.issue []
  | .opFamily _, "opfamily.catalog" | .writtenOpFamily _, "opfamily.catalog" =>
    let some c := InitialCatalog.ExtensionOpClass.check? stmt | return none
    finish "initialOpClass" c.json c.conditions false (some c.code) []
  | .operatorObject cmd, "operator_object.catalog" =>
    let some c := InitialCatalog.ExtensionOperator.check? cmd | return none
    finish "initialOperator" c.json c.conditions false (some c.code) []
  | .handlerDDL cmd, "handler.catalog" =>
    let some c := InitialCatalog.InstalledLanguage.handler? cmd | return none
    finish "initialLanguage" c.json InitialCatalog.InstalledLanguage.conditions c.unchanged c.issue c.fields
  | .rule cmd, "rule.catalog" =>
    let some c := InitialCatalog.SettingsRule.check? cmd | return none
    finish "initialSettingsRule" c.json c.conditions false c.issue []
  | _,_ => return none

/-- Only a blank table list may be specialized this way. A concrete
registry, binding, or session precludes this stock-catalog fallback.
The first lookup failure is decisive even when later actions are open. -/
private def standaloneLookup (stmt : Advanced.Statement) (reason : String) : Bool :=
  match stmt,reason with
  | .routine r, "function_signature" | .routine r, "routine_signature" | .routine r, "cast_type" =>
    (r.body matches .quoted _ | .directReturn _) && ((InitialCatalog.ExtensionSQL.check? r).isSome ||
      (RoutineContract.InitialCatalog.refute? r reason).isSome)
  | .doBlock b, "plpgsql_local_type" => (InitialCatalog.ExtensionEntry.check? b).isSome
  | .dropRoutine d, "call_environment" => d.kind == .function && !d.ifExists && !d.cascade
  | .conversionDDL (.createCast ..), "conversion.catalog"
  | .searchDefinition _, "create_text_search.catalog"
  | .foreignDDL (.wrapper true ..), "foreign.catalog" => true
  | .extendedPrivileges cmd, "extended_privilege.catalog" => (cmd.targets matches .routines .function _)
  | .objectOwner cmd, "object_owner.catalog" => (cmd.target matches .named .language _)
  | _,_ => false

private def standaloneLookupReport? (options : Options) (level : Assurance.Level) (source : String)
    (stmt : Advanced.Statement) (prior : Lean.Json) : IO (Option AssuranceReply) := do
  let .ok diagnostic := prior.getObjVal? "diagnostic" | return none
  let .ok reason := diagnostic.getObjValAs? String "code" | return none
  unless standaloneLookup stmt reason do return none
  let result ← initialStatementReport {options with schemaFile := none} level source stmt none none
  let .ok conditions := result.result.getObjVal? "externalConditions" >>= Lean.Json.getArr? | return none
  if conditions.isEmpty then return none
  -- Only reuse a complete stock outcome. A body needs its entry proof,
  -- a change of owner must be a no-op, and lookups must actually fail.
  match stmt with
  | .doBlock _ => unless (result.result.getObjVal? "extensionEntry").isOk do return none
  | .objectOwner _ => unless (result.result.getObjValAs? Bool "catalogUnchanged").toOption == some true do return none
  | _ =>
    let .ok code := result.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code") | return none
    unless ["postgresql.42704","postgresql.42883"].contains code do return none
  let doc := result.result.setObjVal! "priorDiagnostic" diagnostic
  let doc := match prior.getObjVal? "staticContract" with
    | .ok obligations => doc.setObjVal! "staticContract" obligations
    | _ => doc
  return some {result with result := doc}

/-- A function's creation and a later invocation carry separate judgments.
In particular, first use may fail even after successful registration. -/
private def isolationBody? (script : Bool) (level : Assurance.Level) (source : String)
    (r : Advanced.Routine) (reply : AssuranceReply) : IO (Option AssuranceReply) := do
  let .ok body := if script then reply.result.getObjVal? "bodyAssurance" else .ok reply.result | return none
  unless (body.getObjValAs? String "status").toOption == some "unsupported" do return none
  let .ok prior := body.getObjVal? "diagnostic" | return none
  let .ok code := prior.getObjValAs? String "code" | return none
  let .ok creation := if script then .ok reply.result else reply.result.getObjVal? "creationAssurance" | return none
  let installed := ["valid","checked"].contains ((creation.getObjValAs? String "status").toOption.getD "")
  let decide := fun (name : String) (facts : Lean.Json) (conditions : List String)
      (issue : Option SelectContract.Diagnostic) => do
    let pending := (body.getObjVal? "staticContract").toOption.toList.map (fun x => ("staticContract",x))
    let fields := [(name,facts),("priorDiagnostic",prior),("stage",toJson "plpgsql-body")] ++ pending
    let profile := some RoutineContract.profileName
    let answer ← match issue with
      | none =>
        report level (if level == .declarative then "valid" else "checked")
          (some []) none false (some []) profile conditions (extraFields := fields)
      | some d =>
        report level (if level == .declarative then "invalid" else "rejected")
          none (some d) (profileName := profile) (externalConditions := conditions) (extraFields := fields)
    if script then return some {reply with result := creation.setObjVal! "bodyAssurance" answer.result}
    return some {answer with result := answer.result.setObjVal! "creationAssurance" creation}
  let creationError := (creation.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption
  let blocked := (code == "routine_plpgsql_arguments" && creationError == some "postgresql.42P13") ||
    (code == "routine_signature" && creationError == some "postgresql.42704")
  if installed || blocked then
    if let some c := PLpgSQL.StandaloneEntry.check? source r code then
      return ← decide "standaloneEntry" c.report c.conditions c.issue
  unless installed do return none
  if let some c := PLpgSQL.ZeroReturn.check? source r code then
    return ← decide "zeroReturn" c.report c.conditions c.issue
  match code with
  | "plpgsql_dynamic_sql" | "routine_polymorphic_invocation" =>
    if let some ⟨parsed,c⟩ := PLpgSQL.IsolationDynamic.check? source then
      if parsed == r then return ← decide "isolationDynamic" c.report c.conditions none
    -- The default command environments prove conditional first use.
    -- Keep the actual caller under invocationAssurance until bound.
    dynamicEntry? script level source (.routine r) body {reply with result := creation} none
  | "function_signature" =>
    let some c := PLpgSQL.IsolationSession.check? source r | return none
    decide "isolationSession" c.report c.conditions c.issue
  | "plpgsql_expression" | "plpgsql_field_assignment" =>
    let some c := PLpgSQL.IsolationTrigger.check? source r | return none
    decide "isolationTrigger" c.report c.conditions c.issue
  | _ => return none

/-- Keep the compilation error for a missing first local type. Only the
separately installed body can use the supplied composite row descriptor. -/
private def isolationInline? (level : Assurance.Level) (source : String) (b : Advanced.PLProgram)
    (reply : AssuranceReply) : IO (Option AssuranceReply) := do
  let .ok d := reply.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code") | return none
  unless d == "plpgsql_local_type" || d == "postgresql.42704" do return none
  let some c := PLpgSQL.IsolationToast.check? source b | return none
  let some refusal := PLpgSQL.InitialInlineType.certify? source b | return none
  let body := (reply.result.getObjVal? "bodyAssurance").toOption.getD reply.result
  let .ok prior := body.getObjVal? "diagnostic" | return none
  unless (prior.getObjValAs? String "code").toOption == some "plpgsql_local_type" do return none
  let facts := [("isolationToast",c.report),("priorDiagnostic",prior),("stage",toJson "plpgsql-body")]
  let profile := some PLpgSQL.profileName
  let outcome ← match c.issue with
    | some e =>
      report level (if level == .declarative then "invalid" else "rejected")
        none (some e) (profileName := profile) (externalConditions := c.conditions) (extraFields := facts)
    | none =>
      report level (if level == .declarative then "valid" else "checked")
        (some []) none false (some []) profile c.conditions (extraFields := facts)
  let fields := [("stage",toJson "plpgsql-inline-compilation"),("initialInlineType",refusal.report),
    ("bodyAssurance",outcome.result)]
  let result ← report level (if level == .declarative then "invalid" else "rejected")
    none (some ⟨"postgresql.42704","The first local type is absent in the initial catalog."⟩)
    (profileName := profile) (externalConditions := InitialCatalog.IsolationCatalog.conditions) (extraFields := fields)
  return some {result with initialInline := true}

/-- A stock derivation can refine a pending command. Restrict these checks
to default and compact inputs, retaining the preceding obligation. -/
private def isolationReport? (level : Assurance.Level) (source : String)
    (stmt : Advanced.Statement) (input : Option String) (reply : AssuranceReply) :
    IO (Option AssuranceReply) := do
  let .ok prior := reply.result.getObjVal? "diagnostic" | return none
  let .ok code := prior.getObjValAs? String "code" | return none
  let pending := (reply.result.getObjVal? "staticContract").toOption.toList.map (fun p => ("staticContract",p))
  let finish := fun (profile : String) (conditions : List String) (fields : List (String × Lean.Json))
      (issue : Option SelectContract.Diagnostic) (unchanged : Bool) (columns : List Lean.Json)
      (collations : List (Option String)) => do
    let extra := fields ++ pending
    if let some d := issue then
      some <$> report level (if level == .declarative then "invalid" else "rejected")
        none (some d) (profileName := some profile) (externalConditions := conditions) (extraFields := extra)
    else
      some <$> report level (if level == .declarative then "valid" else "checked")
        (some columns) none unchanged (some collations) (some profile) conditions (extraFields := extra)
  let facts := [("priorDiagnostic",prior)]
  if ["maintenance.catalog","index_maintenance.state","call_environment"].contains code then
    if let some c := InitialCatalog.IsolationUtility.check? input stmt then
      return ← finish InitialCatalog.profileName InitialCatalog.IsolationUtility.conditions
        (c.fields ++ facts) c.issue c.unchanged [] []
  if stmt matches .query _ | .routine _ then
    if let some c := InitialCatalog.IsolationCalls.check? source stmt then
      let fields := [("isolationCalls",c.json.setObjVal! "priorDiagnostic" prior)]
      return ← finish InitialCatalog.IsolationCalls.profileName c.conditions fields c.issue c.unchanged c.columns c.collations
  match stmt with
  | .query q =>
    let some m := InitialCatalog.IsolationCatalog.missing? q | return none
    let issue := ⟨"postgresql.42P01",s!"Relation '{m.name}' does not exist"⟩
    finish InitialCatalog.profileName InitialCatalog.IsolationCatalog.conditions
      (("catalogLookup",m.json) :: facts) (some issue) false [] []
  | .createTable table =>
    let some g := InitialCatalog.IsolationCatalog.generated? table | return none
    let fields := [("generatedTable",g.json),("catalogUnchanged",toJson false)]
    finish InitialCatalog.profileName InitialCatalog.IsolationCatalog.conditions (fields ++ facts) none false [] []
  | .materialization (.create false _ _ _ _ _ _) =>
    unless code == "materialization.catalog" do return none
    let some c := InitialCatalog.MaterializationRegistration.check stmt | return none
    finish InitialCatalog.MaterializationRegistration.profileName InitialCatalog.MaterializationRegistration.conditions
      (("materializationRegistration",toJson c.registration) :: facts) none false [] []
  | .doBlock b =>
    let some ⟨parsed,c⟩ := PLpgSQL.IsolationBlock.check? source | return none
    unless parsed == b do return none
    let fields := [("isolationBlock",c.path.json),("stage",toJson "plpgsql-body")]
    let some answer ← finish PLpgSQL.profileName PLpgSQL.IsolationBlock.conditions
      (fields ++ facts) none true [] [] | return none
    return some {answer with initialInline := input.isNone}
  | _ => return none

/-- Preserve the prior statement obligation even for a conditional
success. Direct routine assurance puts the creation judgment inside
the body report. Typed scripts put the body inside the creation report. -/
private def standaloneRegistration? (script : Bool) (level : Assurance.Level)
    (input : Option String) (source : String) (stmt : Advanced.Statement) (reply : AssuranceReply) :
    IO (Option AssuranceReply) := do
  unless input.all InitialCatalog.StandaloneUtility.accepts do return none
  let nested := !script && (stmt matches .routine _) && (reply.result.getObjVal? "creationAssurance").isOk
  let .ok prior := if nested then reply.result.getObjVal? "creationAssurance" else .ok reply.result | return none
  unless (prior.getObjValAs? String "status").toOption == some "unsupported" do return none
  let .ok diagnostic := prior.getObjVal? "diagnostic" | return none
  let .ok reason := diagnostic.getObjValAs? String "code" | return none
  let pending := ["staticContract","bodyAssurance","inlineCompilation"].filterMap fun key =>
    (prior.getObjVal? key).toOption.map (key,·)
  let decide := fun (profile : String) (conditions : List String) (issue : Option SelectContract.Diagnostic)
      (unchanged : Bool) (facts : List (String × Lean.Json)) => do
    let fields := ("priorDiagnostic",diagnostic) :: facts ++ pending
    let answer ← match issue with
      | some d =>
        report level (if level == .declarative then "invalid" else "rejected") none (some d)
          (profileName := some profile) (externalConditions := conditions) (extraFields := fields)
      | none =>
        report level (if level == .declarative then "valid" else "checked") (some []) none unchanged
          (some []) (some profile) conditions (extraFields := fields)
    if nested then return some {reply with result := reply.result.setObjVal! "creationAssurance" answer.result}
    return some {answer with initialInline := reply.initialInline}
  if let some c := InitialCatalog.StandaloneRoutines.check? source reason stmt then
    return ← decide c.profile c.conditions c.issue c.unchanged (("standaloneRoutine",c.report) :: c.fields)
  if let some c := InitialCatalog.StandaloneOperators.check? (input.getD "{\"tables\":[]}") reason stmt then
    return ← decide c.profile c.conditions c.issue c.unchanged c.fields
  if let .sequenceDDL cmd := stmt then
    if let some c := InitialCatalog.ControlSequences.check? reason cmd then
      return ← decide SequenceContract.profileName InitialCatalog.ControlSequences.conditions c.issue c.unchanged c.fields
  if let some c := InitialCatalog.ControlConversions.check? (input.getD "{\"tables\":[]}") reason stmt then
    return ← decide ConversionContract.profileName c.conditions c.issue c.unchanged [("controlConversion",c.json)]
  if let .guc cmd := stmt then
    if reason == "guc_catalog" then
      if let some c := InitialCatalog.ControlSettings.check? cmd then
        return ← decide GucContract.profileName c.conditions c.issue false (("controlSetting",c.report) :: c.fields)
  if let .callableDefinition cmd := stmt then
    if let some c := InitialCatalog.StandaloneCallable.check? reason cmd then
      return ← decide CallableDefinitionContract.profileName InitialCatalog.StandaloneCallable.conditions
        none false [("standaloneCallable",c.report)]
  return none

/-- Registration checks the stored definition. An explicitly supplied
invocation or environment takes precedence over these stock witnesses. -/
private def controlBody? (script : Bool) (level : Assurance.Level) (source : String)
    (r : Advanced.Routine) (reply : AssuranceReply) : IO (Option AssuranceReply) := do
  let installed := if script then
      if (reply.result.getObjVal? "bodyAssurance").isOk then some reply.result else none
    else (reply.result.getObjVal? "creationAssurance").toOption
  let prior := if script then (reply.result.getObjVal? "bodyAssurance").toOption.getD reply.result
    else reply.result
  unless (prior.getObjValAs? String "status").toOption == some "unsupported" do return none
  let .ok diagnostic := prior.getObjVal? "diagnostic" | return none
  let .ok code := diagnostic.getObjValAs? String "code" | return none
  unless ["routine_polymorphic_invocation","routine_utility_execution","routine_plpgsql_fallthrough"].contains code do
    return none
  let some cert := InitialCatalog.ControlBodies.check? source r code | return none
  let c := cert.answer
  let good := if level == .declarative then "valid" else "checked"
  let bad := if level == .declarative then "invalid" else "rejected"
  let row := c.row.reportJson
  let registration ← match installed with
    | some prior =>
      unless (prior.getObjValAs? String "status").toOption == some good &&
          (prior.getObjVal? "outputRoutine").toOption == some row do return none
      pure prior
    | none =>
      let creation ← report level good (some []) none false (some [])
        (some LanguageRoutineContract.profileName) InitialCatalog.creationConditions
        (extraFields := [("stage",toJson "sql-creation"),("outputRoutine",row),("priorDiagnostic",diagnostic)])
      pure creation.result
  let phase := if r.body matches .plpgsql _ then "plpgsql-body" else "sql-body"
  let facts := Lean.Json.mkObj [("rule",toJson c.entry.rule),("analysis",c.entry.facts)]
  let fields := [("controlBody",facts),("stage",toJson phase),("priorDiagnostic",diagnostic)] ++
    ["staticContract","polymorphicFamily"].filterMap fun key => (prior.getObjVal? key).toOption.map (key,·)
  let assumptions := InitialCatalog.creationConditions ++ c.entry.assumptions
  let result ← match c.entry.error with
    | none =>
      report level good (some []) none false (some []) (some RoutineContract.profileName)
        assumptions (extraFields := fields)
    | some state =>
      report level bad none
        (some ⟨"postgresql." ++ state,if state == "2F005" then "The demonstrated invocation ends without RETURN"
          else "The specialized SQL body fails at first use"⟩)
        (profileName := some RoutineContract.profileName) (externalConditions := assumptions) (extraFields := fields)
  if script then
    return some {reply with result := registration.setObjVal! "bodyAssurance" result.result, exitCode := 0}
  return some {result with result := result.result.setObjVal! "creationAssurance" registration}

/-- Preserve the symbolic contract and apply only the facts stated in the
standalone profile. A supplied registry or session always takes precedence. -/
private def ordinaryOptions (options : Options) (level : Assurance.Level)
    (reduction : Option PostgresGrammar.ReductionErrors.Failure) : Bool :=
  level != .syntax && reduction.isNone && options.parameterTypes.isNone &&
      options.transactionState.isNone && options.maxDepth.isNone && options.sequenceState.isNone &&
      options.tablespaceState.isNone && options.commentState.isNone && options.gucState.isNone &&
      options.preparedState.isNone

private def priorStatementReport (options : Options) (level : Assurance.Level) (source : String)
    (statement : Advanced.Statement) (schemaInput : Option String := none)
    (reduction : Option PostgresGrammar.ReductionErrors.Failure := PostgresScript.reductionError? source) : IO AssuranceReply := do
  unless ordinaryOptions options level reduction &&
      (stockStatement statement || InitialCatalog.IsolationUtility.relevant statement ||
        (statement matches .query _ | .createTable _ | .materialization _) ||
        (statement matches .doBlock _ | .doOptions _ |
          .cursor (.declare _) | .commentOn _ | .objectRemoval _) ||
        InitialCatalog.SystemProtection.relevant statement ||
        InitialCatalog.AddressLookup.relevant statement ||
        InitialCatalog.DefinitionLookup.relevant statement ||
        InitialCatalog.RoleRoutineLookup.relevant statement ||
        InitialCatalog.CastLookup.relevant statement ||
        InitialCatalog.RoleEditLookup.relevant statement ||
        InitialCatalog.SourceLookup.relevant statement ||
        InitialCatalog.DescribeLookup.relevant statement ||
        InitialCatalog.MaintenanceLookup.relevant statement ||
        InitialCatalog.UtilityDestinations.relevant statement ||
        InitialCatalog.StandaloneDestinations.relevant statement ||
        InitialCatalog.StandaloneObjects.relevant statement ||
        InitialCatalog.StandaloneOperators.relevant statement ||
        InitialCatalog.StandaloneRoutines.relevant statement ||
        InitialCatalog.StandaloneDDL.relevant statement ||
        (statement matches .replicationDDL _ | .callableDefinition _ | .conversionDDL _)) do
    return ← baseStatementReport options level source statement schemaInput reduction
  let input ← if schemaInput.isNone then options.schemaFile.mapM IO.FS.readFile else pure schemaInput
  let reply ← baseStatementReport options level source statement input reduction
  if input.isNone && level == .executable && (statement matches .guc _) &&
      (reply.result.getObjValAs? String "profile").toOption == some "sqlean-expanded-v0" then
    let prior ← baseStatementReport options .declarative source statement input reduction
    if let some result ← standaloneRegistration? options.postgresTyped level input source statement prior then
      return result
  if input.all InitialCatalog.StandaloneUtility.accepts then
    if let .routine r := statement then
      if let some answer ← controlBody? options.postgresTyped level source r reply then return answer
      if r.body matches .plpgsql _ then
        if let some answer ← isolationBody? options.postgresTyped level source r reply then return answer
    if let .doBlock b := statement then
      if let some answer ← isolationInline? level source b reply then return answer
  if reply.exitCode != 0 && input.all InitialCatalog.StandaloneUtility.accepts &&
      (reply.exitCode == 3 || (level == .executable && (statement matches .query _ | .createTable _) &&
        (reply.result.getObjValAs? String "profile").toOption == some "sqlean-expanded-v0")) then
    if let some answer ← isolationReport? level source statement input reply then return answer
  -- Aggregation over a stock relation can hit the ordinary table-only
  -- binding error before the view checker requests a system snapshot.
  let stockAggregate := (statement matches .view (.create ..)) &&
    (reply.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption == some "relation_binding"
  if (reply.exitCode == 3 || stockAggregate) && stockStatement statement &&
      input.all InitialCatalog.StandaloneUtility.accepts then
    if let some answer ← stockCatalogReport? level statement reply.result then return answer
  -- Polling may begin with cached statistics after a reconnect. The
  -- declared counter, increment and refresh all come from the same block.
  if let .doBlock b := statement then
    if reply.exitCode == 3 &&
        (reply.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption == some "plpgsql_expression" then
      let .ok doc := Lean.Json.parse (input.getD "{\"tables\":[]}") | return reply
      if let some ⟨parsed,c⟩ := PLpgSQL.InlinePolling.check? source doc then
        unless parsed == b do return reply
        let fields := [("backendPolling",c.report)]
        let answer ← match c.issue with
          | none =>
            report level (if level == .declarative then "valid" else "checked")
              (some []) none false (some []) (some PLpgSQL.profileName) c.conditions (extraFields := fields)
          | some issue =>
            report level (if level == .declarative then "invalid" else "rejected")
              none (some issue) (profileName := some PLpgSQL.profileName) (externalConditions := c.conditions)
              (extraFields := fields)
        return {answer with initialInline := input.isNone}
  if InitialCatalog.StandaloneRoutines.relevant statement ||
      InitialCatalog.StandaloneOperators.relevant statement || (statement matches .callableDefinition _) ||
      (input.isNone && (statement matches .conversionDDL _ | .guc _ | .sequenceDDL _)) then
    if let some answer ← standaloneRegistration? options.postgresTyped level input source statement reply then
      if let .routine r := statement then
        if input.isSome && (r.body matches .plpgsql _) then
          let registered ← standalonePLBody options.postgresTyped level source r answer
          if let some result ← controlBody? options.postgresTyped level source r registered then return result
          return registered
      return answer
  let some schema := input | return reply
  if let .routine r := statement then
    if r.body matches .plpgsql _ then
      if let .ok doc := Lean.Json.parse schema then
        if doc == Lean.Json.mkObj [("tables",.arr #[])] then
          return ← standalonePLBody options.postgresTyped level source r reply
        if (doc.getObjVal? "plpgsqlCommandBindings").isOk then
          let script := options.postgresTyped
          let .ok body := if script then reply.result.getObjVal? "bodyAssurance" else .ok reply.result
            | return reply
          let .ok creation := if script then .ok reply.result else reply.result.getObjVal? "creationAssurance"
            | return reply
          if let some response ← dynamicEntry? script level source statement body
              {reply with result := creation} (some doc) then return response
  -- The executable tier can stop at the user inventory or return a
  -- family-level descriptor. Recover the specific outstanding obligation
  -- before attempting any conditional rule. Keep the original answer if
  -- that obligation is already decided or the additional premises fail.
  let recover := match statement with
    | .alterTable .. => (InitialCatalog.SystemProtection.check? statement).isSome
    | .query q =>
      (reply.result.getObjValAs? String "profile").toOption == some "sqlean-expanded-v0" ||
        stockAggregateGap q reply
    | .explain .. | .truncate _ =>
      (reply.result.getObjValAs? String "profile").toOption == some "sqlean-expanded-v0"
    | _ => false
  let prior ← if level == .executable && recover && InitialCatalog.StandaloneUtility.accepts schema then
      baseStatementReport options .declarative source statement input reduction
    else pure reply
  -- Resolving an earlier scalar call can expose a stock relation inside
  -- a later subquery. A table-only check cannot see those catalog rows.
  -- Require a complete stock projection under the compact schema. A
  -- missing source must be diagnosed by the same query analysis, since
  -- an earlier expression can fail before that source is reached.
  if prior.exitCode == 1 && InitialCatalog.StandaloneUtility.accepts schema &&
      (prior.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption ==
        some "relation_binding" then
    if let .query q := statement then
      if let .select s := q.body then
        let refs := Advanced.queryTableReferences 1024 q
        if s.source.isNone && !refs.isEmpty && InitialCatalog.CatalogSelect.supplemental q &&
            s.items.any (fun item => match item with
              | .expression e _ => implicitCatalogCall e
              | _ => false) then
          let stock := InitialCatalog.CatalogSelect.check? q
          let decision : Option (Except String (List SelectContract.OutputColumn)) :=
            (stock.map (·.result)).orElse fun _ => (InitialCatalog.CatalogSelect.extended? q).map (·.result)
          let profile := some InitialCatalog.CatalogSelect.profileName
          -- An empty table list alone cannot exclude a visible application
          -- overload or a temporary relation on the search path.
          let conditions := freshDatabaseConditions ++ InitialCatalog.CatalogSelect.conditions
          match decision with
          | some (.error "42P01") =>
            return ← report level (if level == .declarative then "invalid" else "rejected") none
              (some ⟨"postgresql.42P01",InitialCatalog.CatalogSelect.failureDetail "42P01"⟩)
              (profileName := profile)
              (externalConditions := conditions)
              (extraFields := [("refutation",toJson "initial-catalog-select")])
          | some (.ok output) =>
            if stock.isSome && refs.all (fun (ns,n) =>
                ns.all (· == "pg_catalog") && InitialCatalog.relationNames.contains n) then
              return ← report level (if level == .declarative then "valid" else "checked")
                (some (output.map contractColumnJson)) none true
                (some (output.map (fun col => col.collation.map CollationId.label)))
                profile conditions
          | _ => pure ()
  unless prior.exitCode == 3 && InitialCatalog.StandaloneUtility.accepts schema do return reply
  let .ok diagnostic := prior.result.getObjVal? "diagnostic" | return reply
  let .ok reason := diagnostic.getObjValAs? String "code" | return reply
  let profile := (prior.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
  let good := if level == .declarative then "valid" else "checked"
  let bad := if level == .declarative then "invalid" else "rejected"
  let pending := (prior.result.getObjVal? "staticContract").toOption.toList.map (fun c => ("staticContract",c))
  -- An explicit empty table list does not imply a publisher exists.
  -- Only certify local admission or a local error, retaining the original
  -- catalog obligation. Disconnected changes use the transition checker.
  if let .replicationDDL cmd := statement then
    unless reason == "replication.catalog" do return reply
    let fields := ("priorDiagnostic",diagnostic) :: pending
    if let some cert := InitialCatalog.Replication.admission? cmd then
      return ← report level good (some []) none false (some []) (some InitialCatalog.Replication.publisherProfile)
        InitialCatalog.Replication.publisherConditions
        (extraFields := ("stage",toJson "publisher-connection") :: ("subscriptionRequest",toJson cert.plan) :: fields)
    if let some (.error (d,_)) := InitialCatalog.replication cmd then
      if ["postgresql.42809","postgresql.42602"].contains d.code then
        return ← report level bad none (some d) (profileName := profile)
          (externalConditions := InitialCatalog.replicationConditions) (extraFields := fields)
    return reply
  let catalogResult := fun (field : String) (facts : Lean.Json) (conditions : List String)
      (unchanged : Bool) (issue : Option String) (message : String) => do
    let fields := (field,facts.setObjVal! "priorDiagnostic" diagnostic) :: pending
    if let some code := issue then
      report level bad none (some ⟨"postgresql." ++ code,message⟩)
        (profileName := profile) (externalConditions := conditions) (extraFields := fields)
    else
      let effects := if unchanged then fields else ("catalogUnchanged",toJson false) :: fields
      report level good (some []) none unchanged (some []) profile conditions (extraFields := effects)
  if InitialCatalog.AddressLookup.relevant statement then
    if let some c := InitialCatalog.AddressLookup.check? schema reason statement then
      return ← catalogResult "addressLookup" c.json c.conditions c.unchanged c.issue
        "The object, owner or label provider failed the requested catalog operation."
  if InitialCatalog.DefinitionLookup.relevant statement then
    if let some c := InitialCatalog.DefinitionLookup.check? schema reason statement then
      return ← catalogResult "definitionLookup" c.json c.conditions c.unchanged c.issue
        "The definition fails validation in the stated namespace and storage inventory."
  if InitialCatalog.RoleRoutineLookup.relevant statement then
    if let some c := InitialCatalog.RoleRoutineLookup.check? schema reason statement then
      return ← catalogResult "roleRoutineLookup" c.json c.conditions c.unchanged c.issue
        "The requested operation fails under the stated role, routine and session conditions."
  if InitialCatalog.CastLookup.relevant statement then
    if let some c := InitialCatalog.CastLookup.check? schema reason statement then
      return ← catalogResult "castLookup" c.json c.conditions c.unchanged c.issue
        "The cast declaration or removal fails under the stated type and function inventory."
  if InitialCatalog.RoleEditLookup.relevant statement then
    if let some c := InitialCatalog.RoleEditLookup.check? schema reason statement then
      return ← catalogResult "roleEditLookup" c.json c.conditions c.unchanged c.issue
        "The role or object edit fails under the stated catalog and session conditions."
  if InitialCatalog.SourceLookup.relevant statement then
    if let some c := InitialCatalog.SourceLookup.check? schema reason statement then
      return ← catalogResult "sourceLookup" c.json c.conditions c.unchanged c.issue
        "The wrapped query uses an unbound star or a misplaced DEFAULT."
  if InitialCatalog.DescribeLookup.relevant statement then
    if let some cert := InitialCatalog.DescribeLookup.check? schema reason statement then
      let name := InitialCatalog.DescribeLookup.profileName
      let conditions := InitialCatalog.DescribeLookup.conditions
      let info := fun (rule : String) => ("describeLookup", Lean.Json.mkObj [
        ("priorDiagnostic",diagnostic),("rule",toJson rule),("stage",toJson "parse-describe")])
      match cert.evidence with
      | .describe prepared =>
        return ← reportDescription level conditions prepared name (info "descriptor" :: pending)
      | .absent err .. =>
        return ← report level bad none (some ⟨"postgresql." ++ err.code,err.detail⟩)
          (profileName := some name) (externalConditions := conditions)
          (extraFields := info "absent-routine" :: pending)
  if ["comment.catalog","object_drop.catalog"].contains reason then
    if let some r := InitialCatalog.ObjectVisibility.check? schema statement then
      let fields := ("objectVisibility",r.json) :: pending
      let assumptions := InitialCatalog.ObjectVisibility.conditions
      if let some code := r.issue then
        return ← report level bad none (some ⟨"postgresql." ++ code,"The target fails lookup or protection checks in the stated inventory."⟩)
          (profileName := profile) (externalConditions := assumptions) (extraFields := fields)
      return ← report level good (some []) none true (some []) profile assumptions (extraFields := fields)
  if ["collation_version.state","statistics.catalog","relation_alter.catalog"].contains reason then
    if let some r := InitialCatalog.MaintenanceLookup.check? statement then
      let fields := ("maintenanceLookup",r.json.setObjVal! "priorDiagnostic" diagnostic) :: pending
      if let some code := r.issue then
        return ← report level bad none (some ⟨"postgresql." ++ code,"The target or namespace is unavailable under the stated inventory."⟩)
          (profileName := profile) (externalConditions := r.conditions) (extraFields := fields)
      return ← report level good (some []) none r.unchanged (some []) profile r.conditions (extraFields := fields)
  if let some c := InitialCatalog.UtilityNamespace.check? schema reason statement then
    return ← catalogResult "utilityNamespace" c.json c.conditions c.unchanged c.issue
      "Namespace resolution, default collation refresh or domain creation failed under the stated inventory."
  if let some c := InitialCatalog.UtilityState.check? schema reason statement then
    let message := match c.failure with
      | .stopList .. => "The requested stop list is absent from the stock installation."
      | .expiration .. => "The role expiration is not a valid timestamp."
    return ← catalogResult "utilityState" c.json c.conditions false (some c.code) message
  if let some decision := InitialCatalog.UtilityState.searchOptions? schema reason statement then
    let assumptions := InitialCatalog.Objects.conditionsFor statement
    let name := some InitialCatalog.Objects.profileName
    let fields := ("priorDiagnostic",diagnostic) :: pending
    match decision with
    | .reject code _ =>
      return ← report level bad none (some ⟨"postgresql." ++ code,"Invalid text search options."⟩)
        (profileName := name) (externalConditions := assumptions) (extraFields := fields)
    | .accept row _ =>
      return ← report level good (some []) none row.skipped (some []) name assumptions
        (extraFields := ("outputInitialObject",toJson row) :: fields)
  if let some c := InitialCatalog.UtilityDestinations.check? schema reason statement then
    let fields := ("priorDiagnostic",diagnostic) :: c.fields ++ pending
    if let some issue := c.issue then
      return ← report level bad none (some issue) (profileName := some c.profile)
        (externalConditions := c.conditions) (extraFields := fields)
    return ← report level good (some c.columns) none c.unchanged (some c.collations)
      (some c.profile) c.conditions (extraFields := fields)
  if let some c := InitialCatalog.StandaloneDestinations.check? schema reason statement then
    let fields := ("priorDiagnostic",diagnostic) :: c.fields ++ pending
    if let some issue := c.issue then
      return ← report level bad none (some issue) (profileName := some c.profile)
        (externalConditions := c.conditions) (extraFields := fields)
    return ← report level good (some c.columns) none c.unchanged (some c.collations)
      (some c.profile) c.conditions (extraFields := fields)
  if let some c := InitialCatalog.SystemProtection.check? statement then
    let fields := ("systemProtection",c.json diagnostic) :: pending
    return ← report level bad none
      (some ⟨"postgresql." ++ c.issue.code,"The target is a protected system relation or an ineligible sequence owner."⟩)
      (profileName := profile) (externalConditions := InitialCatalog.SystemProtection.conditions)
      (extraFields := fields)
  if let .cursor (.declare d) := statement then
    unless reason == "cursor_environment" do return reply
    let some c := CursorContract.Standalone.inspect? d source contractColumnJson | return reply
    let assumptions := CursorContract.Standalone.assumptions ++ c.response.conditions
    let fields := CursorContract.Standalone.fields c ++ pending
    if let some issue := c.response.failure then
      return ← report level bad none (some issue) (profileName := profile)
        (externalConditions := assumptions) (extraFields := fields)
    return ← report level good (some []) none false (some []) profile assumptions (extraFields := fields)
  if let .query q := statement then
    if let some c := InitialCatalog.StandaloneCalls.check? schema reason q then
      let fields := ("standaloneCalls",c.json.setObjVal! "priorDiagnostic" diagnostic) :: pending
      match c.result with
      | .failure state detail =>
        return ← report level bad none (some ⟨"postgresql." ++ state,detail⟩)
          (profileName := profile) (externalConditions := c.conditions) (extraFields := fields)
      | .projection output params =>
        return ← report level good (some (output.map contractColumnJson)) none true
          (some (output.map (fun col => col.collation.map CollationId.label))) profile c.conditions
          (extraFields := ("inferredParameterTypes",toJson (params.map contractSqlTypeName)) ::
            ("sqlOutputTypes",toJson (output.map (fun col => contractSqlTypeName col.type.base))) :: fields)
      | .composite label relation =>
        let output := Lean.Json.mkObj [("name",toJson label),("type",toJson relation),("nullable",toJson false)]
        return ← report level good (some [output]) none true (some [none]) profile c.conditions
          (extraFields := fields)
  -- Existing lookup certificates include phase-specific evidence. Only
  -- specialize the compact catalog if those checks left the command open.
  let some c := InitialCatalog.BodyLookup.check? source reason statement | do
    if let some answer ← standaloneLookupReport? options level source statement prior.result then return answer
    if let some obj := InitialCatalog.StandaloneObjects.check? schema reason statement then
      return ← catalogResult "standaloneObjects" obj.json obj.conditions obj.unchanged obj.issue
        "The supplied operation fails the stock object, ownership or dependency check."
    if let some ddl := InitialCatalog.StandaloneDDL.check? schema reason statement then
      let result ← initialStatementReport {options with schemaFile := none} level source statement none none
      unless ddl.matchesReport result.result do return reply
      let doc := (result.result.setObjVal! "priorDiagnostic" diagnostic).setObjVal! "standaloneDDL" ddl.json
      let doc := pending.foldl (fun acc pair => acc.setObjVal! pair.1 pair.2) doc
      return {result with result := doc}
    if let some record := InitialCatalog.ControlRecords.check? schema reason statement then
      let result ← initialStatementReport {options with schemaFile := none} level source statement none none
      unless record.matchesReport result.result do return reply
      let doc := (result.result.setObjVal! "priorDiagnostic" diagnostic).setObjVal! "controlRecord" record.json
      return {result with result := pending.foldl (fun acc pair => acc.setObjVal! pair.1 pair.2) doc}
    if statement matches .conversionDDL _ | .guc _ | .sequenceDDL _ then
      if let some answer ← standaloneRegistration? options.postgresTyped level input source statement reply then
        return answer
    return reply
  let r := c.result
  let info := Lean.Json.mkObj ([("priorDiagnostic",diagnostic),("rule",toJson r.rule),
    ("stage",toJson r.phase.label),("registration",toJson r.registration)] ++ r.facts)
  let fields := ("bodyLookup",info) :: ("stage",toJson r.phase.label) :: pending
  let assumptions := InitialCatalog.BodyLookup.conditions ++ r.assumptions
  let result ← match r.issue with
    | some issue =>
      report level bad none (some issue) (profileName := profile)
        (externalConditions := assumptions) (extraFields := fields)
    | none => report level good (some []) none false (some []) profile assumptions (extraFields := fields)
  return {result with initialInline := reply.initialInline}

/-- Parse and Describe provide names and base OIDs. Retain the CLI's
existing type labels for the standard scalar types. Do not synthesize a
column if its stock type identity has no representation. -/
private def describedField (field : String × Nat) : Option (Lean.Json × Option String) := do
  let (name,oid) := field
  if let some ty := InitialCatalog.FunctionInventory.scalar oid then
    let column : SelectContract.OutputColumn := ⟨name,⟨ty,true⟩,ty.defaultCollation⟩
    return (contractColumnJson column,column.collation.map CollationId.label)
  let label ← match oid with
    | 83 => some "pg_class"
    | 2202 => some "regprocedure"
    | 4089 => some "regnamespace"
    | _ => none
  return (Lean.Json.mkObj [("name",toJson name),("type",toJson label),("nullable",toJson true)],none)

/-- Refine only unresolved judgments under the two initial catalog profiles.
For a generic executable fallback, recover the declarative obligation first.
Keep every earlier registration and all caller-supplied inventories intact. -/
private def contextStatementReport (options : Options) (level : Assurance.Level) (source : String)
    (statement : Advanced.Statement) (schemaInput : Option String := none)
    (reduction : Option PostgresGrammar.ReductionErrors.Failure := PostgresScript.reductionError? source) : IO AssuranceReply := do
  let reply ← priorStatementReport options level source statement schemaInput reduction
  unless ordinaryOptions options level reduction && (InitialCatalog.ControlAddresses.relevant statement ||
    InitialCatalog.ControlPrincipals.relevant statement || InitialCatalog.ControlDefinitions.relevant statement ||
    InitialCatalog.ControlQueries.relevant statement || InitialCatalog.ContextCommands.relevant statement ||
    InitialCatalog.ContextSession.relevant statement || InitialCatalog.ContextRoutines.relevant statement ||
    InitialCatalog.MaintenanceAnalysis.relevant statement ||
    InitialCatalog.RelationAnalysis.relevant statement ||
    InitialCatalog.TargetAnalysis.relevant statement ||
    InitialCatalog.CallableAnalysis.relevant statement ||
    InitialCatalog.LocaleAnalysis.relevant statement ||
    InitialCatalog.NamespaceAnalysis.relevant statement ||
    (statement matches .procedureCall _) ||
    InitialCatalog.ResourceAnalysis.relevant statement ||
    InitialCatalog.ChannelAnalysis.relevant statement ||
    InitialCatalog.StockDestinationAnalysis.relevant statement ||
    InitialCatalog.PublisherAnalysis.relevant statement ||
    (statement matches .createTable _)) do return reply
  let recover := level == .executable &&
    (reply.result.getObjValAs? String "profile").toOption == some "sqlean-expanded-v0"
  unless reply.exitCode == 3 || recover do return reply
  let input ← if schemaInput.isNone then options.schemaFile.mapM IO.FS.readFile else pure schemaInput
  unless input.all InitialCatalog.StandaloneUtility.accepts do return reply
  let schema := input.getD "{\"tables\":[]}"
  let prior ← if recover then priorStatementReport options .declarative source statement input reduction else pure reply
  unless prior.exitCode == 3 do return reply
  let .ok diagnostic := prior.result.getObjVal? "diagnostic" | return reply
  let .ok reason := diagnostic.getObjValAs? String "code" | return reply
  let pending := ["staticContract","bodyAssurance","inlineCompilation"].filterMap fun key =>
    (prior.result.getObjVal? key).toOption.map (key,·)
  let describe := fun (profile : String) (conditions : List String) (issue : Option SelectContract.Diagnostic)
      (unchanged : Bool) (facts : List (String × Lean.Json)) (columns : List Lean.Json)
      (collations : List (Option String)) => do
    let fields := ("priorDiagnostic",diagnostic) :: facts ++ pending
    let answer ← match issue with
      | some d =>
        report level (if level == .declarative then "invalid" else "rejected") none (some d)
          (profileName := some profile) (externalConditions := conditions) (extraFields := fields)
      | none =>
        report level (if level == .declarative then "valid" else "checked") (some columns) none unchanged
          (some collations) (some profile) conditions (extraFields := fields)
    return {answer with initialInline := reply.initialInline}
  let decide := fun profile conditions issue unchanged facts =>
    describe profile conditions issue unchanged facts [] []
  if let .query q := statement then
    let refs := Advanced.queryTableReferences 1024 q
    let cteOnly := !q.recursive && !q.ctes.isEmpty && q.ctes.all (fun c =>
      (Advanced.queryTableReferences 1024 c.query).isEmpty) &&
      refs.all (fun (ns,n) => ns.isNone && q.ctes.any (·.name == n))
    if (reason == "derived_locking" && refs.isEmpty) ||
        (reason == "lateral_source" && !q.locking.isEmpty && cteOnly) then
      let obligation : SelectContract.Diagnostic := ⟨reason, "Row locks on derived queries require source analysis"⟩
      if let some answer ← reportDerivedQuery? level SelectContract.Profile.basicV37 [] [] schema q 1024 obligation then
        let json := answer.result.setObjVal! "priorDiagnostic" diagnostic
        return {answer with result := json.setObjVal! "derivedLock" (toJson true)}
    if let some c := InitialCatalog.ContextQueries.check? reason q then
      let profile := InitialCatalog.ContextQueries.profileName
      let conditions := InitialCatalog.ContextQueries.conditions c.val
      let facts := [("contextQuery", Lean.Json.mkObj [
        ("rule", toJson c.val.rule), ("sqlstate", toJson c.val.code)])]
      match c.val with
      | .reject step state =>
        return ← decide profile conditions (some ⟨"postgresql." ++ state,
          "PostgreSQL rejects the query during " ++ step⟩) false facts
      | .projection cols =>
        return ← describe profile conditions none true facts (cols.map contractColumnJson)
          (cols.map (fun col => col.collation.map CollationId.label))
      | .cstring label =>
        let col := Lean.Json.mkObj [("name",toJson label),("type","cstring"),("nullable",toJson false)]
        return ← describe profile conditions none true facts [col] [none]
    if let some c := InitialCatalog.QueryAnalysis.check? reason q then
      let profile := InitialCatalog.QueryAnalysis.profileName
      let conditions := c.rule.conditions
      let rule := c.rule.name
      let facts := fun (code : Option String) (fields : List (String × Nat)) =>
        [("queryAnalysis",Lean.Json.mkObj [("rule",toJson rule),("sqlstate",toJson code),
          ("fields",toJson (fields.map fun (n,id) => Lean.Json.mkObj [
            ("name",toJson n),("typeOid",toJson id)]))])]
      match c.decision with
      | .error state =>
        return ← decide profile conditions (some ⟨"postgresql." ++ state,
          "PostgreSQL rejects the query during " ++ rule ++ " analysis"⟩) false (facts (some state) [])
      | .ok fields =>
        if let some columns := fields.mapM describedField then
          return ← describe profile conditions none true (facts none fields)
            (columns.map Prod.fst) (columns.map Prod.snd)
    if let some c := InitialCatalog.SessionQueries.check? reason q then
      let profile := InitialCatalog.SessionQueries.profileName
      let assumptions := InitialCatalog.SessionQueries.conditions
      let fields := fun (xs : List (SelectContract.OutputColumn × Nat)) =>
        [("sessionQuery",Lean.Json.mkObj [("fields",toJson (xs.map fun (col,oid) =>
          Lean.Json.mkObj [("name",toJson col.name),("typeOid",toJson oid)]))])]
      match c.result with
      | .error state =>
        return ← decide profile assumptions (some ⟨"postgresql." ++ state,
          "PostgreSQL rejects the call or catalog expression during session query analysis"⟩) false (fields [])
      | .ok checked =>
        let cols := checked.val.map Prod.fst
        return ← describe profile assumptions none true (fields checked.val) (cols.map contractColumnJson)
          (cols.map (fun col => col.collation.map CollationId.label))
    if reason == "system_catalog_snapshot" then
      let profile := InitialCatalog.CatalogSelect.profileName
      let conditions := InitialCatalog.CatalogSelect.conditions ++
        ["The independent session in database postgres has the stock search path, unshadowed pg_catalog, an empty public schema and no temporary objects. SQL text is analyzed without client-side substitution."]
      let facts := [("catalogQueryContext",toJson true)]
      if !q.locking.isEmpty && PgCatalogContract.handles [] q then
        let registry : PgCatalogContract.Registry := ⟨PgCatalogContract.relations⟩
        if let .ok cert := PgCatalogContract.check .basicV37 registry [] [] q 1024 then
          return ← describe profile conditions none true facts (cert.output.map contractColumnJson)
            (cert.output.map (fun col => col.collation.map CollationId.label))
      if let some c := InitialCatalog.CatalogSelect.extended? q then
        match c.result with
        | .error state =>
          return ← decide profile conditions (some ⟨"postgresql." ++ state,
            InitialCatalog.CatalogSelect.failureDetail state⟩) false facts
        | .ok cols =>
          return ← describe profile conditions none true facts (cols.map contractColumnJson)
            (cols.map (fun col => col.collation.map CollationId.label))
      if input.isNone then
        if let some c := InitialCatalog.DomainMetadata.check? reason q then
          let queryProfile := InitialCatalog.DomainMetadata.profileName
          let assumptions := InitialCatalog.DomainMetadata.conditions
          let details := fun (xs : List (SelectContract.OutputColumn × Nat)) =>
            [("domainMetadata",Lean.Json.mkObj [("fields",toJson (xs.map fun (col,oid) =>
              Lean.Json.mkObj [("name",toJson col.name),("typeOid",toJson oid)]))])]
          match c.result with
          | .error state =>
            return ← decide queryProfile assumptions (some ⟨"postgresql." ++ state,
              "PostgreSQL rejects the catalog query during domain metadata analysis"⟩) false (details [])
          | .ok checked =>
            let cols := checked.val.map Prod.fst
            return ← describe queryProfile assumptions none true (details checked.val) (cols.map contractColumnJson)
              (cols.map (fun col => col.collation.map CollationId.label))
  if let .doBlock p := statement then
    let stage := ("stage",toJson "plpgsql-body")
    if reason == "plpgsql_dynamic_sql" then
      if let some c := InitialCatalog.SessionExecution.setting? p then
        return ← decide PLpgSQL.profileName InitialCatalog.SessionExecution.settingConditions
          none false (stage :: InitialCatalog.SessionExecution.settingFields c)
    if reason == "plpgsql_portal_rebinding" then
      if let some c := InitialCatalog.SessionExecution.portal? p then
        let conditions := "The initial session has no open portals." :: c.val.conditions
        return ← decide PLpgSQL.profileName conditions c.val.issue false
          (stage :: ("plpgsqlOpenPortals",Lean.Json.arr #[]) :: c.val.fields)
  if let some c := InitialCatalog.ContextSession.check? reason statement then
    if let .guc (.show n) := statement then
      let col := Lean.Json.mkObj [("name",toJson n.toLower),("type","text"),("nullable",toJson false)]
      return ← describe c.profile c.conditions c.issue c.unchanged c.fields [col] [some "default"]
    return ← decide c.profile c.conditions c.issue c.unchanged c.fields
  if let some c := InitialCatalog.ContextCommands.check? reason statement then
    return ← decide c.profile c.conditions c.issue c.unchanged (c.fieldsFor source contractColumnJson ddlCatalogJson)
  if let some c := InitialCatalog.ContextRoutines.check? reason statement then
    return ← decide c.profile c.conditions c.issue c.unchanged c.fields
  if let some c := InitialCatalog.ControlQueries.check? reason statement then
    let facts := [("controlQuery", c.json)]
    if let some state := c.stage.code then
      return ← decide InitialCatalog.ControlQueries.profileName InitialCatalog.ControlQueries.conditions
        (some ⟨"postgresql." ++ state, "PostgreSQL rejects the statement during " ++ c.stage.label⟩)
        false facts
    let col := Lean.Json.mkObj [("name","QUERY PLAN"),("type","text"),("nullable",toJson false)]
    return ← report level (if level == .declarative then "valid" else "checked")
      (some [col]) none true (some [some "default"]) (some InitialCatalog.ControlQueries.profileName)
      InitialCatalog.ControlQueries.conditions
      (extraFields := ("priorDiagnostic",diagnostic) :: ("explainedDestination",Lean.Json.null) :: facts ++ pending)
  if let some c := InitialCatalog.ControlAddresses.check? schema reason statement then
    return ← decide c.profile c.conditions c.issue c.unchanged [("controlAddress",c.json)]
  if let some c := InitialCatalog.ControlPrincipals.check? reason statement then
    return ← decide c.profile c.conditions c.issue c.unchanged (("controlPrincipal",c.report) :: c.fields)
  if let .roleDDL cmd := statement then
    if let some c := InitialCatalog.RoleSettingsAnalysis.check? schema reason cmd then
      let facts := [("roleSettings",c.json)]
      let fields := if c.unchanged || c.issue.isSome then facts else ("catalogUnchanged", toJson false) :: facts
      return ← decide InitialCatalog.RoleSettingsAnalysis.profileName InitialCatalog.RoleSettingsAnalysis.conditions
        c.issue c.unchanged fields
  if let some c := InitialCatalog.ControlDefinitions.check? schema reason statement then
    return ← decide c.profile c.conditions c.issue c.unchanged c.fields
  if let .createTable cmd := statement then
    if reason == "ddl_shape" then
      if let some c := InitialCatalog.ControlTables.check? cmd then
        let issue := c.result.code.map fun code =>
          ⟨"postgresql." ++ code, "PostgreSQL rejects the table declaration in the initial catalog"⟩
        return ← decide InitialCatalog.ControlTables.profileName c.conditions issue false [("controlTable",c.json)]
  let relationReport := fun profile conditions issue unchanged key json =>
    let facts := [(key,json)]
    let facts := if unchanged || Option.isSome issue then facts else ("catalogUnchanged",toJson false) :: facts
    decide profile conditions issue unchanged facts
  if let .procedureCall cmd := statement then
    if reason == "call_environment" then
      if let some (issue,facts) := InitialCatalog.RoutineEntry.arrayFailure? cmd then
        return ← decide InitialCatalog.RoutineEntry.profileName
          ["PostgreSQL 16.15, stock int4 input and casts with no interfering hooks. CALL transforms arguments before procedure lookup."]
          (some issue) false [("arrayInput",facts)]
  if let some c := InitialCatalog.LocaleAnalysis.check? reason statement then
    return ← describe InitialCatalog.LocaleAnalysis.profileName InitialCatalog.LocaleAnalysis.conditions
      c.issue c.unchanged (("localeAnalysis",c.json) :: c.fields) c.columns c.collations
  if let some c := InitialCatalog.CallableAnalysis.check? reason statement then
    return ← relationReport InitialCatalog.CallableAnalysis.profileName InitialCatalog.CallableAnalysis.conditions
      c.issue c.unchanged "callableAnalysis" c.json
  if let some c := InitialCatalog.NamespaceAnalysis.check? reason statement then
    return ← relationReport InitialCatalog.NamespaceAnalysis.profileName InitialCatalog.NamespaceAnalysis.conditions
      c.issue c.unchanged "namespaceAnalysis" c.json
  if let some c := InitialCatalog.ResourceAnalysis.check? reason statement then
    return ← relationReport InitialCatalog.ResourceAnalysis.profileName c.conditions
      c.issue false "resourceAnalysis" c.facts
  if let some c := InitialCatalog.PublisherEntry.check? reason statement then
    return ← decide InitialCatalog.PublisherEntry.profileName InitialCatalog.PublisherEntry.conditions
      none false [("stage",toJson "publisher-connection"),("subscriptionRequest",toJson c.plan),
        ("publisherObligation",c.json)]
  if let some c := InitialCatalog.PublisherAnalysis.check? reason statement then
    return ← relationReport InitialCatalog.PublisherAnalysis.profileName InitialCatalog.PublisherAnalysis.conditions
      c.issue c.unchanged "publisherAnalysis" c.json
  if let some c := InitialCatalog.ChannelAnalysis.check? reason statement then
    return ← describe InitialCatalog.ChannelAnalysis.profileName InitialCatalog.ChannelAnalysis.conditions
      c.issue c.unchanged (("channelAnalysis",c.json) :: c.fields contractColumnJson) c.columns c.collations
  if let some c := InitialCatalog.StockDestinationAnalysis.check? reason statement then
    return ← describe InitialCatalog.StockDestinationAnalysis.profileName InitialCatalog.StockDestinationAnalysis.conditions
      c.issue c.unchanged (("destinationAnalysis",c.json) :: c.fields) c.columns c.collations
  if let some c := InitialCatalog.TableAnalysis.check? reason statement then
    return ← relationReport InitialCatalog.TableAnalysis.profileName InitialCatalog.TableAnalysis.conditions
      c.issue c.unchanged "tableAnalysis" c.json
  if let some c := InitialCatalog.MaintenanceAnalysis.check? reason statement then
    return ← relationReport InitialCatalog.MaintenanceAnalysis.profileName InitialCatalog.MaintenanceAnalysis.conditions
      c.issue c.unchanged "maintenanceAnalysis" c.json
  if let some c := InitialCatalog.RelationAnalysis.check? reason statement then
    return ← relationReport InitialCatalog.RelationAnalysis.profileName InitialCatalog.RelationAnalysis.conditions
      c.issue c.unchanged "relationAnalysis" c.json
  if let some c := InitialCatalog.TargetAnalysis.check? reason statement then
    return ← relationReport InitialCatalog.TargetAnalysis.profileName InitialCatalog.TargetAnalysis.conditions
      c.issue c.answer.unchanged "targetAnalysis" c.json
  if let some compact := input then
    if let some _ := InitialCatalog.TargetAnalysis.project? compact reason statement then
      let stock ← priorStatementReport {options with schemaFile := none} level source statement none reduction
      let good := if level == .declarative then "valid" else "checked"
      let bad := if level == .declarative then "invalid" else "rejected"
      let status := (stock.result.getObjValAs? String "status").toOption
      unless status == some good || status == some bad do return reply
      -- Keep earlier embedded judgments intact. A compact catalog
      -- cannot supersede a body judgment made for that same caller.
      let mut result := stock.result.setObjVal! "snapshotObligation" diagnostic
      for (k,v) in pending do
        if let .ok existing := result.getObjVal? k then
          unless existing == v do return reply
        result := result.setObjVal! k v
      return withAssumptions {stock with result} InitialCatalog.TargetAnalysis.conditions
  return reply

/-- Extended Parse can complete an unbound numbered input. Reuse the
declarative obligation for both assurance tiers, including cases where
the fixed-binding checker reached a parameter before the stock call. -/
private def sessionParameters? (options : Options) (level : Assurance.Level) (source : String)
    (q : Advanced.Query) (input : Option String) (reply : AssuranceReply)
    (reduction : Option PostgresGrammar.ReductionErrors.Failure) : IO (Option AssuranceReply) := do
  unless ordinaryOptions {options with parameterTypes := none} level reduction &&
      (!(Advanced.queryParameters 1024 q).isEmpty ||
       (options.parameterTypes.isNone && InitialCatalog.SessionParameters.anchored false q)) do return none
  let schema ← if input.isNone then options.schemaFile.mapM IO.FS.readFile else pure input
  unless schema.all InitialCatalog.StandaloneUtility.accepts do return none
  let prior ← if level == .declarative then pure reply
    else contextStatementReport options .declarative source (.query q) schema reduction
  let .ok diag := prior.result.getObjVal? "diagnostic" | return none
  let .ok reason := diag.getObjValAs? String "code" | return none
  -- Unqualified OIDs can stop at the environment check. A qualified
  -- declaration can instead reach the generic array overload checker.
  let declaredOid := options.parameterTypes.isSome &&
    ((prior.exitCode == 3 && ["environment_type","array_element_equality"].contains reason) ||
     (prior.exitCode == 1 && reason == "quantified_comparison_signature"))
  unless declaredOid ||
      (prior.exitCode == 3 && ["function_signature","cast_type","type_catalog_missing","pg_scalar_operands"].contains reason) ||
      (options.parameterTypes.isNone && prior.exitCode == 1 && reason == "parameter_binding") do return none
  let .ok env := Assurance.parseContractParameterTypes (options.parameterTypes.getD "") | return none
  let some cert := InitialCatalog.SessionParameters.check? q env | return none
  if options.parameterTypes.isSome && cert.indices.any (· > env.length) then return none
  if declaredOid then
    unless InitialCatalog.SessionParameters.usesOid cert.initial cert.indices do return none
    -- A generic rejection can be replaced only by a verified success.
    if prior.exitCode == 1 && (cert.result matches .error _) then return none
  let profile := some InitialCatalog.SessionParameters.profileName
  let conditions := InitialCatalog.SessionParameters.conditions
  let facts := fun (types : List Nat) (fields : List InitialCatalog.SessionParameters.Output) =>
    [("priorDiagnostic",diag),("sessionParameters",Lean.Json.mkObj [
      ("suppliedOids",toJson cert.initial),("parameterOids",toJson types),
      ("fields",toJson (fields.map fun f => Lean.Json.mkObj [
        ("name",toJson f.column.name),("typeOid",toJson f.typeOid)]))])] ++
      (prior.result.getObjVal? "staticContract").toOption.toList.map (fun x => ("staticContract",x))
  match cert.result with
  | .error state =>
    return some (← report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql." ++ state,"PostgreSQL rejects the parameterized session query at Parse"⟩)
      (profileName := profile) (externalConditions := conditions) (extraFields := facts [] []))
  | .ok desc =>
    let some params := desc.types.mapM InitialCatalog.SessionQueries.descriptor | return none
    let cols := desc.fields.map (·.column)
    return some (← report level (if level == .declarative then "valid" else "checked")
      (some (cols.map contractColumnJson)) none true (some (cols.map (·.collation.map CollationId.label)))
      profile conditions (extraFields := facts desc.types desc.fields ++
        [("inferredParameterTypes",toJson (params.map contractSqlTypeName)),
         ("sqlOutputTypes",toJson (cols.map fun c => contractSqlTypeName c.type.base))]))

/-- An exact application signature can outrank an implicit or polymorphic
stock match even when pg_catalog is searched first. -/
private def stockOverloadIssue? (schema : String) (statement : Advanced.Statement) : Option String := Id.run do
  let .ok names := CallContract.visibleRoutineNames schema | return none
  let conflicts := fun (test : String → Bool) =>
    let candidates := names.filter test
    !candidates.isEmpty && anyScalarCall (fun path => match path with
      | [n] => candidates.contains n
      | _ => false) 4096 (toJson statement)
  if conflicts arrayJsonFunction then
    return some "An array or JSON function has a competing signature on the supplied search path"
  if conflicts (fun n => SelectContract.fixedTextNumericFunction n ||
      VisibleScalar.hasStockName n || (VisibleScalar.additionalStock n).isSome) then
    return some "A scalar function has a competing signature on the supplied search path"
  return none

/-- Carry the chosen schema and declared types through both public APIs.
An OID identifies a selected stock declaration only. -/
private def visibleRoutineJson {s name args marked} (choice : VisibleScalar.Choice s name args marked) : Lean.Json :=
  let r := choice.entry
  let kind := match r.kind with
    | .function => "function" | .procedure => "procedure" | .window => "window"
  let arity := args.length
  let expansion := r.variadic.toList.map fun element =>
    ("variadic", Lean.Json.mkObj [("element",toJson (contractSqlTypeName element)),
      ("expanded", toJson (r.expanded marked arity))])
  let omitted := if arity < r.inputs.length then
    [("omittedDefaults",toJson (r.inputs.length - arity))] else []
  Lean.Json.mkObj ([("schema",toJson r.schema),("name",toJson r.name),("kind",toJson kind),
    ("searchPath",toJson s.path),("variadicNotation",toJson marked),
    ("inputs",toJson (r.inputs.map contractSqlTypeName)),("stockOid",toJson r.stockOid),
    ("result",toJson (r.result.map contractSqlTypeName))] ++ expansion ++ omitted)

/-- An ambiguous call has no selected OID. Expose only facts independent
of the order of DDL in the supplied registry. -/
private def visibleBindingJson {snapshot : VisibleScalar.Snapshot} {site : VisibleScalar.Site}
    {call : VisibleScalar.Call} {types effects decision}
    (binding : VisibleScalar.Binding snapshot site call types effects decision) : String × Lean.Json :=
  let common := [("name",toJson call.name), ("variadicNotation",toJson call.marked),
    ("searchPath",toJson snapshot.path)]
  let supplied := (call.supplied types).map fun x =>
    (x.base.map (fun t => contractSqlTypeName t.unmodified)).getD "unknown"
  let ambiguity := fun fields => ("visibleAmbiguity",Lean.Json.mkObj (common ++ fields))
  match decision, binding with
  | _,.chosen inputs _ choice _ _ _ =>
    if choice.tied.isEmpty then ("visibleRoutine",visibleRoutineJson choice)
    else ambiguity [("schema",toJson choice.entry.schema),
      ("inputs",toJson (inputs.map contractSqlTypeName)),
      ("candidates",toJson (choice.tied.length + 1))]
  | _,.missing _ =>
    ("visibleMissing",Lean.Json.mkObj (("inputs",toJson supplied) :: common))
  | _,.ambiguous a b rest _ _ =>
    let vectors := (a :: b :: rest).map (·.map contractSqlTypeName)
    let sorted := vectors.mergeSort fun l r => decide (String.intercalate "," l ≤ String.intercalate "," r)
    ambiguity [("inputs",toJson supplied), ("candidates",toJson sorted.length),
      ("candidateInputs",toJson sorted)]

/-- These are declared OIDs. A polymorphic result may be the table row
or its array, even when an explicit cast ultimately produces text. -/
private def visibleRowFieldJson {s scope} (b : VisibleScalar.RowField.Binding s scope) : Lean.Json :=
  let f := b.declaration
  let kind := match f.kind with
    | .scalar => "function" | .aggregate => "aggregate" | .ordered => "ordered"
    | .hypothetical => "hypothetical" | .window => "window"
  Lean.Json.mkObj [("name",toJson b.ref.name),("qualifier",toJson b.ref.qualifier),
    ("kind",toJson kind),("stockOid",toJson f.oid),("inputOid",toJson f.input),
    ("resultOid",toJson f.output),("variadic",toJson f.variadic)]

private def visibleNamedFieldJson {s scope} (b : VisibleScalar.RowField.Named s scope) : Lean.Json :=
  let e := b.choice.entry
  let row := (b.id.schema.map (fun ns => quoteIdent ns ++ ".")).getD "" ++ quoteIdent b.id.name
  let common := [("name",toJson b.ref.name),("qualifier",toJson b.ref.qualifier),
    ("schema",toJson e.schema),("searchPath",toJson s.path)]
  if !b.choice.tied.isEmpty then
    Lean.Json.mkObj (common ++ [("kind",toJson "ambiguous"),("inputs",toJson [row]),
      ("candidates",toJson (b.choice.tied.length + 1))])
  else
    let kind := match e.kind with
      | .function => "function" | .procedure => "procedure" | .window => "window"
    let declared := row ++ (if e.array then "[]" else "")
    let defaults := if e.suffix.isEmpty then [] else [("omittedDefaults",toJson e.suffix.length)]
    Lean.Json.mkObj (common ++ [("kind",toJson kind),("stockOid",Lean.Json.null),
      ("inputs",toJson (declared :: e.suffix.map contractSqlTypeName)),
      ("result",toJson (e.result.map contractSqlTypeName)),("variadic",toJson e.variadic)] ++ defaults)

private def visibleRecordJson {s scope} (b : VisibleScalar.RowField.RecordCast s scope) : Lean.Json :=
  Lean.Json.mkObj [("name",toJson b.ref.name),("qualifier",toJson b.ref.qualifier),("resultOid",toJson 2249)]

private def visibleCheck? (schema : String) (q : Advanced.Query) :
    Option (List (List String × String) × VisibleScalar.Decision × List (String × Lean.Json)) := do
  if let some proof := VisibleScalar.check? schema q then
    return ([(proof.snapshot.names,proof.call.name)],proof.decision,[visibleBindingJson proof.binding])
  let compound ← VisibleScalar.Composition.check? schema q
  let bindings := compound.calls.filterMap fun
    | .routine r => some (visibleBindingJson r.proof.binding)
    | _ => none
  let rowFields := compound.calls.filterMap fun
    | .field b => some (visibleRowFieldJson b)
    | .named b => some (visibleNamedFieldJson b)
    | _ => none
  let coercions := compound.calls.filterMap fun
    | .recordCast b => some (visibleRecordJson b)
    | _ => none
  let names := compound.calls.filterMap fun
    | .routine r => some (compound.snapshot.allNames,r.call.name)
    | .field b => some (compound.snapshot.allNames,b.ref.name)
    | .named b => some (compound.snapshot.allNames,b.ref.name)
    | .recordCast b => some (compound.snapshot.allNames,b.ref.name)
    | .printed .. => none
  let successful := bindings.filterMap fun (key,value) =>
    if key == "visibleRoutine" then some value else none
  let failures := bindings.filter (fun field => field.1 != "visibleRoutine")
  let rows := if rowFields.isEmpty then [] else [("visibleRowFields",toJson rowFields)]
  let casts := if coercions.isEmpty then [] else [("visibleRowCoercions",toJson coercions)]
  return (names,compound.decision,("visibleRoutines",toJson successful) :: rows ++ casts ++ failures)

private def registryConditions := [
  "The supplied routineRegistry lists all installed application signatures and the effective routine search path. PostgreSQL 16.15 supplies the stock pg_catalog, types, casts, operators and collations.",
  "This checks binding and static types. Privileges, function execution and side effects are external."]

private def rowConditions := [
  "Whole-row lookup assumes ordinary tables without inheritance or custom casts, or a literal VALUES source."]

private def rowResultColumn (label : String) (desc : VisibleScalar.RowResult.Descriptor) : Lean.Json :=
  let basic := fun (t : String) => Lean.Json.mkObj [
    ("name",toJson label),("type",toJson t),("nullable",toJson true)]
  match desc with
  | .cstring => basic "cstring"
  | .anonymous arr => basic (if arr then "record[]" else "record")
  | .named ns table arr =>
    let name := quoteIdent ns ++ "." ++ quoteIdent table ++ (if arr then "[]" else "")
    (basic name).setObjVal! "typeIdentity" (Lean.Json.mkObj [
      ("schema",toJson ns),("name",toJson table),("array",toJson arr)])

/-- The registry closes lookup for an unqualified call. Recheck the
complete enclosing projection with the selected result type, even when
an earlier built-in-only lookup succeeded. A body certificate alone
cannot discharge the separate PL/pgSQL installation obligation. -/
private def visibleScalarReport? (script : Bool) (level : Assurance.Level) (schema : String)
    (stmt : Advanced.Statement) (prior : AssuranceReply) : IO (Option AssuranceReply) := do
  let body := VisibleScalar.Body.extract? stmt
  let query : Option Advanced.Query := match stmt with
    | .query q => some q
    | _ => body.map VisibleScalar.Body.Site.query
  let some q := query | return none
  let some (calls,decision,bindings) := visibleCheck? schema q | return none
  if let some site := body then
    unless site.closed do return none
    if calls.isEmpty && (decision matches .project _) then return none
    for (names,callee) in calls do
      unless site.separate names callee do return none
      if let .project cols := decision then
        let some _ := VisibleScalar.Body.certify? site names callee cols | return none
  let conditions := registryConditions ++
    (if body.isSome then ["The body is analyzed separately from installation, with these bindings in effect and no caller-dependent variables."]
    else []) ++
    (if q.body matches .select {source := some (.table ..), ..} then
      ["The supplied table catalog lists the visible application relations with their column types and collations."]
    else []) ++
    if bindings.any (fun b => b.1 == "visibleRowCoercions") then
      rowConditions ++ ["The supplied tables account for all application types named record on the effective path."]
    else if bindings.any (fun b => b.1 == "visibleRowFields") then rowConditions else []
  let fields := bindings ++ body.toList.map (fun site => ("stage",toJson site.stage))
  let profile := some VisibleScalar.profileName
  let answer ← match decision with
    | .reject code =>
      let message := if code == "42725" then "More than one visible routine matches the effective argument types"
        else if code == "42809" then "The selected routine cannot be used as an ordinary scalar function"
        else if code == "42803" then "The aggregate or ungrouped column is not allowed in this query position"
        else if code == "42702" then "The column name identifies more than one expression"
        else if code == "42703" then "The column is absent from the visible source"
        else if code == "42P01" then "The source relation or qualifier is absent from the visible namespace"
        else if code == "42804" then "The selected result types do not satisfy the enclosing expression"
        else if bindings.any (fun b => b.1 == "visibleMissing") then "No visible routine accepts the supplied argument types"
        else if code == "42883" && bindings.any (fun b => b.1 == "visibleRoutines") then
          "No stock operator accepts the two selected result types"
        else if code == "42883" then "No stock overload of the enclosing function accepts the selected result"
        else "An unknown string is invalid for the selected argument type"
      report level (if level == .declarative then "invalid" else "rejected")
        none (some ⟨"postgresql." ++ code,message⟩) (profileName := profile)
        (externalConditions := conditions) (extraFields := fields)
    | .project cols =>
      let output := if body.isSome then [] else cols
      report level (if level == .declarative then "valid" else "checked")
        (some (output.map contractColumnJson)) none body.isNone
        (some (output.map fun c => c.collation.map CollationId.label)) profile conditions (extraFields := fields)
  if body.any (fun site => site.stage == "plpgsql-body") then
    let .ok creation := if script then .ok prior.result else prior.result.getObjVal? "creationAssurance"
      | return none
    unless (creation.getObjValAs? String "stage").toOption == some "plpgsql-creation" do return none
    if script then return some {prior with result := creation.setObjVal! "bodyAssurance" answer.result}
    return some {answer with result := answer.result.setObjVal! "creationAssurance" creation}
  return some answer

/-- The executable tier may have stopped at the generic expanded checker.
Retry the same expression judgment to recover the precise obligation.
Only a complete registry can close whole-row routine lookup. -/
private def visibleFieldReport? (script : Bool) (level : Assurance.Level) (schema : String)
    (q : Advanced.Query) (prior : AssuranceReply) : IO (Option AssuranceReply) := do
  let some code := (prior.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption
    | return none
  let mut reason := code
  if code == "expanded.rejected" then
    unless (VisibleScalar.decode schema).isSome do return none
    let .ok catalog := Advanced.decodeCatalogJson schema | return none
    match Assurance.checkContract .basicV37 catalog [] q with
    | .unsupported diag => reason := diag.code
    | .valid c =>
      let ⟨.select ⟨[.expression term _],some src,none,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩ := q | return none
      unless (term matches .column ..) || (VisibleScalar.RowField.access? term).isSome do return none
      unless VisibleScalar.Composition.permittedSource (some src) do return none
      return some (← report level "checked" (some (c.output.map contractColumnJson)) none true
        (some (c.output.map fun col => col.collation.map CollationId.label))
        (some SelectContract.Profile.basicV37.name))
    | _ => return none
  unless ["whole_row_function","whole_row_reference","system_column"].contains reason do return none
  if let some c := VisibleScalar.RowResult.check? schema q then
    let label := c.alias.getD c.binding.name
    let column := rowResultColumn label c.result
    let evidence := match c.binding with
      | .routine b => ("visibleRowFields",Lean.Json.arr #[visibleRowFieldJson b])
      | .identity b => ("visibleRowCoercions",Lean.Json.arr #[visibleRecordJson b])
    let castConditions := match c.binding with
      | .routine _ => []
      | .identity _ => ["The supplied tables account for all application types named record on the effective path."]
    let fields := [("visibleRoutines",Lean.Json.arr #[]), evidence]
    return some (← report level (if level == .declarative then "valid" else "checked")
      (some [column]) none true (some [none]) (some VisibleScalar.profileName)
      (registryConditions ++ rowConditions ++ castConditions) (extraFields := fields))
  visibleScalarReport? script level schema (.query q) prior

/-- The prior report may already decide registration and still carry a
separate, unresolved compiler or invocation judgment. Preserve every decided
stage and never infer a caller from a successful registration. -/
private def statementReport (options : Options) (level : Assurance.Level) (source : String)
    (statement : Advanced.Statement) (schemaInput : Option String := none)
    (reduction : Option PostgresGrammar.ReductionErrors.Failure := PostgresScript.reductionError? source) : IO AssuranceReply := do
  let reply ← contextStatementReport options level source statement schemaInput reduction
  if level != .syntax && reduction.isNone && (schemaInput.isSome || options.schemaFile.isSome) &&
      (statement matches .query _ | .routine _ | .routineDeclaration _ | .doBlock _) then
    let input ← if schemaInput.isNone then options.schemaFile.mapM IO.FS.readFile else pure schemaInput
    if let some issue := input.bind (stockOverloadIssue? · statement) then
      if ordinaryOptions options level reduction then
        if let some schema := input then
          if let some result ← visibleScalarReport? options.postgresTyped level schema statement reply then
            return result
      return ← report level "unsupported" none
        (some ⟨"function_signature", issue⟩)
        (profileName := some SelectContract.Profile.basicV37.name)
    -- A qualified field can itself be the only call. Require an explicit
    -- registry even if it is empty. Leave earlier decided projections intact.
    if let .query q := statement then
      if ordinaryOptions options level reduction then
        if let some schema := input then
          if let some result ← visibleFieldReport? options.postgresTyped level schema q reply then return result
    else if ordinaryOptions options level reduction then
      -- A body may contain only a field projection, with no explicit
      -- function application to trigger the competing-call check above.
      let body := (reply.result.getObjVal? "bodyAssurance").toOption.getD reply.result
      let diagnostic := body.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")
      if diagnostic.toOption.any (fun code =>
          ["whole_row_function","whole_row_reference","system_column","expanded.rejected"].contains code) then
        if let some schema := input then
          if let some result ← visibleScalarReport? options.postgresTyped level schema statement reply then
            return result
  if let .query q := statement then
    if let some decided ← sessionParameters? options level source q schemaInput reply reduction then
      return decided
  unless ordinaryOptions options level reduction &&
      (statement matches .routine _ | .doBlock _) do return reply
  let input ← if schemaInput.isNone then options.schemaFile.mapM IO.FS.readFile else pure schemaInput
  unless input.all InitialCatalog.StandaloneUtility.accepts do return reply
  let good := if level == .declarative then "valid" else "checked"
  let bad := if level == .declarative then "invalid" else "rejected"
  let nested := (reply.result.getObjVal? "bodyAssurance").toOption
  let decide := fun (prior : Lean.Json) (c : InitialCatalog.RoutineAnalysis.Result) => do
    let facts := [("routineAnalysis",c.json),("stage",toJson c.phase)] ++
      ["diagnostic","staticContract","creationAssurance"].filterMap (fun k =>
        (prior.getObjVal? k).toOption.map (if k == "diagnostic" then "priorDiagnostic" else k,·))
    let assumptions := InitialCatalog.RoutineAnalysis.conditions
    let profile := some InitialCatalog.RoutineAnalysis.profileName
    match c.issue with
    | some issue =>
      report level bad none (some issue) (profileName := profile)
        (externalConditions := assumptions) (extraFields := facts)
    | none => report level good (some []) none false (some []) profile assumptions (extraFields := facts)
  let diagnostic := fun (view : Lean.Json) =>
    (view.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption
  -- For an installed function the script and single-statement APIs
  -- present creation and body in opposite orders.
  if let .routine r := statement then
    let body := if options.postgresTyped then nested else
      if (reply.result.getObjVal? "creationAssurance").isOk then some reply.result else none
    if let some prior := body then
      if (prior.getObjValAs? String "status").toOption == some "unsupported" then
        if let some reason := diagnostic prior then
          if let some cert := InitialCatalog.RoutineEntry.check? source reason r then
            let c := cert.answer
            let profile := some InitialCatalog.RoutineEntry.profileName
            let mut fields := [("routineEntry",c.json),("stage",toJson "plpgsql-body")]
            if let .ok d := prior.getObjVal? "diagnostic" then fields := ("priorDiagnostic",d) :: fields
            if let some contract := c.pending then
              -- A checked frame does not bind either dynamic argument.
              let invocation := Lean.Json.mkObj [("status","unsupported"),("stage","invocation"),
                ("staticContract",contract),("diagnostic",diagnosticJson
                  ⟨"plpgsql_dynamic_sql","Supply the query and search path for the dynamic commands"⟩)]
              fields := ("staticContract",contract) :: ("invocationAssurance",invocation) :: fields
            let body ← match c.issue with
              | some issue =>
                  report level bad none (some issue) (profileName := profile)
                    (externalConditions := c.conditions) (extraFields := fields)
              | none => report level good (some []) none false (some []) profile c.conditions (extraFields := fields)
            if options.postgresTyped then
              return {reply with result := reply.result.setObjVal! "bodyAssurance" body.result}
            let .ok creation := prior.getObjVal? "creationAssurance" | return reply
            return {body with result := body.result.setObjVal! "creationAssurance" creation}
          if input.isSome && (r.body matches .plpgsql _) then
            if ["plpgsql_embedded_catalog","plpgsql_local_type"].contains reason then
              if let some c := InitialCatalog.GuardedDefinitions.check? r then
                return ← entryFlowReply options.postgresTyped level reply prior c.outcome
            if reason == "function_signature" then
              if let some c := RoutineContract.Invocation.Temporary.missing? r then
                return ← entryFlowReply options.postgresTyped level reply prior c.outcome true
          if input.isNone && ["plpgsql_record_assignment","plpgsql_return_record"].contains reason then
            if let some cert := PLpgSQL.RecordAlternatives.certify r "{\"tables\":[]}" none reason then
              if let some .valid := cert.outcome then
                let fields := [("recordAlternatives",cert.report),("stage",toJson "plpgsql-body")]
                let result ← report level good (profileName := some RoutineContract.profileName)
                  (externalConditions := PLpgSQL.RecordAlternatives.conditions) (extraFields := fields)
                if options.postgresTyped then
                  return {reply with result := reply.result.setObjVal! "bodyAssurance" result.result}
                let .ok creation := prior.getObjVal? "creationAssurance" | return reply
                return {result with result := result.result.setObjVal! "creationAssurance" creation}
  let mut answer := reply
  if let some prior := nested then
    if (prior.getObjValAs? String "status").toOption == some "unsupported" then
      if let some reason := diagnostic prior then
        if let some c := InitialCatalog.RoutineAnalysis.check? reason statement then
          if c.answer.site != .definition then
            let body ← decide prior c.answer
            answer := {reply with result := reply.result.setObjVal! "bodyAssurance" body.result}
  unless answer.exitCode == 3 do return answer
  let some reason := diagnostic answer.result | return answer
  if let some c := InitialCatalog.RoutineAnalysis.check? reason statement then
    let mut resolved ← decide answer.result c.answer
    if let .doBlock _ := statement then
      resolved := {resolved with initialInline := c.answer.site == .inline}
    if let .ok body := answer.result.getObjVal? "bodyAssurance" then
      resolved := {resolved with result := resolved.result.setObjVal! "bodyAssurance" body}
    return resolved
  if let .routine r := statement then
    if let some schema := input then
      if let some _ := InitialCatalog.RoutineAnalysis.project? schema r reason then
        if reason == "routine_utility_execution" then
          if let some c := RoutineContract.SessionExecution.fresh? source then
            unless c.routine == r do return answer
            let assumptions := InitialCatalog.RoutineAnalysis.conditions ++ InitialCatalog.settingsConditions
            let creation ← report level good (some []) none false (some [])
              (some LanguageRoutineContract.profileName) assumptions
              (extraFields := [("stage",toJson "sql-creation"),("registration",toJson "stock-sql-validator")])
            let body ← reportSessionBody level c.cert assumptions
            if options.postgresTyped then
              return {creation with result := creation.result.setObjVal! "bodyAssurance" body.result}
            return {body with result := body.result.setObjVal! "creationAssurance" creation.result}
          return answer
        -- Rerun the stock checker at the same assurance level. A compact
        -- catalog licenses a conditional answer, never unconditional absence.
        let stock ← contextStatementReport {options with schemaFile := none} level source statement none reduction
        let status := (stock.result.getObjValAs? String "status").toOption
        unless status == some good || status == some bad do return answer
        let mut result := stock.result
        if let .ok prior := answer.result.getObjVal? "diagnostic" then
          result := result.setObjVal! "snapshotObligation" prior
        if let .ok body := answer.result.getObjVal? "bodyAssurance" then
          if let .ok replacement := result.getObjVal? "bodyAssurance" then
            unless replacement == body do return answer
          result := result.setObjVal! "bodyAssurance" body
        return withAssumptions {stock with result} InitialCatalog.RoutineAnalysis.conditions
  return answer

private def runAssurance (options : Options) (level : Assurance.Level) (source : String) : IO UInt32 := do
  let statement ← IO.ofExcept ((Advanced.parse source).mapError fun e => s!"parse error: {e}")
  let reply ← statementReport options level source statement
  if reply.exitCode == 2 then
    (← IO.getStderr).putStrLn (← IO.ofExcept ((reply.result.getObjVal? "message").bind Lean.Json.getStr?))
  else IO.println reply.result.compress
  return reply.exitCode

private def inlineCompilationReport {source : String} (item : PostgresScript.Item source)
    (stored schema : String) (initial projected : Bool) : Lean.Json := Id.run do
  let checked : Except SelectContract.Failure Unit := do
    if projected then
      if let .doBlock p := item.ast then
        if let some cert := PLpgSQL.InlineTypes.certify? schema item.text p then
          return ← discard (item.compileInline (some cert.projection.state) stored)
    let state ← if initial then pure (InitialCatalog.initialRoutineState []) else
      (LanguageRoutineContract.decode schema).mapError (SelectContract.unsupported "language_routine.catalog")
    discard <| item.compileInline state stored
  let checked : Except SelectContract.Failure Unit := do
    if !initial then
      if let .error (.unsupported _) := checked then
        if let .doBlock block := item.ast then
          if let some names := DDLContract.SchemaCreate.namesOnly? schema then
            if let some bad := PLpgSQL.DeclarationLookup.decide? names [] block then
              throw (.invalid bad.issue)
    checked
  if let .error (.unsupported d) := checked then
    if d.code == "plpgsql.definition" && InitialCatalog.StandaloneUtility.accepts schema then
      if let .doBlock p := item.ast then
        if let some cert := PLpgSQL.InlineAnalysis.check? item.text stored p then
          return Lean.Json.mkObj [("stage","plpgsql-inline-compilation"),("status","valid"),
            ("source",toJson stored),("rule",toJson cert.ruleName),("priorDiagnostic",diagnosticJson d),
            ("externalConditions",toJson PLpgSQL.InlineAnalysis.conditions)]
  let result : String × Option SelectContract.Diagnostic := match checked with
    | .ok () => ("valid",none)
    | .error (.invalid d) => ("invalid",some d)
    | .error (.unsupported d) => ("unsupported",some d)
    | .error (.inconclusive d) => ("inconclusive",some d)
  Lean.Json.mkObj ([("stage",toJson "plpgsql-inline-compilation"),("status",toJson result.1),
    ("source",toJson stored)] ++ result.2.toList.map fun d => ("diagnostic",diagnosticJson d))

/-- Retain the exact definition verdict and the invocation diagnostic.
Only a checked symbolic obligation can explain a deferred invocation.
Never reuse the stock assumptions for a caller-supplied snapshot. -/
private def nestedContract? (source : String) (stmt : Advanced.Statement)
    (outer : Lean.Json) : Option Lean.Json := do
  let judgment ← (outer.getObjVal? "bodyAssurance").toOption
  let entry := (judgment.getObjVal? "conditionalEntry").toOption
  let body := entry.getD judgment
  guard ((body.getObjVal? "status" >>= Lean.Json.getStr?).toOption == some "unsupported")
  let diagnostic ← (body.getObjVal? "diagnostic").toOption
  let reason ← (diagnostic.getObjVal? "code" >>= Lean.Json.getStr?).toOption
  let contract ← match reason with
    | "function_signature" => PLpgSQL.CollationInspection.report? stmt
    | "plpgsql_dynamic_sql" => PLpgSQL.DynamicObligation.report? source stmt
    | "routine_polymorphic_invocation" => RoutineContract.SQLSignature.polymorphic? source stmt
    | "routine_signature" =>
      InitialCatalog.SignatureObligation.report? source stmt <|> PLpgSQL.InputBinding.report? source stmt
    | "routine_plpgsql_arguments" =>
      PLpgSQL.ValueEntry.report? source stmt <|> PLpgSQL.RowEntry.report? source stmt
    | "plpgsql_local_type" | "routine_plpgsql_fallthrough" | "plpgsql_cursor_binding" =>
      PLpgSQL.LocalEntry.report? stmt
    | "plpgsql_field_assignment" | "plpgsql_install_inventory" | "plpgsql_type_reference"
    | "plpgsql_row_type" => PLpgSQL.SiteEntry.report? stmt
    | _ => none
  let annotated := body.setObjVal! "staticContract" contract
  return outer.setObjVal! "bodyAssurance" (if entry.isSome then
    judgment.setObjVal! "conditionalEntry" annotated else annotated)

private def typedScriptReport (options : Options) (source : String) : IO (Lean.Json × UInt32) := do
  let parsed ← match PostgresScript.parse source (options.maxTransitions.getD 1000000) with
    | .ok p => pure p
    | .error e => return PostgresScript.errorReport e
  let raw ← options.schemaFile.mapM IO.FS.readFile
  let contexts ← IO.ofExcept (do
    let some schema := raw | return none
    let obj ← (← Lean.Json.parse schema).getObj?
    let some inputs := obj.get? "statementContexts" | return none
    let snapshots ← inputs.getArr?
    unless snapshots.size == parsed.statements.length do
      throw "statementContexts requires one schema snapshot per top-level statement"
    return some snapshots : Except String (Option (Array Lean.Json)))
  let inputAt (i : Nat) := ((contexts.bind (fun snapshots => snapshots[i]?)).map Lean.Json.compress).orElse fun _ => raw
  let validatorsEnabled (i : Nat) := match (inputAt i).bind (fun schema => (LanguageRoutineContract.decode schema).toOption.join) with
    | some state => state.checkFunctionBodies
    | none => true
  let result ← parsed.reportWith contexts.isSome (fun i item => do
    let answer ← statementReport options .declarative item.text item.ast (inputAt i) item.reduction
    let annotated := if (inputAt i).isNone then
      (nestedContract? item.text item.ast answer.result).getD answer.result
    else answer.result
    if item.ast matches .doBlock _ then
      if let some stored := Advanced.inlinePLSource? item.text then
        let compilation := inlineCompilationReport item stored ((inputAt i).getD "{\"tables\":[]}") answer.initialInline
          (annotated.getObjVal? "inlineType").isOk
        return annotated.setObjVal! "inlineCompilation" compilation
    return annotated) (fun i item => do
    unless item.ast matches .quotedRoutine .. do return none
    let schema := (inputAt i).getD "{\"tables\":[]}"
    let .ok catalog := Advanced.decodeCatalogJson schema | return none
    let .ok profile := SelectContract.decodeProfileJson schema | return none
    unless validatorsEnabled i do return none
    return item.definitionAt? {profile,catalog} (options.maxDepth.getD 1024)) validatorsEnabled
  return (result,0)

private def readStdin : IO String := do
  let stdin ← IO.getStdin
  let mut chunks : Array String := #[]
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    chunks := chunks.push line
  pure (String.join chunks.toList)

private def runPostgresGrammar (options : Options) (source : String) : IO UInt32 := do
  let (report, code) := PostgresGrammar.reportMode (options.grammarMode.getD .default)
    source (options.maxTransitions.getD 1000000)
  IO.println report.compress
  pure code

private def run (options : Options) : IO UInt32 := do
  let source ← match options.source, options.queryFile with
    | some source, _ => pure source
    | _, some path => IO.FS.readFile path
    | _, _ => readStdin
  if options.postgresTyped then
    let mode := options.grammarMode.getD .default
    let (result,code) ← if mode == .default then typedScriptReport options source else do
      let ctxSource ← options.schemaFile.mapM IO.FS.readFile
      let args ← IO.ofExcept (Assurance.parseContractParameterTypes (options.parameterTypes.getD ""))
      let ctx ← IO.ofExcept (PostgresGrammar.TypedModes.decodeContext ctxSource args)
      let inventory : Option PostgresGrammar.TypedModes.TypeInventory := do
        guard (mode == .typeName)
        let raw ← ctxSource
        if InitialCatalog.StandaloneUtility.accepts raw then return .standalone
        if let some s := CatalogObjectContract.Lookup.typeOwner? raw then return .owners s
        if let some i := ObjectOwnerContract.TypePath.inventory? raw then return .scoped i
        let s ← DDLContract.SchemaCreate.namesOnly? raw
        return .names s
      pure (PostgresGrammar.TypedModes.report mode source ctx (options.maxTransitions.getD 1000000) inventory)
    IO.println result.compress
    return code
  if options.postgresGrammar then return ← runPostgresGrammar options source
  if let some profile := options.renderAssurance then return ← runRenderAssurance options profile source
  if let some level := options.assurance then return ← runAssurance options level source
  let statement ← match parseStatement source with
    | .ok statement => pure statement
    | .error error => throw (IO.userError s!"parse error: {error}")
  if options.schemaFile.isSome || options.parameterTypes.isSome then
    let schemaSource ← match options.schemaFile with
      | some path => IO.FS.readFile path
      | none => pure "{\"tables\":[]}"
    let catalog ← match Advanced.parseCatalogJson schemaSource with
      | .ok catalog => pure catalog
      | .error error => throw (IO.userError s!"schema error: {error}")
    let params ← match Advanced.parseParameterTypes (options.parameterTypes.getD "") with
      | .ok params => pure params
      | .error error => throw (IO.userError s!"parameter error: {error}")
    let advanced : Bool := match statement with
      | .extended _ => true
      | _ => options.parameterTypes.isSome || catalog.any (fun table =>
        !table.keys.isEmpty || table.columns.any (fun column =>
          column.defaultValue.isSome || column.sqlType.isNullable || column.type.sqlType == .real))
    if advanced then
      let checked ← match parseAndValidateAdvanced catalog params source with
        | .ok checked => pure checked
        | .error error => throw (IO.userError (toString error))
      match checked.statement with
      | .utility _ => IO.println "Valid utility command operands. No result columns."
      | .query _ => IO.println s!"Valid query. Output types: {String.intercalate ", " (checked.result.outputTypes.map toSql)}"
      | .insert query =>
          if query.returning.isEmpty then IO.println "Valid INSERT statement."
          else IO.println s!"Valid query. Output types: {String.intercalate ", " (checked.result.outputTypes.map toSql)}"
      | .update query =>
          if query.returning.isEmpty then IO.println "Valid UPDATE statement."
          else IO.println s!"Valid query. Output types: {String.intercalate ", " (checked.result.outputTypes.map toSql)}"
      | .delete query =>
          if query.returning.isEmpty then IO.println "Valid DELETE statement."
          else IO.println s!"Valid query. Output types: {String.intercalate ", " (checked.result.outputTypes.map toSql)}"
      | _ => IO.println s!"Valid DDL statement. Catalog tables: {checked.result.catalog.length}"
    else match certifyStatement catalog.toSchema statement with
    | .ok certificate =>
      match statement with
      | .select _ | .relational _ | .returning _ _ =>
        IO.println s!"Valid query. Output types: {String.intercalate ", " (certificate.outputTypes.map toSql)}"
      | .insert _ => IO.println "Valid INSERT statement."
      | .update _ => IO.println "Valid UPDATE statement."
      | .delete _ => IO.println "Valid DELETE statement."
      | .extended _ => IO.println "Valid extended statement."
    | .error error => throw (IO.userError s!"validation error: {error}")
  if options.ast then IO.println (reprStr statement)
  else if options.postgres then
    match Advanced.parse source with
    | .ok statement => IO.println (Advanced.renderPostgres statement)
    | .error error => throw (IO.userError s!"parse error: {error}")
  else IO.println (toSql statement)
  pure 0

def main (args : List String) : IO UInt32 := do
  match (parseArgs args {}) >>= validateOptions with
  | .error error =>
    (← IO.getStderr).putStrLn s!"{error}\n{usage}"
    pure 2
  | .ok options =>
    if options.help then
      IO.print usage
      pure 0
    else
      try run options
      catch error =>
        (← IO.getStderr).putStrLn (toString error)
        pure 1
