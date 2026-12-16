import SQLean.RoutineContract.MembershipExecution
import SQLean.AggregateContract.Resolution
import SQLean.PLpgSQL.RowEntry
import SQLean.PLpgSQL.ForeachEntry
import SQLean.PLpgSQL.InputBinding
import SQLean.PLpgSQL.ValueEntry
import SQLean.PLpgSQL.LocalEntry
import SQLean.PLpgSQL.SiteEntry
import SQLean.PLpgSQL.CollationInspection
import SQLean.PLpgSQL.DynamicObligation
import SQLean.RoutineContract.PolymorphicObligation
import SQLean.InitialCatalog.SignatureObligation
import SQLean.PostgresScript
import SQLean.RecordContract
import SQLean.LateralContract.Refutation
import SQLean.AggregateProjection
import SQLean.AggregateAnalysis
import SQLean.RoutineContract.InitialCatalog
import SQLean.RoutineContract.Invocation
import SQLean.InitialCatalog.ExtensionSQL
import SQLean.InitialCatalog.ExtensionEntry
import SQLean.InitialCatalog.GuardedDefinitions
import SQLean.RoutineContract.CatalogSQL
import SQLean.RoutineContract.FinalProjection
import SQLean.RoutineContract.LiteralResult
import SQLean.RoutineContract.ReadOnly
import SQLean.RoutineContract.LocalSettings
import SQLean.PLpgSQL.LocalValue
import SQLean.PLpgSQL.AssignmentEntry
import SQLean.PLpgSQL.TriggerSite
import SQLean.PLpgSQL.TriggerBranch
import SQLean.PLpgSQL.TriggerTransfer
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
import SQLean.InitialCatalog.SchemaChildren
import SQLean.InitialCatalog.EarlyUtility
import SQLean.InitialCatalog.DescribedTable
import SQLean.InitialCatalog.Session
import SQLean.InitialCatalog.Procedure
import SQLean.InitialCatalog.Replication
import SQLean.InitialCatalog.Standalone
import SQLean.InitialCatalog.Foreign
import SQLean.InitialCatalog.Definitions
import SQLean.InitialCatalog.Access
import SQLean.InitialCatalog.Operators
import SQLean.InitialCatalog.OperatorDDL
import SQLean.InitialCatalog.CreateTable
import SQLean.InitialCatalog.Objects
import SQLean.InitialCatalog.ObjectAlterations
import SQLean.InitialCatalog.Descriptions
import SQLean.InitialCatalog.Administration
import SQLean.InitialCatalog.Transfer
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
import SQLean.InitialCatalog.CheckedCalls
import SQLean.InitialCatalog.ScalarOperators
import SQLean.InitialCatalog.ScalarCalls
import SQLean.BoundaryContract
import SQLean.SuppliedBoundary
import SQLean.SuppliedUtility
import SQLean.SuppliedCatalogChecks
import SQLean.SuppliedCall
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
import SQLean.RoutineContract.PolymorphicFamily
import SQLean.PLpgSQL.Initial
import SQLean.PLpgSQL.BodyDefect
import SQLean.PLpgSQL.BodyTransfer
import SQLean.PLpgSQL.InitialValidator
import SQLean.PLpgSQL.InitialUtilities
import SQLean.PLpgSQL.BodyEffects
import SQLean.PLpgSQL.BodyDynamic
import SQLean.PLpgSQL.EntryFlow
import SQLean.PLpgSQL.CommandBinding
import SQLean.PLpgSQL.ScalarQueries
import SQLean.PLpgSQL.CommandArguments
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
import SQLean.PLpgSQL.SuppliedResolution
import SQLean.PLpgSQL.CursorEntry
import SQLean.PLpgSQL.CursorTransfer
import SQLean.PLpgSQL.DatabaseLocale
import SQLean.PLpgSQL.ResolvedLocals
import SQLean.PLpgSQL.PolymorphicEntry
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
import SQLean.PreparedContract.Report
import SQLean.TruncateContract.SchemaJson
import SQLean.TransactionReport
import SQLean.TransactionControl.Json
import SQLean.CursorContract.Report
import SQLean.CursorContract.Requirements
import SQLean.IndexInferenceContract.Json
import SQLean.IndexDefinitionContract.Json
import SQLean.IndexContract.Json
import SQLean.IndexContract.Checker
import SQLean.CallContract.Json
import SQLean.CallContract.Checker
import SQLean.OperatorObjectContract.Json
import SQLean.OpFamilyContract.Json
import SQLean.ForeignTableContract.Json
import SQLean.RelationAlterContract.Json
import SQLean.MutationTreeContract.Checker
import SQLean.WrittenDomainContract.Json
import SQLean.TypeDefinitionContract.Json
import SQLean.MaterializationContract.Json
import SQLean.ConversionContract.Json
import SQLean.ExtensionContract.Json
import SQLean.TablespaceContract.Json
import SQLean.CommentContract.Json
import SQLean.DefaultPrivilegeContract.Json
import SQLean.SequenceContract.Json
import SQLean.StatisticsContract.Json
import SQLean.RowPolicyContract.Json
import SQLean.CompositeContract.Json
import SQLean.CollationVersionContract.Json
import SQLean.LibraryLoadContract.Json
import SQLean.LanguageRoutineContract.PLBindings
import SQLean.LanguageRoutineContract.Json
import SQLean.RoutinePropertyContract.Json
import SQLean.AlterObjectContract.Json
import SQLean.OwnershipContract.Json
import SQLean.PrivilegeContract.Json
import SQLean.RoleContract.Json
import SQLean.RoleContract.PrerequisiteJson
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
  unless ["whole_row_reference","whole_row_function","system_column","relation_source"].contains d.code &&
      ordinaryTablesOnly schema do return none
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

private def reportCursor (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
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
      if let some contract := CursorContract.Requirements.derive? profile catalog params fuel cmd then
        let fields := [("staticContract",contract.val.report contractColumnJson)]
        if let .impossible code := contract.val then
          return ← report level (if level == .declarative then "invalid" else "rejected")
            none (some ⟨"postgresql." ++ code,"The cursor declaration is excluded in every live session"⟩)
            (profileName := name) (extraFields := fields)
        return ← report level "unsupported" none (some d) (profileName := name) (extraFields := fields)
    report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportIndexDefinition (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
    (source : String) (cmd : Advanced.CreateIndexDefinition) (fuel : Nat) : IO AssuranceReply := do
  let name := some IndexDefinitionContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  let env := do return (← IndexContract.decodeState source, ← IndexDefinitionContract.decode source)
  let .ok (state,layout) := env | return ← report level bad none (some ⟨"index_definition.environment","Malformed index or tablespace inventory"⟩) (profileName := name)
  match IndexDefinitionContract.check profile catalog state layout cmd fuel with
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

private def reportCreateIndex (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
    (source : String) (cmd : Advanced.CreateIndex) (fuel : Nat) : IO AssuranceReply := do
  let name := some IndexContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  let state ← match IndexContract.decodeState source with
    | .ok s => pure s
    | .error msg => return ← report level bad none (some ⟨"environment.indexState", msg⟩) (profileName := name)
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
    (cmd : Advanced.ObjectRemoval) (fuel : Nat) : IO AssuranceReply := do
  let name := some ObjectDropContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"object_drop.parameters","DROP has no parameter slots"⟩) (profileName := name)
  let state ← match ObjectDropContract.decode source with
    | .ok s => pure s
    | .error err => return ← report level bad none (some ⟨"object_drop.catalog",err⟩) (profileName := name)
  match ObjectDropContract.check state cmd fuel with
  | .ok c =>
    let result := c.output
    report level (if level == .declarative then "valid" else "checked") (some []) none result.removed.isEmpty (some []) name
      ["The supplied catalog names, schema visibility, ownership, protected objects and complete deletion dependencies describe this database. Event triggers, concurrent catalog changes and execution locks are external."]
      (extraFields := (if result.removed.isEmpty then [] else [("catalogUnchanged", toJson false)]) ++
                       [("resolvedObjectAddresses",toJson result.targets),("removedAddresses",toJson result.removed),
                       ("outputObjectDropState",toJson result.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportRoutineRemoval (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.RoutineRemoval) (fuel : Nat) : IO AssuranceReply := do
  let name := some RoutineDropContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"routine_drop.parameters","DROP has no parameter slots"⟩) (profileName := name)
  let state ← match RoutineDropContract.decode source with
    | .ok s => pure s
    | .error err => return ← report level bad none (some ⟨"routine_drop.catalog",err⟩) (profileName := name)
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
    (source : String) (cmd : Advanced.DropRoutine) (fuel : Nat) (params := false) : IO AssuranceReply := do
  match RoutineDropContract.decode source with
  | .ok none => pure ()
  | _ => return ← reportRoutineRemoval level source params cmd.asRemoval fuel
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportProcedureCall (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
    (params : SelectContract.ParameterEnv) (source : String) (cmd : Advanced.ProcedureCall) (fuel : Nat) : IO AssuranceReply := do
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def catalogObjectProfile : Advanced.CatalogObjectCommand → String
  | .comment .. => CommentContract.profileName
  | .extensionMember .. => ExtensionContract.profileName

private def reportSchemaMove (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.SchemaMove) (fuel : Nat) : IO AssuranceReply := do
  let name := some SchemaMoveContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"schema_move.parameters","Schema relocation has no parameter slots"⟩) (profileName := name)
  let snapshot ← match SchemaMoveContract.decode source with
    | .ok x => pure x
    | .error e => return ← report level bad none (some ⟨"schema_move.catalog",e⟩) (profileName := name)
  match SchemaMoveContract.check snapshot cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none
      (c.after == SchemaMoveContract.project c.before) (some []) name
      ["The supplied rows enumerate candidates for each closed name, encoding-compatible collations, type satellites, extension members, ordinary namespace dependencies and effective privileges. Catalogs, extension control files and object access hooks stay stable."]
      (extraFields := [("address",toJson c.target.address),("outputNamespaces",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportCatalogObject (level : Assurance.Level) (source : String) (path : Option String)
    (params : Bool) (cmd : Advanced.CatalogObjectCommand) (fuel : Nat) : IO AssuranceReply := do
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
  match CatalogObjectContract.check inventory cmd fuel with
  | .ok c =>
    let projection := CatalogObjectContract.project c.before
    let fields := match cmd with
      | .comment .. =>
        let shared := ["pg_database","pg_tablespace","pg_authid","pg_subscription"].contains c.address.catalog
        [("commentAddress",toJson c.address),("commentCatalog",toJson (if shared then "pg_shdescription" else "pg_description")),
          ("outputDescriptions",toJson c.after.descriptions)]
      | .extensionMember .. => [("memberAddress",toJson c.address),("outputMembership",toJson c.after.membership)]
    report level (if level == .declarative then "valid" else "checked") (some []) none (projection == c.after) (some []) name
      ["The supplied catalog includes all candidates for the registered names, encoding-compatible collations, typed object signatures, members of each registered parent, and effective ownership. The successor projects descriptions or extension dependencies and initial ACLs for registered objects."]
      (extraFields := fields)
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportSecurityLabel (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.SecurityLabel) (fuel : Nat) : IO AssuranceReply := do
  let name := some SecurityLabelContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"security_label.parameters","Security labels have no parameter slots"⟩) (profileName := name)
  let state ← match SecurityLabelContract.decode source with
    | .ok x => pure x
    | .error e => return ← report level bad none (some ⟨"security_label.catalog",e⟩) (profileName := name)
  match SecurityLabelContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.after == c.inventory.labels) (some []) name
      ["The backend provider registry and accessible catalog objects are supplied. Positive label writes use the pinned PostgreSQL dummy provider policy and the effective ownership of the addressed object."]
      (extraFields := [("labelAddress",toJson c.address),("outputSecurityLabels",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportRelationSettings (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.AlterRelationSettings) (fuel : Nat) : IO AssuranceReply := do
  let name := some RelationSettingsContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"relation_settings.parameters","Relation settings have no parameter slots"⟩) (profileName := name)
  let state ← match RelationSettingsContract.decode source with
    | .ok x => pure x
    | .error e => return ← report level bad none (some ⟨"relation_settings.catalog",e⟩) (profileName := name)
  match RelationSettingsContract.check state cmd fuel with
  | .ok c =>
    let extra := if c.before.sequenceLinks.isSome then
      ["The supplied sequenceLinks exhaust automatic and identity sequence ownership edges for the registered tables. A table persistence rewrite updates these sequences and the registered plain indexes."]
      else []
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.after == c.before) (some []) name
      (["The supplied catalog identifies owners, loaded compression support, physical columns, trigger and rule modes, indexes and persistence dependencies. The successor projects settings on registered relations. File rewrites and concurrent operations are external."] ++ extra)
      (extraFields := [("outputRelationSettings",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportRename (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.RenameCommand) (fuel : Nat) : IO AssuranceReply := do
  let name := some RenameContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"rename.parameters","Rename commands have no parameter slots"⟩) (profileName := name)
  let state ← match RenameContract.decode source with
    | .ok x => pure x
    | .error e => return ← report level bad none (some ⟨"rename.catalog",e⟩) (profileName := name)
  match RenameContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.after == (RenameContract.project c.before)) (some []) name
      ["The closed catalog records visible objects, effective privileges and relation dependencies. The successor projects object and member names by PostgreSQL address. Concurrent catalog changes and hooks are external."]
      (extraFields := [("outputRenameCatalog",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportObjectOwner (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.AlterOwner) (fuel : Nat) : IO AssuranceReply := do
  let name := some ObjectOwnerContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"object_owner.parameters","Ownership transfers have no parameter slots"⟩) (profileName := name)
  let state ← match ObjectOwnerContract.decode source with
    | .ok x => pure x
    | .error e => return ← report level bad none (some ⟨"object_owner.catalog",e⟩) (profileName := name)
  match ObjectOwnerContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.after == c.before.objects) (some []) name
      ["The role and object inventories cover visible overloads, type identities, effective privileges and ACL grants. The catalog transition records implicit array owners for supported base types and domains."]
      (extraFields := [("outputObjectOwners",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportHandler (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.HandlerDDL) (fuel : Nat) : IO AssuranceReply := do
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
      (extraFields := [("outputHandlerState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportTextSearch (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.TextSearchEdit) (fuel : Nat) : IO AssuranceReply := do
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportRule (level : Assurance.Level) (catalog : Advanced.Catalog) (source : String)
    (params : Bool) (cmd : RuleContract.Definition) (fuel : Nat) : IO AssuranceReply := do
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportTrigger (level : Assurance.Level) (catalog : Advanced.Catalog) (source : String)
    (params : Bool) (cmd : Advanced.TriggerDefinition) (fuel : Nat) : IO AssuranceReply := do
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportCopy (level : Assurance.Level) (catalog : Advanced.Catalog) (source : String)
    (params : Bool) (cmd : Advanced.CopyCommand) (fuel : Nat) : IO AssuranceReply := do
  let name := some CopyContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"copy.parameters","COPY has no external parameter slots"⟩) (profileName := name)
  let parsed := do return (← Advanced.decodeCollationEnvJson source, ← CopyContract.decode source)
  let (collations,state) ← match parsed with
    | .ok x => pure x
    | .error msg => return ← report level bad none (some ⟨"copy.catalog",msg⟩) (profileName := name)
  match CopyContract.check (SelectContract.Profile.basicV37.withCollations collations) catalog state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none true (some []) name
      ["Registered ordinary tables with complete column privileges and generated-column metadata. Query inputs require access to their underlying relations. Transfer data, external I/O, execution-time constraints and triggers are external."]
      (extraFields := [("copyColumns",toJson (c.columns.map contractColumnJson)), ("copyOptions",toJson c.format)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportStatistics (level : Assurance.Level) (profile : SelectContract.Profile) (tables : Advanced.Catalog)
    (source : String) (params : Bool) (cmd : Advanced.StatisticsDDL) (fuel : Nat) : IO AssuranceReply := do
  let name := some StatisticsContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"statistics.parameters","Statistics definitions have no parameter slots"⟩) (profileName := name)
  let parsed := do return (← PrivilegeContract.decode source, ← StatisticsContract.decode source)
  let (roles,stats) ← match parsed with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"statistics.catalog",e⟩) (profileName := name)
  match StatisticsContract.check profile tables roles stats cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none false (some []) name
      ["Complete statistics inventory, ordinary user tables and direct ownership under the effective creation namespace and search path.",
       "User columns are supplied in physical order, with stock operators and types. ANALYZE samples and planner estimates depend on stored data."]
      (extraFields := [("outputStatisticsState",StatisticsContract.encode c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportPolicy (level : Assurance.Level) (profile : SelectContract.Profile) (tables : Advanced.Catalog)
    (source : String) (params : Bool) (cmd : Advanced.PolicyDDL) (fuel : Nat) : IO AssuranceReply := do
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportEventTrigger (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.EventTriggerDDL) (fuel : Nat) : IO AssuranceReply := do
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportReplication (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.ReplicationDDL) (fuel : Nat) : IO AssuranceReply := do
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportForeign (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.ForeignDDL) (fuel : Nat) : IO AssuranceReply := do
  let name := some ForeignContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"foreign.parameters","Foreign DDL has no parameters"⟩) (profileName := name)
  let state ← match ForeignContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"foreign.catalog",e⟩) (profileName := name)
  match ForeignContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after) (some []) name
      ["Complete foreign wrapper, server and user mapping inventory for the registered names, actual current and session roles, effective USAGE and direct ownership without inherited owner privileges.",
       "Standalone catalog DDL outside an extension script, with stable permissions and no event triggers. Options checked by an installed validator require its own semantics."]
      (extraFields := [("outputForeignState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def maintenanceSession (path : Option String) : IO (Except String TransactionContract.Environment) := do
  match path with
    | none => pure (.ok (default : TransactionContract.Environment))
    | some file => do
      try pure (TransactionContract.Environment.decode (← IO.FS.readFile file))
      catch e => pure (.error e.toString)

private def reportIndexMaintenance (level : Assurance.Level) (source : String) (path : Option String) (params : Bool)
    (cmd : Advanced.IndexMaintenance) (fuel : Nat) : IO AssuranceReply := do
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportSystemConfig (level : Assurance.Level) (source : String) (params : Bool)
    (path : Option String) (cmd : Advanced.SystemConfig) (fuel : Nat) : IO AssuranceReply := do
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)


private def reportMaintenance (level : Assurance.Level) (source : String) (path : Option String) (params : Bool)
    (cmd : Advanced.Maintenance) (fuel : Nat) : IO AssuranceReply := do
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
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
    (registered : Option (Except SelectContract.Failure LanguageRoutineContract.ProcRow) := none) : IO AssuranceReply := do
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportLibraryLoad (level : Assurance.Level) (source : String) (params : Bool) (filename : String) (fuel : Nat) : IO AssuranceReply := do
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportRoutineProperties (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.AlterRoutineProperties) (fuel : Nat) : IO AssuranceReply := do
  let name := some RoutinePropertyContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"routine_property.parameters","Routine property commands have no parameter slots"⟩) (profileName := name)
  let parsed := do return (← AlterObjectContract.decode source, ← RoutinePropertyContract.decode source)
  let (objects,attrs) ← match parsed with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"routine_property.state",e⟩) (profileName := name)
  match RoutinePropertyContract.check objects attrs cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after)
      (some []) name ["The object inventory covers input-only routine identities, effective namespace lookup and ownership. Routine attributes include stored binary32 estimates. Support functions, pinning, stock PostgreSQL 16 setting definitions and supplied effective values reflect this session. Decimal conversion uses binary64 and round-to-nearest, ties-to-even. Hooks, concurrent changes and commit are external."]
      (extraFields := [("outputRoutinePropertyState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportAlterObject (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.AlterObject) (fuel : Nat) : IO AssuranceReply := do
  let name := some AlterObjectContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"alter_object.parameters","ALTER object commands have no parameter slots"⟩) (profileName := name)
  let state ← match AlterObjectContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"alter_object.state",e⟩) (profileName := name)
  match AlterObjectContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after)
      (some []) name ["The inventory covers reachable user-object identities, search-path shadowing, same-name destination objects, installed extensions, auto-extension dependencies and effective session privileges. Registered routines have input-only signatures, and namespaces are ordinary permanent schemas.",
        "Tables have their row types, implicit arrays, indexes, owned sequences, attached constraints and triggers registered. Objects are ordinary permanent objects without partitions, external name collisions or concurrent changes. Hooks, locks and commit are external."]
      (extraFields := [("outputAlterObjectState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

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
    (cmd : Advanced.ExtendedPrivileges) (fuel : Nat) : IO AssuranceReply := do
  let name := some ExtendedPrivilegeContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"extended_privilege.parameters","Object privileges have no parameter slots"⟩) (profileName := name)
  let env := do return (← ExtendedPrivilegeContract.decode source, ← RoutineDropContract.decode source)
  let .ok (st,cat) := env | return ← report level bad none (some ⟨"extended_privilege.catalog","Invalid routine, role, parameter or ACL inventory"⟩) (profileName := name)
  match ExtendedPrivilegeContract.check st cat cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after && c.catalog == c.afterCatalog) (some []) name
      ["Complete registered routine overloads and type names, pg_proc rows in expanded schemas, large-object addresses for registered OIDs, session roles, system and custom parameter names and ACLs. Direct owner grants include superusers acting as the owner. Output projects stored routine, large object and parameter ACLs. Locks, event triggers, concurrent changes and shared dependencies are external."]
      (extraFields := [("outputExtendedPrivilegeState",toJson c.after),("outputRoutineDropState",toJson c.afterCatalog)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportPrivileges (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.ObjectPrivileges) (fuel : Nat) : IO AssuranceReply := do
  let name := some PrivilegeContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"acl.parameters", "Object privileges have no parameters"⟩) (profileName := name)
  let state ← match PrivilegeContract.decode source with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"acl.state",e⟩) (profileName := name)
  match PrivilegeContract.check state cmd fuel with
  | .ok c =>
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after)
      (some []) name ["Complete expanded ACLs, names and identities for the requested objects under the supplied effective search path. Registered table and sequence names account for shadowing. Registered languages are trusted and registered types manage their own ACLs.",
        "Direct owner-issued grants on ordinary objects. Shared dependencies, event triggers, concurrent changes and commit are external."]
      (extraFields := [("outputPrivilegeState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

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

/-- A missing role catalog does not imply an empty role set. Keep the
ordinary transition checker authoritative whenever a catalog was supplied.
Only discharge facts independent of its omitted entries. -/
private def reportRoleWithPrerequisites (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.RoleDDL) (fuel : Nat) (supplied : Bool) : IO AssuranceReply := do
  let prior ← reportRole level source params cmd fuel
  unless supplied && !params && prior.exitCode == 3 do return prior
  let .ok diagnostic := prior.result.getObjVal? "diagnostic" | return prior
  unless (diagnostic.getObjValAs? String "code").toOption == some "role.catalog" do return prior
  let .ok before := Lean.Json.parse source | return prior
  let .ok fields := before.getObj? | return prior
  unless fields.contains "tables" && fields.toList.all (fun (key,_) =>
      ["tables","schemaState","rawModeVariables"].contains key) &&
      (fields.get? "rawModeVariables").all (· == .arr #[]) do return prior
  let .ok schema := SchemaContract.decodeEnvironment source | return prior
  let some cert := RoleContract.Prerequisites.check? ⟨schema,none⟩ cmd | return prior
  let name := some RoleContract.profileName
  let conditions := RoleContract.Prerequisites.conditions
  match cert.residual with
  | .unchanged =>
    report level (if level == .declarative then "valid" else "checked") (some []) none true
      (some []) name conditions (outputCatalog := some before)
  | .reject state =>
    report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql." ++ state, RoleContract.Prerequisites.detail state⟩)
      (profileName := name) (externalConditions := conditions)
  | _ => return {prior with result := prior.result.setObjVal! "staticContract" cert.report}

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
    (cmd : OperatorObjectContract.Cmd) (fuel : Nat) : IO AssuranceReply := do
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportOperatorFamilyDefinition (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.OperatorFamilyDefinition) (fuel : Nat) : IO AssuranceReply := do
  let name := some OperatorFamilyDefinitionContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"opfamily.parameters","Operator classes and families have no parameter slots"⟩) (profileName := name)
  let env := do return (← OperatorFamilyDefinitionContract.decode source, ← ConversionContract.decode source)
  let .ok (st,cat) := env | return ← report level bad none (some ⟨"opfamily.catalog","Invalid operator family or identity inventory"⟩) (profileName := name)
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
    if ((Lean.Json.parse source).toOption.bind (·.getObjVal? "operatorFamilyDefinitionState" |>.toOption)).isSome then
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
    (cmd : ForeignTableContract.Cmd) (fuel : Nat) : IO AssuranceReply := do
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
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
    (cmd : Advanced.SearchDefinition) (fuel : Nat) : IO AssuranceReply := do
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportStructuredType (level : Assurance.Level) (source : String) (params : Bool)
    (cmd : Advanced.StructuredTypeDDL) (fuel : Nat) : IO AssuranceReply := do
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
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
    | .ok none => return ← report level "unsupported" none (some ⟨"relation_alter.catalog","Supply the relation, schema and tablespace inventory"⟩) (profileName := name)
    | .error e => return ← report level bad none (some ⟨"relation_alter.catalog",e⟩) (profileName := name)
  match RelationAlterContract.check state cmd with
  | .ok c =>
    let extra := if (state.relationships.bind (·.environment)).isSome then
      ["The alteration environment supplies exact heap owners, complete roles and visible collations for closed names. The independent heaps have no unlisted dependencies. Stock scalar casts apply when asserted. The successor compares projected catalog fields. A physical rewrite may still occur."]
      else []
    report level (if level == .declarative then "valid" else "checked") (some []) none (state == c.after) (some []) name
      (["The relation inventory closes the requested names across the search path. Local catalog transitions use the supplied ownership, storage, dependency and row metadata. Locks, event triggers and concurrent changes are external."] ++ extra)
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
  let decoded := do return (← SchemaContract.decodeEnvironment source, ← RoleContract.decode? source, ← src.mapM TablespaceContract.decode)
  let (schema,roles,inventory) ← match decoded with
    | .ok data => pure data
    | .error e => return ← report level bad none (some ⟨"tablespace.catalog",e⟩) (profileName := name)
  match TablespaceContract.check schema roles inventory cmd fuel with
  | .ok c =>
    let raw := (Lean.Json.parse source).toOption.getD (Lean.Json.mkObj [])
    if c.before != c.after && ["privilegeState","defaultPrivilegeState"].any (fun key => (raw.getObjVal? key).isOk) then
      return ← report level "unsupported" none (some ⟨"tablespace.projection","Combined ACL registries require independent tablespace address and dependency updates"⟩) (profileName := name)
    let after := TablespaceContract.updatedRoles c.after c.ctx cmd
    let result := raw.setObjVal! "roleCatalog" (RoleContract.catalogJson after.roles)
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after)
      (some []) name ["PostgreSQL 16 standalone commands in a stable cluster, with complete tablespace/role inventories, physical occupancy and verified storage provisioning. Location effects, file ownership, locks, hooks and commit are external."]
      (some result) (extraFields := [("outputTablespaceState",toJson c.after)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportComment (level : Assurance.Level) (source : String) (path : Option String)
    (params : Bool) (cmd : Advanced.CommentOn) (fuel : Nat) : IO AssuranceReply := do
  let name := some CommentContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"comment.parameters","Object comments have no parameters"⟩) (profileName := name)
  let src ← path.mapM IO.FS.readFile
  let decoded := do return (← SchemaContract.decodeEnvironment source, ← RoleContract.decode? source, ← src.mapM CommentContract.decode)
  let (schema,roles,inventory) ← match decoded with
    | .ok data => pure data
    | .error e => return ← report level bad none (some ⟨"comment.catalog",e⟩) (profileName := name)
  match CommentContract.check schema roles inventory cmd fuel with
  | .ok c =>
    let store := c.address.map fun a => if CommentContract.classShared a.catalog then "pg_shdescription" else "pg_description"
    let warnings := if c.address.isSome then [] else ["database does not exist"]
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after) (some []) name
      ["Exact database and role context; complete catalog addresses for the named objects, including shadowing relations, live physical attributes and current comments. Effective search path, schema USAGE, ownership and role administration are stable."]
      (extraFields := [("commentAddress",toJson c.address),("commentCatalog",toJson store),("outputCommentState",toJson c.after),("warnings",toJson warnings)])
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportDefaultPrivileges (level : Assurance.Level) (source : String) (path : Option String)
    (params : Bool) (cmd : Advanced.DefaultPrivileges) (fuel : Nat) : IO AssuranceReply := do
  let name := some DefaultPrivilegeContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"default_privileges.parameters","Default privilege DDL has no parameters"⟩) (profileName := name)
  let seqSource ← path.mapM IO.FS.readFile
  let parsed := do return (← SchemaContract.decodeEnvironment source, ← RoleContract.decode? source,
    ← DefaultPrivilegeContract.readRegistry source, ← seqSource.mapM SequenceContract.readInventory)
  let (schema,roles,state,seqs) ← match parsed with
    | .ok data => pure data
    | .error e => return ← report level bad none (some ⟨"default_privileges.catalog",e⟩) (profileName := name)
  match DefaultPrivilegeContract.check schema roles state seqs cmd fuel with
  | .ok c =>
    let after := DefaultPrivilegeContract.withRoles c.session c.after
    let raw := (Lean.Json.parse source).toOption.getD (Lean.Json.mkObj [])
    let out := (raw.setObjVal! "defaultPrivilegeState" (toJson c.after)).setObjVal! "roleCatalog" (RoleContract.catalogJson after.roles)
    let extras := c.afterSequences.toList.map (fun inv => ("outputSequenceState",SequenceContract.inventoryJson inv))
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.before == c.after)
      (some []) name ["Complete pg_default_acl templates in the current database with owner-issued entries, effective role memberships and external object dependency clearance. Stable UTF-8 session, ordinary privileges, no event triggers or concurrent changes."]
      (some out) (extraFields := extras)
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportSequence (level : Assurance.Level) (tables : Advanced.Catalog) (source : String)
    (path : Option String) (params : Bool) (cmd : Advanced.SequenceDDL) (fuel : Nat) : IO AssuranceReply := do
  let name := some SequenceContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"sequence.parameters", "Sequence DDL has no parameters"⟩) (profileName := name)
  let stateSource ← path.mapM IO.FS.readFile
  let parsed := do return (← SchemaContract.decodeEnvironment source, ← RoleContract.decode? source,
    ← NominalContract.decode? source, ← stateSource.mapM SequenceContract.readInventory, ← DefaultPrivilegeContract.readRegistry source, ← PrivilegeContract.decode source)
  let (schema,roles,types,state,defaults,acl) ← match parsed with
    | .ok result => pure result
    | .error e => return ← report level bad none (some ⟨"sequence.catalog",e⟩) (profileName := name)
  match DefaultPrivilegeContract.checkSequence tables schema roles types state defaults acl cmd fuel with
  | .ok c =>
    let mut doc := (Lean.Json.parse source).toOption.getD (Lean.Json.mkObj [])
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
      (some []) name ["Ordinary sequences and standalone base-table columns. Temporary sequences use the supplied backend namespace and effective database TEMP privilege. The sequence snapshot gives effective schema ACLs, complete relation lookup for registered names, actual counters and ownership dependencies.",
        "Autocommit success without concurrent changes, extension scripts, event triggers, recovery or storage failures. Session-local nextval caches and WAL records are outside the projection."]
      (some doc) (extraFields := [("outputSequenceState",SequenceContract.inventoryJson c.output.sequences)] ++
        c.installedAcl.toList.map fun acl => ("outputPrivilegeState",toJson acl))
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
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
      return (c.output,c.output == c.before)

private def reportEnum (level : Assurance.Level) (schemaSource : String) (parametersPresent : Bool)
    (cmd : Advanced.EnumDDL) (fuel : Nat) : IO AssuranceReply := do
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportCreateSchema (level : Assurance.Level) (source : String) (cmd : Advanced.CreateSchema)
    (fuel : Nat) : IO AssuranceReply := do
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportSchemaElements (level : Assurance.Level) (source : String) (h : Advanced.CreateSchema)
    (elements : List Advanced.SchemaElement) (fuel : Nat) : IO AssuranceReply := do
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
  | .error (.unsupported d) => return ← report level "unsupported" none (some d) (profileName := name)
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
    let st := (← ViewDefinitionContract.decode source).getD {}
    let ns := ViewDefinitionContract.namespaceFor (← DDLContract.SchemaCreate.decode source) tables (← ViewContract.decodeCatalog source) st
    return (st,ns,← Advanced.decodeCollationEnvJson source)
  let .ok (st,ns,colls) := input | return ← report level bad none (some ⟨"select_into.environment","Malformed SELECT INTO catalog"⟩) (profileName := name)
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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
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

private def reportMutationTargets (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
    (params : SelectContract.ParameterEnv) (tree : Advanced.MutationTree) (fuel : Nat) : IO AssuranceReply := do
  let name := some MutationTreeContract.profileName
  match MutationTreeContract.check profile catalog params tree fuel with
  | .ok c =>
    report level "valid" (some (c.output.map contractColumnJson)) none true
      (some (c.output.map (fun col => col.collation.map CollationId.label))) name
      ["The catalog contains all visible writable base tables. Inheritance expansion, cursor state, privileges, row constraints and execution are external."]
  | .error (.invalid d) => report level "invalid" none (some d) (profileName := name)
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

private def reportSessionGuc (level : Assurance.Level) (s : SessionGucContract.State)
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
      ["The supplied session registry, effective role memberships, settings, reset values and outermost transaction images match this backend. The session runs outside security-definer, parallel and subtransaction contexts."]
      (extraFields := [("outputSessionSettings", toJson c.output.state), ("commandTag", toJson c.output.tag),
        ("resultRows", toJson c.output.rows), ("warnings", toJson c.output.warnings)])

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
    let output := (ddlCatalogJson c.outputTables source).setObjVal! "tableNamespace" (toJson c.after)
    report level (if level == .declarative then "valid" else "checked") (some []) none (setup == c.after) (some []) name
      ["Complete relation and type names in the registered namespaces, effective creation privilege, ordinary permanent tables and default B-tree operator classes.",
       "Storage, tablespace defaults, event triggers, extensions and concurrent DDL are external."] (some output)
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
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
      ["The supplied catalog, source rows, privileges, physical defaults and session temporary schema describe this session. The successor precedes transaction-end ON COMMIT actions."] (extraFields := fields)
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
      ["The prepared registry, source rows, privileges, current temporary namespace and effective physical defaults describe this session. The successor is observed before transaction-end ON COMMIT actions."] (extraFields := fields)
  | .error (.invalid d) => report level bad none (some d) (profileName := name)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := name)

private def reportExplainedQuery (level : Assurance.Level) (output : List ExplainContract.PlanColumn) :
    IO AssuranceReply := do
  let columns := output.map fun col =>
    Lean.Json.mkObj [("name", toJson col.name), ("type", toJson col.type.name), ("nullable", toJson col.nullable)]
  report level (if level == .declarative then "valid" else "checked") (some columns) none true
    (some (output.map (fun col => col.type.collation.map CollationId.label))) (some ExplainContract.profileName)
    ["Plans depend on the server, statistics and settings. ANALYZE executes the child query. Privileges, locks, expression effects and runtime errors are external."]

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
      ["The planning environment and supplied catalogs describe this session. ANALYZE can execute the child and change table rows. The materialization successor describes a covered table or materialized view created by that execution."]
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
    | .error (.unsupported d) => d.code == "cast_type"
    | _ => false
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
    if d.code == "cast_type" && site.isNone && profile == .basicV37 && catalog.isEmpty &&
        transactionPath.isNone && registered.isNone && fuel == 1024 then
      if let .ok ctx := caller then
        if ctx.registry.isNone && ctx.enumInvocation.isNone then
          if let some ts := ctx.routineInvocationTypes then
            if let some _ := RoutineContract.InformationSQL.textCall? definition ts then
              return ← report level good (some []) none false (some []) statementProfile
                (rowConditions ++ ["Only the selected input vector is checked. Explicit pg_catalog.text casts and overloaded operators use stock implementations and compatible collations. Value conversion and display settings remain external."])
                (extraFields := [("stage",toJson "sql-body"),("sqlBodyResultTypes",toJson ["text"])] ++ outputFields)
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
            if let some c := PLpgSQL.SessionCommand.checkView? profile definition boundSource fuel then
              return ← report level good (some []) none false (some []) statementProfile
                (assumptions ++ rowConditions)
                (extraFields := [("dynamicCommandBinding",toJson "temporary-view"),
                  ("temporaryViewName",toJson c.view.name),("viewColumnCount",toJson c.created.output.length)] ++ outputFields)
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


private def reportResolvedLocal (level : Assurance.Level) (out : PLpgSQL.ResolvedLocals.Result)
    (isInline : Bool) : IO AssuranceReply := do
  let profile := some (if isInline then PLpgSQL.profileName else RoutineContract.profileName)
  let fields := [("resolvedLocal",out.report isInline)]
  if let some issue := out.issue then
    return ← report level (if level == .declarative then "invalid" else "rejected") none (some issue)
      (profileName := profile) (externalConditions := PLpgSQL.ResolvedLocals.conditions) (extraFields := fields)
  report level (if level == .declarative then "valid" else "checked") (some []) none isInline (some [])
    profile PLpgSQL.ResolvedLocals.conditions (extraFields := fields)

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

private def reportSourceEntry (level : Assurance.Level) (r : Advanced.Routine)
    (schema : String) (reply : AssuranceReply) : IO AssuranceReply := do
  let .ok d := reply.result.getObjVal? "diagnostic" | return reply
  let .ok reason := d.getObjValAs? String "code" | return reply
  let good := if level == .declarative then "valid" else "checked"
  let bad := if level == .declarative then "invalid" else "rejected"
  let profile := some RoutineContract.profileName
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
    if let some cert := PLpgSQL.ResolvedLocals.invocation? schema r then
      return ← reportResolvedLocal level cert.result false
  if reason == "routine_polymorphic_invocation" then
    if let some contract := PLpgSQL.PolymorphicEntry.report? r schema then
      return {reply with result := reply.result.setObjVal! "staticContract" contract}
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

private def reportForeachEntry (level : Assurance.Level) (definition : Advanced.Routine)
    (schema : String) (reply : AssuranceReply) : IO AssuranceReply := do
    if let some w := PLpgSQL.ForeachEntry.certify definition then
      if let .ok doc := Lean.Json.parse schema then
        let code := (reply.result.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption
        if doc == Lean.Json.mkObj [("tables",.arr #[])] && reply.exitCode == 3 &&
            code == some "routine_plpgsql_arguments" then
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

/-- A body judgment can require relations that SPI resolves on first execution.
Preserve the direct assurance profile and report CREATE separately in scripts. -/
private def reportUnregisteredRoutine (script : Bool) (level : Assurance.Level) (profile : SelectContract.Profile)
    (catalog : Advanced.Catalog) (schema : String) (transaction : Option String) (hasParams : Bool)
    (definition : Advanced.Routine) (fuel : Nat) (supplied : Bool := false) : IO AssuranceReply := do
  let reply ← reportBuiltinRoutine level profile catalog schema transaction hasParams definition fuel
  unless definition.body matches .plpgsql _ do return reply
  let reply ← if supplied && catalog.isEmpty && transaction.isNone && !hasParams &&
      fuel == 1024 && profile == .basicV37 then
    reportForeachEntry level definition schema reply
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
  let body := reply.result.setObjVal! "stage" "plpgsql-body"
  let creation ← report level "unsupported" none (some PostgresScript.PLDefinition.missingCatalog)
    (profileName := some LanguageRoutineContract.profileName) (extraFields := [("stage","plpgsql-creation")])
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
  if options.transactionState.isSome && !(statement matches .transaction _ | .twoPhase _ | .maintenance _ | .indexMaintenance _ | .systemConfig _ | .doBlock _ | .doOptions _ | .routine _ | .routineDeclaration _ | .quotedRoutine .. | .atomicRoutine ..) then
    return optionError "--transaction-state requires a transaction, maintenance command, ALTER SYSTEM, DO block or routine"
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
    match ObjectDropContract.decode schemaSource with
    | .ok none => pure ()
    | _ => return ← reportObjectRemoval level schemaSource (!(options.parameterTypes.getD "").isEmpty) cmd fuel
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
        return ← reportRename level schemaSource (!params.isEmpty) cmd fuel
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
    | .cursor cmd => reportCursor level profile catalog params schemaSource source (options.parameterTypes.getD "") cmd fuel
    | .indexDefinition cmd => reportIndexDefinition level profile catalog schemaSource cmd fuel
    | .createIndex cmd => reportCreateIndex level profile catalog schemaSource cmd fuel
    | .objectRemoval cmd => reportObjectRemoval level schemaSource (!params.isEmpty) cmd fuel
    | .routineRemoval cmd => reportRoutineRemoval level schemaSource (!params.isEmpty) cmd fuel
    | .dropRoutine cmd => reportDropRoutine level profile catalog schemaSource cmd fuel (!params.isEmpty)
    | .procedureCall cmd => reportProcedureCall level profile catalog params schemaSource cmd fuel
    | .securityLabel cmd => reportSecurityLabel level schemaSource (!params.isEmpty) cmd fuel
    | .relationSettings cmd => reportRelationSettings level schemaSource (!params.isEmpty) cmd fuel
    | .schemaMove cmd => reportSchemaMove level schemaSource (!params.isEmpty) cmd fuel
    | .catalogObject cmd => reportCatalogObject level schemaSource options.commentState (!params.isEmpty) cmd fuel
    | .objectRename cmd => reportRename level schemaSource (!params.isEmpty) cmd fuel
    | .objectOwner cmd => reportObjectOwner level schemaSource (!params.isEmpty) cmd fuel
    | .handlerDDL cmd => reportHandler level schemaSource (!params.isEmpty) cmd fuel
    | .textSearch cmd => reportTextSearch level schemaSource (!params.isEmpty) cmd fuel
    | .rule cmd => reportRule level catalog schemaSource (!params.isEmpty) cmd fuel
    | .createTrigger cmd => reportTrigger level catalog schemaSource (!params.isEmpty) cmd fuel
    | .copyCommand cmd => reportCopy level catalog schemaSource (!params.isEmpty) cmd fuel
    | .callableDefinition cmd => reportCallableDefinition level schemaSource (!params.isEmpty) cmd fuel
    | .createCollation cmd => reportCreateCollation level schemaSource (!params.isEmpty) cmd fuel
    | .searchDefinition cmd => reportSearchDefinition level schemaSource (!params.isEmpty) cmd fuel
    | .structuredType cmd => reportStructuredType level schemaSource (!params.isEmpty) cmd fuel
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
    | .commentOn cmd => reportComment level schemaSource options.commentState (!params.isEmpty) cmd fuel
    | .defaultPrivileges cmd => reportDefaultPrivileges level schemaSource options.sequenceState (!params.isEmpty) cmd fuel
    | .sequenceDDL cmd => reportSequence level catalog schemaSource options.sequenceState (!params.isEmpty) cmd fuel
    | .databaseDDL cmd => reportDatabase level schemaSource (!params.isEmpty) cmd fuel
    | .statistics cmd => reportStatistics level profile catalog schemaSource (!params.isEmpty) cmd fuel
    | .rowPolicy cmd => reportPolicy level profile catalog schemaSource (!params.isEmpty) cmd fuel
    | .systemConfig cmd => reportSystemConfig level schemaSource (!params.isEmpty) options.transactionState cmd fuel
    | .eventTrigger cmd => reportEventTrigger level schemaSource (!params.isEmpty) cmd fuel
    | .replicationDDL cmd => reportReplication level schemaSource (!params.isEmpty) cmd fuel
    | .operatorObject cmd => reportOperatorObject level schemaSource (!params.isEmpty) cmd fuel
    | .writtenOpFamily cmd => reportOperatorFamilyDefinition level schemaSource (!params.isEmpty) cmd fuel
    | .opFamily cmd => reportOpFamily level schemaSource (!params.isEmpty) cmd fuel
    | .foreignTable cmd => reportForeignTable level schemaSource (!params.isEmpty) cmd fuel
    | .foreignDDL cmd => reportForeign level schemaSource (!params.isEmpty) cmd fuel
    | .indexMaintenance cmd => reportIndexMaintenance level schemaSource options.transactionState (!params.isEmpty) cmd fuel
    | .maintenance cmd => reportMaintenance level schemaSource options.transactionState (!params.isEmpty) cmd fuel
    | .refreshCollation ref => reportCollationVersion level schemaSource (!params.isEmpty) ref fuel
    | .routineDeclaration r | .quotedRoutine r _ => reportLanguageRoutine level schemaSource (!params.isEmpty) catalog options.transactionState (.inl r) fuel
    | .doOptions opts => reportLanguageRoutine level schemaSource (!params.isEmpty) catalog options.transactionState (.inr opts) fuel
    | .loadLibrary f => reportLibraryLoad level schemaSource (!params.isEmpty) f fuel
    | .routineProperties cmd => reportRoutineProperties level schemaSource (!params.isEmpty) cmd fuel
    | .alterObject cmd => reportAlterObject level schemaSource (!params.isEmpty) cmd fuel
    | .ownedCommand cmd => reportOwnership level schemaSource (!params.isEmpty) cmd fuel
    | .extendedPrivileges cmd => reportExtendedPrivileges level schemaSource (!params.isEmpty) cmd fuel
    | .objectPrivileges cmd => reportPrivileges level schemaSource (!params.isEmpty) cmd fuel
    | .roleDDL cmd => reportRoleWithPrerequisites level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .enumDDL cmd => reportEnum level schemaSource (!params.isEmpty) cmd fuel
    | .schemaElements h es => reportSchemaElements level schemaSource h es fuel
    | .createSchema cmd => reportCreateSchema level schemaSource cmd fuel
    | .view cmd => reportView level profile catalog schemaSource cmd fuel
    | .createAssertion a => reportAssertion level a
    | .guc cmd => reportGuc level cmd options.gucState params fuel
    | .twoPhase cmd => reportTwoPhase level cmd schemaSource options.transactionState fuel
    | .transaction cmd => reportTransaction level cmd options.transactionState fuel
    | .atomicRoutine d steps => reportAtomic level profile catalog schemaSource options.transactionState (!params.isEmpty) d steps fuel
    | .routine definition => reportUnregisteredRoutine options.postgresTyped level profile catalog schemaSource options.transactionState (!params.isEmpty) definition fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .doBlock body =>
      let caller ← plCaller schemaSource options.transactionState
      let checked : Except SelectContract.Failure Bool := do
        let ctx ← caller
        let _ ← PLpgSQL.check profile fuel body catalog ctx
        return plCatalogStable ctx body
      if let .error (.unsupported issue) := checked then
        if let .ok ctx := caller then
          if (schemaInput.isSome || options.schemaFile.isSome) && options.transactionState.isNone &&
              params.isEmpty && catalog.isEmpty && profile == .basicV37 && fuel == 1024 then
            if issue.code == "plpgsql_local_type" then
              if let some cert := PLpgSQL.ResolvedLocals.inline? schemaSource body then
                return ← reportResolvedLocal level cert.result true
            if let some answer ← reportLocaleBody level issue body schemaSource then return answer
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
      match MutationContract.check profile catalog params statement fuel with
      | .ok certificate =>
        report level "valid" (some (certificate.output.map contractColumnJson)) none true
          (some (certificate.output.map (fun column => column.collation.map CollationId.label))) statementProfile
          ["Catalog mutations target writable base tables without rewrite rules, identity or generated columns. Declared unique keys used as arbiters denote valid immediate, unconditional unique indexes.",
           "Constraints on stored rows, privileges, triggers and execution are external."]
      | .error (.invalid d) => report level "invalid" none (some d) (profileName := statementProfile)
      | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := statementProfile)
      | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := statementProfile)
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
      reportCursor level (SelectContract.Profile.basicV37.withCollations collations) catalog exact schemaSource source (options.parameterTypes.getD "") cmd fuel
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
      reportUnregisteredRoutine options.postgresTyped level profile catalog schemaSource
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
            if (schemaInput.isSome || options.schemaFile.isSome) && options.transactionState.isNone &&
                params.isEmpty && catalog.isEmpty && SelectContract.Profile.basicV37.withCollations coll == .basicV37 && fuel == 1024 then
              if issue.code == "plpgsql_local_type" then
                if let some cert := PLpgSQL.ResolvedLocals.inline? schemaSource body then
                  return ← reportResolvedLocal level cert.result true
              if let some answer ← reportLocaleBody level issue body schemaSource then return answer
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
      reportCreateIndex level (SelectContract.Profile.basicV37.withCollations collations) catalog schemaSource cmd fuel
    | .objectRemoval cmd => reportObjectRemoval level schemaSource (!(options.parameterTypes.getD "").isEmpty) cmd fuel
    | .routineRemoval cmd => reportRoutineRemoval level schemaSource (!(options.parameterTypes.getD "").isEmpty) cmd fuel
    | .prepared command =>
      let profile ← match SelectContract.decodeProfileJson schemaSource with
        | .error msg => return ← report level "rejected" none (some ⟨"environment.collations.decode",msg⟩) (profileName := statementProfile)
        | .ok p => pure p
      reportPrepared level profile catalog options.preparedState source command (!(options.parameterTypes.getD "").isEmpty) fuel
    | .dropRoutine cmd =>
      let collations ← match Advanced.decodeCollationEnvJson schemaSource with
        | .ok cs => pure cs
        | .error msg => return ← report level "rejected" none (some ⟨"environment.collations.decode", msg⟩) (profileName := statementProfile)
      reportDropRoutine level (SelectContract.Profile.basicV37.withCollations collations) catalog schemaSource cmd fuel (!(options.parameterTypes.getD "").isEmpty)
    | .procedureCall cmd =>
      let collations ← match Advanced.decodeCollationEnvJson schemaSource with
        | .ok cs => pure cs
        | .error msg => return ← report level "rejected" none (some ⟨"environment.collations.decode", msg⟩) (profileName := statementProfile)
      let exact ← match Assurance.parseContractParameterTypes (options.parameterTypes.getD "") with
        | .ok ps => pure ps
        | .error msg => return ← report level "rejected" none (some ⟨"environment.parameters", msg⟩) (profileName := statementProfile)
      reportProcedureCall level (SelectContract.Profile.basicV37.withCollations collations) catalog exact schemaSource cmd fuel
    | .securityLabel cmd => reportSecurityLabel level schemaSource (!params.isEmpty) cmd fuel
    | .relationSettings cmd => reportRelationSettings level schemaSource (!params.isEmpty) cmd fuel
    | .schemaMove cmd => reportSchemaMove level schemaSource (!params.isEmpty) cmd fuel
    | .catalogObject cmd => reportCatalogObject level schemaSource options.commentState (!params.isEmpty) cmd fuel
    | .objectRename cmd => reportRename level schemaSource (!params.isEmpty) cmd fuel
    | .objectOwner cmd => reportObjectOwner level schemaSource (!params.isEmpty) cmd fuel
    | .handlerDDL cmd => reportHandler level schemaSource (!params.isEmpty) cmd fuel
    | .textSearch cmd => reportTextSearch level schemaSource (!params.isEmpty) cmd fuel
    | .rule cmd => reportRule level catalog schemaSource (!params.isEmpty) cmd fuel
    | .createTrigger cmd => reportTrigger level catalog schemaSource (!params.isEmpty) cmd fuel
    | .copyCommand cmd => reportCopy level catalog schemaSource (!params.isEmpty) cmd fuel
    | .callableDefinition cmd => reportCallableDefinition level schemaSource (!params.isEmpty) cmd fuel
    | .createCollation cmd => reportCreateCollation level schemaSource (!params.isEmpty) cmd fuel
    | .searchDefinition cmd => reportSearchDefinition level schemaSource (!params.isEmpty) cmd fuel
    | .structuredType cmd => reportStructuredType level schemaSource (!params.isEmpty) cmd fuel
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
    | .commentOn cmd => reportComment level schemaSource options.commentState (!params.isEmpty) cmd fuel
    | .defaultPrivileges cmd => reportDefaultPrivileges level schemaSource options.sequenceState (!params.isEmpty) cmd fuel
    | .sequenceDDL cmd => reportSequence level catalog schemaSource options.sequenceState (!params.isEmpty) cmd fuel
    | .databaseDDL cmd => reportDatabase level schemaSource (!params.isEmpty) cmd fuel
    | .statistics cmd =>
      match Advanced.decodeCollationEnvJson schemaSource with
      | .ok collations => reportStatistics level (SelectContract.Profile.basicV37.withCollations collations) catalog schemaSource (!params.isEmpty) cmd fuel
      | .error err => report level "rejected" none (some ⟨"environment.collations.decode",err⟩) (profileName := statementProfile)
    | .rowPolicy cmd =>
      match Advanced.decodeCollationEnvJson schemaSource with
      | .ok collations => reportPolicy level (SelectContract.Profile.basicV37.withCollations collations) catalog schemaSource (!params.isEmpty) cmd fuel
      | .error err => report level "rejected" none (some ⟨"environment.collations.decode",err⟩) (profileName := statementProfile)
    | .systemConfig cmd => reportSystemConfig level schemaSource (!params.isEmpty) options.transactionState cmd fuel
    | .eventTrigger cmd => reportEventTrigger level schemaSource (!params.isEmpty) cmd fuel
    | .replicationDDL cmd => reportReplication level schemaSource (!params.isEmpty) cmd fuel
    | .operatorObject cmd => reportOperatorObject level schemaSource (!params.isEmpty) cmd fuel
    | .writtenOpFamily cmd => reportOperatorFamilyDefinition level schemaSource (!params.isEmpty) cmd fuel
    | .opFamily cmd => reportOpFamily level schemaSource (!params.isEmpty) cmd fuel
    | .foreignTable cmd => reportForeignTable level schemaSource (!params.isEmpty) cmd fuel
    | .foreignDDL cmd => reportForeign level schemaSource (!params.isEmpty) cmd fuel
    | .indexMaintenance cmd => reportIndexMaintenance level schemaSource options.transactionState (!params.isEmpty) cmd fuel
    | .maintenance cmd => reportMaintenance level schemaSource options.transactionState (!params.isEmpty) cmd fuel
    | .refreshCollation ref => reportCollationVersion level schemaSource (!params.isEmpty) ref fuel
    | .routineDeclaration r | .quotedRoutine r _ => reportLanguageRoutine level schemaSource (!params.isEmpty) catalog options.transactionState (.inl r) fuel
    | .doOptions opts => reportLanguageRoutine level schemaSource (!params.isEmpty) catalog options.transactionState (.inr opts) fuel
    | .loadLibrary f => reportLibraryLoad level schemaSource (!params.isEmpty) f fuel
    | .routineProperties cmd => reportRoutineProperties level schemaSource (!params.isEmpty) cmd fuel
    | .alterObject cmd => reportAlterObject level schemaSource (!params.isEmpty) cmd fuel
    | .ownedCommand cmd => reportOwnership level schemaSource (!params.isEmpty) cmd fuel
    | .extendedPrivileges cmd => reportExtendedPrivileges level schemaSource (!params.isEmpty) cmd fuel
    | .objectPrivileges cmd => reportPrivileges level schemaSource (!params.isEmpty) cmd fuel
    | .roleDDL cmd => reportRoleWithPrerequisites level schemaSource (!params.isEmpty) cmd fuel (schemaInput.isSome || options.schemaFile.isSome)
    | .enumDDL cmd => reportEnum level schemaSource (!params.isEmpty) cmd fuel
    | .schemaElements h es => reportSchemaElements level schemaSource h es fuel
    | .createSchema cmd => reportCreateSchema level schemaSource cmd fuel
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
      if (schemaInput.isSome || options.schemaFile.isSome) && collatedLogical query then
        if let .ok exact := Assurance.parseContractParameterTypes (options.parameterTypes.getD "") then
          if let .ok p := SelectContract.decodeProfileJson schemaSource then
            match Assurance.checkContract p catalog exact query fuel with
            | .valid cert =>
              return ← report level "checked" (some (cert.output.map contractColumnJson)) none true
                (some (cert.output.map fun c => c.collation.map CollationId.label))
                (some SelectContract.Profile.basicV37.name)
            | .invalid diag =>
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

private def withAssumptions (reply : AssuranceReply) (conditions : List String) : AssuranceReply :=
  let existing := (reply.result.getObjVal? "externalConditions" >>= Lean.Json.getArr?).toOption.getD #[]
  {reply with result := reply.result.setObjVal! "externalConditions" (.arr (existing ++ conditions.toArray.map toJson))}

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

/-- Resolve a missing registration without replacing an invocation judgment.
A script checks CREATE first. Direct assurance still checks the body first
and preserves the original exit code, even when registration succeeds. -/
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
            return {reply with result := if script then reply.result.setObjVal! "bodyAssurance" detail else detail}
        let some fact := (PLpgSQL.BodyDefect.report? r <|> PLpgSQL.BodyTransfer.report? r <|>
          PLpgSQL.BodyDynamic.report? r <|> PLpgSQL.BodyEffects.report? r) | return reply
        let detail := body.setObjVal! "independentBody" (PLpgSQL.BodyDefect.withConditions fact)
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
  let conditions := ["A fresh PostgreSQL 16.15 database with the default search path, an empty public schema, stock catalogs, and no session objects or loaded extensions beyond plpgsql."]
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
    | .cast (.literal (.text _)) target =>
      stockInputCast target || SelectContract.recordTarget target || match target.name with
      | .date | .time | .timeTZ | .timestamp | .timestampTZ | .interval | .intervalRange _
      | .array .text | .declaredArray .text .. => true
      | .named _ n => ["tstzrange","timestamptz","timetz","tsquery"].contains n
      | _ => false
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
    | .cast arg target => stockInputCast target || SelectContract.recordTarget target || exactInputTarget fuel arg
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
    {s : Advanced.Statement} (prepared : InitialCatalog.PreparedQueries.Certificate s) : IO AssuranceReply := do
  let profile := some InitialCatalog.PreparedQueries.profileName
  let assumptions := conditions ++ [
    "Parse and Describe with initially unspecified parameter types and bootstrap access to stock catalogs. Function effects, row values and execution are external."]
  match prepared.result with
  | .error err =>
    report level (if level == .declarative then "invalid" else "rejected") none
      (some ⟨"postgresql." ++ err.code, err.detail⟩)
      (profileName := profile) (externalConditions := assumptions)
  | .ok desc =>
    let cols := desc.row.map (·.column)
    let types := desc.row.map fun f => match f.domain with
      | some d => "information_schema." ++ d
      | none => contractSqlTypeName f.column.type.base
    report level (if level == .declarative then "valid" else "checked")
      (some (cols.map contractColumnJson)) none true
      (some (cols.map (fun c => c.collation.map CollationId.label))) profile assumptions
      (extraFields := [("inferredParameterTypes",toJson (desc.parameters.map contractSqlTypeName)),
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
  let conditions := ["A fresh PostgreSQL 16.15 database with the default search path, an empty public schema, stock catalogs, and no session objects or loaded extensions beyond plpgsql."]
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
  if reply.exitCode != 3 then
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
        (some []) (some RoleContract.profileName) InitialCatalog.RoleRegistration.conditions
        (extraFields := [("catalogUnchanged",toJson false),("outputRoleRegistration",cert.report)])
    unless InitialCatalog.useRoleCatalog cmd || InitialCatalog.RoleRegistration.missing cmd do return reply
    let checked ← reportRole level (InitialCatalog.roleSourceFor cmd) false cmd 1024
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

/-- Give the existing independent contracts first refusal. The coarse
expanded checker may reject supported correlation, or approximate a result
type. Replace its answer only if the original declarative judgment deferred
the same query and the stock scope analysis produces complete evidence. -/
private def statementReport (options : Options) (level : Assurance.Level) (source : String)
    (statement : Advanced.Statement) (schemaInput : Option String := none)
    (reduction : Option PostgresGrammar.ReductionErrors.Failure := PostgresScript.reductionError? source) : IO AssuranceReply := do
  -- Read one schema snapshot for both the existing checker and the
  -- table-independent literal and local-value refinements.
  let closed := level != .syntax && reduction.isNone &&
    (statement matches .routine _ | .doBlock _) && options.parameterTypes.isNone &&
    options.transactionState.isNone && options.maxDepth.isNone && options.sequenceState.isNone &&
    options.tablespaceState.isNone && options.commentState.isNone && options.gucState.isNone &&
    options.preparedState.isNone
  let supplied := level != .syntax && reduction.isNone &&
    ((statement matches .query _) || SuppliedUtility.relevant statement ||
      DefinitionPrerequisites.relevant statement ||
      SuppliedCatalogChecks.relevant statement) &&
    (schemaInput.isSome || options.schemaFile.isSome) && options.parameterTypes.isNone &&
    options.transactionState.isNone && options.maxDepth.isNone && options.sequenceState.isNone &&
    options.tablespaceState.isNone && options.commentState.isNone && options.gucState.isNone &&
    options.preparedState.isNone
  let schemaInput ← if (closed || supplied) && schemaInput.isNone then options.schemaFile.mapM IO.FS.readFile
    else pure schemaInput
  let reply ← initialStatementReport options level source statement schemaInput reduction
  if supplied then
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
    if reply.exitCode == 3 && DefinitionPrerequisites.relevant statement then
      if let some schema := schemaInput then
        let prior := (reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?).toOption
        if prior.any (fun c => ["base_type.coverage","callable_definition.coverage"].contains c) then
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
    if let .query q := statement then
      if let some schema := schemaInput then
        let profile := (reply.result.getObjVal? "profile" >>= Lean.Json.getStr?).toOption
        let expanded := level == .executable && profile == some "sqlean-expanded-v0"
        if reply.exitCode == 3 || expanded then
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
    unless PLpgSQL.LocalValue.tablesOnly (schemaInput.getD "{\"tables\":[]}") do return reply
    let .ok reason := reply.result.getObjVal? "diagnostic" >>= (·.getObjVal? "code") >>= Lean.Json.getStr?
      | return reply
    let bad := if level == .declarative then "invalid" else "rejected"
    if let .routine r := statement then
      if reason == "routine_return" then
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
  let conditions := ["A fresh PostgreSQL 16.15 database with the default search path, an empty public schema, stock catalogs, and no session objects or loaded extensions beyond plpgsql."] ++ InitialCatalog.QueryScopes.conditions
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

private def runAssurance (options : Options) (level : Assurance.Level) (source : String) : IO UInt32 := do
  let statement ← IO.ofExcept ((Advanced.parse source).mapError fun e => s!"parse error: {e}")
  let reply ← statementReport options level source statement
  if reply.exitCode == 2 then
    (← IO.getStderr).putStrLn (← IO.ofExcept ((reply.result.getObjVal? "message").bind Lean.Json.getStr?))
  else IO.println reply.result.compress
  return reply.exitCode

private def inlineCompilationReport {source : String} (item : PostgresScript.Item source)
    (stored schema : String) (initial : Bool) : Lean.Json :=
  let checked : Except SelectContract.Failure Unit := do
    let state ← if initial then pure (InitialCatalog.initialRoutineState []) else
      (LanguageRoutineContract.decode schema).mapError (SelectContract.unsupported "language_routine.catalog")
    discard <| item.compileInline state stored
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
  let body ← (outer.getObjVal? "bodyAssurance").toOption
  guard ((body.getObjVal? "status" >>= Lean.Json.getStr?).toOption == some "unsupported")
  let diagnostic ← (body.getObjVal? "diagnostic").toOption
  let reason ← (diagnostic.getObjVal? "code" >>= Lean.Json.getStr?).toOption
  let contract ← match reason with
    | "function_signature" => PLpgSQL.CollationInspection.report? stmt
    | "plpgsql_dynamic_sql" => PLpgSQL.DynamicObligation.report? source stmt
    | "routine_polymorphic_invocation" =>
      (RoutineContract.PolymorphicObligation.report? source stmt).orElse fun _ => do
        match parsed : Advanced.parse source with
        | .ok (.routine r) =>
          guard (stmt == .routine r && RoutineContract.polyResultDeducible r)
          discard (PostgresScript.checkDeferredBody source r parsed)
          RoutineContract.InformationSQL.obligation? r
        | _ => none
    | "routine_signature" =>
      InitialCatalog.SignatureObligation.report? source stmt <|> PLpgSQL.InputBinding.report? source stmt
    | "routine_plpgsql_arguments" =>
      PLpgSQL.ValueEntry.report? source stmt <|> PLpgSQL.RowEntry.report? source stmt
    | "plpgsql_local_type" | "routine_plpgsql_fallthrough" | "plpgsql_cursor_binding" =>
      PLpgSQL.LocalEntry.report? stmt
    | "plpgsql_field_assignment" | "plpgsql_install_inventory" | "plpgsql_type_reference"
    | "plpgsql_row_type" => PLpgSQL.SiteEntry.report? stmt
    | _ => none
  return outer.setObjVal! "bodyAssurance" (body.setObjVal! "staticContract" contract)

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
      pure (PostgresGrammar.TypedModes.report mode source ctx (options.maxTransitions.getD 1000000))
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
