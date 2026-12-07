import SQLean.PostgresScript
import SQLean.PostgresGrammar.TypedModes.Report
import SQLean
import SQLean.SchemaJson
import SQLean.SelectContract.ProfileJson
import SQLean.RoutineContract.TriggerJson
import SQLean.BackendEffectContract.Checker
import SQLean.PgCatalogContract.Checker
import SQLean.PgCatalogContract.Json
import SQLean.SystemViewContract.Checker
import SQLean.SystemViewContract.Json
import SQLean.AggregateContract.Checker
import SQLean.GucContract.Json
import SQLean.SessionGucContract.Checker
import SQLean.PreparedContract.Report
import SQLean.TruncateContract.SchemaJson
import SQLean.TransactionReport
import SQLean.TransactionControl.Json
import SQLean.CursorContract.Report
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
import SQLean.LanguageRoutineContract.Json
import SQLean.RoutinePropertyContract.Json
import SQLean.AlterObjectContract.Json
import SQLean.OwnershipContract.Json
import SQLean.PrivilegeContract.Json
import SQLean.RoleContract.Json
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
   --prepared-state FILE   Prepared statement session registry for --assurance contract (default empty)\n\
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
  return ⟨Lean.Json.mkObj fields,match status with
    | "valid" | "checked" | "parsed" => 0
    | "unsupported" => 3 | "inconclusive" => 4 | _ => 1⟩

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
      some <$> report level "unsupported" none (some d) (profileName := p)
    | .error (.inconclusive d) => some <$> report level "inconclusive" none (some d) (profileName := p)

private def reportNestedAggregate? (level : Assurance.Level) (profile : SelectContract.Profile)
    (catalog : Advanced.Catalog) (params : SelectContract.ParameterEnv) (query : Advanced.Query) (fuel : Nat) : IO (Option AssuranceReply) := do
  let .ok c := NestedAggregateContract.check profile catalog params query fuel | return none
  some <$> report level "valid" (some (c.output.map contractColumnJson)) none true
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

private def reportQueryContract (level : Assurance.Level) (profile : SelectContract.Profile)
    (catalog : Advanced.Catalog) (params : SelectContract.ParameterEnv) (schemaSource : String)
    (query : Advanced.Query) (fuel : Nat) : IO AssuranceReply := do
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
        ["UNNEST resolves to the built-in array overload. Array contents determine the output row count."]
    | .error f => return ← failure p f
  if CatalogStatementContract.Rows.handles catalog query then
    if let some code ← reportCatalogStatement? level profile catalog params schemaSource (.query query) fuel then return code
  if AggregateContract.handles query then return ← reportAggregate level profile catalog params query fuel
  if WindowContract.handles query then return ← reportWindow level profile catalog params query fuel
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

private def decodeRoutineInvocation (schema : String) : Except String (Option (List SelectContract.ScalarType)) := do
  let some raw := (← (← Lean.Json.parse schema).getObj?).get? "routineInvocationTypes" | return none
  let names : List String ← Lean.fromJson? raw
  return some (← names.mapM fun name => do
    let t ← (Advanced.parseDataType name).mapError toString
    unless decide (SelectContract.DataTypeWellFormed t) do throw "Invalid type modifier in routineInvocationTypes"
    let some oid := RoutineContract.routineType t | throw ("Unrepresented invocation type " ++ name)
    return oid.unmodified)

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
    let routineInvocationTypes ← (decodeRoutineInvocation schema).mapError (SelectContract.invalid "environment.routineInvocationTypes")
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
    return {privileges, registry := reg, atomic := env.state != .idle, catalogObjects := objects, arrayInvocation := array, routineInvocationTypes, heaps, settings, materialization, placement, indexes, foreign, foreignTables, extensions, callables, routineCreation, tableNamespace, views, strictMultiAssignment, compositeTypes, expectedRecord}

private def plCatalogStable (ctx : PLpgSQL.Caller) (body : Advanced.PLProgram) :=
  ctx.registry.isNone && ctx.catalogObjects.isNone && !PLpgSQL.containsTableEffect body.core

private def plExecutionConditions := "The compiled strict_multi_assignment error flag is supplied by plpgsqlStrictMultiAssignment (default false). Unqualified refcursor resolves to pg_catalog.refcursor. Portal names and scrollability are transaction-local execution inputs. Transaction termination requires a non-atomic DO or CALL chain outside an explicit transaction block. The supplied routineRegistry includes every visible candidate for referenced user functions and procedures, including any competing built-ins in the effective path. Callee privileges, body execution and side effects are external."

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
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := name)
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
      ["Declared ordinary routines and effective search path account for all competing signatures. CALL supplies every declared argument position.",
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
    report level (if level == .declarative then "valid" else "checked") (some []) none (c.after == c.before) (some []) name
      ["The supplied catalog identifies owners, loaded compression support, physical columns, trigger and rule modes, indexes and persistence dependencies. The successor projects settings on registered relations. File rewrites and concurrent operations are external."]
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
  let parsed := do return (← Advanced.decodeCollationEnvJson source, ← TriggerContract.decode source)
  let (collations,state) ← match parsed with
    | .ok x => pure x
    | .error msg => return ← report level bad none (some ⟨"trigger.catalog",msg⟩) (profileName := name)
  match TriggerContract.check (SelectContract.Profile.basicV37.withCollations collations) catalog state cmd fuel with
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
  let parsed := do return (← PrivilegeContract.decode source, ← RowPolicyContract.decode source, ← CompositeContract.decode source)
  let (roles,policies,composites) ← match parsed with
    | .ok s => pure s
    | .error e => return ← report level bad none (some ⟨"policy.catalog",e⟩) (profileName := name)
  match RowPolicyContract.check profile tables roles policies cmd fuel composites with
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
      (some []) name ["The object inventory covers input-only routine identities, effective namespace lookup and ownership. Supplied routine attributes, internal-argument support functions, pinning and effective Boolean configuration values reflect the session. Hooks, concurrent changes and commit are external."]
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
    report level (if level == .declarative then "valid" else "checked") (some []) none (state == c.after) (some []) name
      ["The relation inventory closes the requested names across the search path. Local catalog transitions use the supplied ownership, storage, dependency and row metadata. Locks, event triggers and concurrent changes are external."]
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
    let cert ← PreparedContract.check profile catalog state.registry command fuel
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
    match f with
    | .invalid d => report level (if level == .declarative then "invalid" else "rejected") none (some d) (profileName := name)
    | .unsupported d => report level "unsupported" none (some d) (profileName := name)
    | .inconclusive d => report level "inconclusive" none (some d) (profileName := name)

private def reportSessionGuc (level : Assurance.Level) (s : SessionGucContract.State)
    (cmd : Advanced.GucCommand) (fuel : Nat) : IO AssuranceReply := do
  let p := some SessionGucContract.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  match SessionGucContract.check s cmd fuel with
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

private def reportRegisteredCreate (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
    (params : SelectContract.ParameterEnv) (setup : TableNamespace.State) (cmd : Advanced.CreateTable)
    (source : String) (fuel : Nat) : IO AssuranceReply := do
  let name := some DDLContract.SchemaCreate.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  match DDLContract.TableStorage.decode source with
  | .error msg => return ← report level bad none (some ⟨"environment.table_storage",msg⟩) (profileName := name)
  | .ok (some st) =>
    let prof := some DDLContract.TableStorage.profileName
    match DDLContract.TableStorage.analyze profile catalog params setup st cmd with
    | .ok (.refuted code _) =>
      return ← report level bad none (some ⟨"postgresql." ++ code,"CREATE TABLE fails a registered PostgreSQL catalog or definition rule"⟩) (profileName := prof)
        (extraFields := [("refutation",toJson "table-storage-derivation")])
    | .ok (.certified c) =>
      let out := ((ddlCatalogJson c.result.tables source).setObjVal! "tableNamespace" (toJson c.result.namespaceState)).setObjVal! "tableStorage" (toJson c.result.storage)
      return ← report level (if level == .declarative then "valid" else "checked") (some []) none (setup == c.result.namespaceState) (some []) prof
        ["The snapshot describes the active session, TEMP and schema privileges, source table ownership, usable types, and unshadowed executable stock types, operators, functions and collations. Default heap storage, default tablespace and stock operator classes are assumed. The successor describes the statement before transaction-end actions. Physical allocation, event triggers and concurrent changes are external."] (some out)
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
    (c : Advanced.QueryInto) (fuel : Nat) : IO AssuranceReply := do
  let name := some QueryMaterialization.profileName
  let bad := if level == .declarative then "invalid" else "rejected"
  if params then return ← report level "unsupported" none (some ⟨"query_materialization.parameters","Outer parameters require a call-site binding"⟩) (profileName := name)
  let result : Except SelectContract.Failure (Bool × List (String × Lean.Json)) := do
    let s ← (MaterializationContract.decode source).mapError (SelectContract.invalid "materialization.catalog")
    let x ← (PreparedMaterialization.decode source).mapError (SelectContract.invalid "query_materialization.catalog")
    let profile ← (SelectContract.decodeProfileJson source).mapError (SelectContract.invalid "environment.collations.decode")
    let cert ← QueryMaterialization.check profile s x c .create fuel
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

private def reportBuiltinRoutine (level : Assurance.Level) (profile : SelectContract.Profile) (catalog : Advanced.Catalog)
    (schemaSource : String) (transactionPath : Option String) (parametersPresent : Bool)
    (sourceDefinition : Advanced.Routine) (fuel : Nat) : IO AssuranceReply := do
  let statementProfile := some RoutineContract.profileName
  let good := if level == .declarative then "valid" else "checked"
  let bad := if level == .declarative then "invalid" else "rejected"
  let definition ← match RoutineContract.resolveSignature catalog sourceDefinition with
    | .ok r => pure r
    | .error e => match RoutineContract.signatureFailure e with
      | .invalid d => return ← report level bad none (some d) (profileName := statementProfile)
      | .unsupported d => return ← report level "unsupported" none (some d) (profileName := statementProfile)
      | .inconclusive d => return ← report level "inconclusive" none (some d) (profileName := statementProfile)
  let caller ← plCaller schemaSource transactionPath
  let instance? := caller.toOption >>= fun ctx =>
    (RoutineContract.invocationRoutine definition ctx.routineInvocationTypes (RoutineContract.arrayPolymorphic definition)).toOption
  let outputFields : List (String × Lean.Json) := match instance? >>= RoutineContract.outputColumns? with
    | some (first :: rest) => [("routineOutputColumns", toJson ((first :: rest).map contractColumnJson))]
    | _ => []
  let behavior := if definition.properties.isEmpty then none else (RoutineContract.functionBehavior definition).toOption
  let outputFields := outputFields ++ (behavior.toList.flatMap fun b =>
    [("functionVolatility", toJson b.volatility.keyword), ("strictOnNullInput", toJson b.strict)])
  let extraProperties := definition.properties.any fun
    | .security _ | .parallelSafety _ | .cost _ | .rows _ | .leakproof _ => true | _ => false
  let outputFields := outputFields ++ (if extraProperties then behavior.toList.flatMap fun b =>
    [("securityDefiner",toJson b.securityDefiner),("parallelSafety",toJson b.parallelSafety),
     ("plannerCost",toJson b.cost),("plannerRows",toJson b.rows)] else [])
  let outputFields := outputFields ++ (if definition.defaults.isEmpty then [] else
    [("defaultArgumentPositions", toJson (definition.defaults.map fun (i,_) => i+1))])
  let outputFields := outputFields ++ (match RoutineContract.variadicElement definition with
    | .ok (some element) => [("variadicElementType", toJson (contractSqlTypeName element))]
    | _ => [])
  let rowConditions : List String := match definition.result with
    | .scalar ⟨.named schema "record",[]⟩ | .setOf ⟨.named schema "record",[]⟩ =>
      if (RoutineContract.outputArgs definition).isEmpty && (schema.isNone || schema == some "pg_catalog") then
        ["A caller-supplied descriptor for anonymous record output must match the returned column types and modifiers."] else []
    | _ => []
  if parametersPresent then
    return ← report level "unsupported" none
      (some ⟨"routine_parameter_environment", "Routine arguments are declared by the routine signature"⟩)
      (profileName := statementProfile)
  let .ok site := RoutineContract.decodeTriggerSite schemaSource
    | return ← report level bad none (some ⟨"environment.triggerInvocation", "Expected trigger invocation metadata"⟩) (profileName := statementProfile)
  let checkSite : Except SelectContract.Failure Unit := do
    let ctx ← caller
    if let some firing := site then
      let _ ← RoutineContract.checkTrigger profile catalog definition firing fuel ctx
      pure ()
  let outputFields := outputFields ++ (if site.isSome then [("triggerInvocationChecked",toJson true)] else [])
  let rowConditions := rowConditions ++ (if RoutineContract.hasPolySignature definition then [
    "Polymorphic body validity is specific to this invocation. The caller supplies the actual input OIDs for the selected declaration and the built-in pg_catalog type identities."] else [])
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
  match body with
  | .ok _ =>
    report level good (some []) none false (some []) statementProfile
      (["The built-in language is installed and check_function_bodies is enabled. PL/pgSQL uses variable_conflict=error unless the routine overrides it, default collation for PL variables and arguments, and the supplied stable table catalog. The schema and routine signature are available for creation or compatible replacement.",
       "Routine catalog changes, privileges, dependencies, runtime argument values, cursor portal state, side effects and execution are external.", plExecutionConditions] ++ rowConditions) (extraFields := outputFields)
  | .error (.invalid d) => report level bad none (some d) (profileName := statementProfile)
  | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := statementProfile)
  | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := statementProfile)


private def statementReport (options : Options) (level : Assurance.Level) (source : String)
    (statement : Advanced.Statement) (schemaInput : Option String := none) : IO AssuranceReply := do
  if options.tablespaceState.isSome && !(statement matches .tablespaceDDL _) then
    return ⟨Lean.Json.mkObj [("status","option-error"),("message","--tablespace-state requires tablespace DDL")],2⟩
  if options.commentState.isSome && !(statement matches .commentOn _ | .catalogObject (.comment ..)) then
    return ⟨Lean.Json.mkObj [("status","option-error"),("message","--comment-state requires COMMENT ON")],2⟩
  if options.sequenceState.isSome && !(statement matches .sequenceDDL _ | .defaultPrivileges _) then
    return ⟨Lean.Json.mkObj [("status","option-error"),("message","--sequence-state requires sequence DDL or ALTER DEFAULT PRIVILEGES")],2⟩
  if options.gucState.isSome && !(statement matches .guc _) then
    return ⟨Lean.Json.mkObj [("status","option-error"),("message","--guc-state requires a setting command")],2⟩
  if options.preparedState.isSome && level == .executable &&
      !(statement matches .executeInto _ | .explainCommand _ (.executeInto _)) then
    return ⟨Lean.Json.mkObj [("status","option-error"),("message","--prepared-state at the checked tier requires CREATE TABLE AS EXECUTE")],2⟩
  if options.preparedState.isSome && !(statement matches .prepared _ | .executeInto _ | .explainCommand _ (.executeInto _) | .explainCommand _ (.execute ..)) then
    return ⟨Lean.Json.mkObj [("status","option-error"),("message","--prepared-state requires PREPARE, EXECUTE or DEALLOCATE")],2⟩
  if options.transactionState.isSome && !(statement matches .transaction _ | .twoPhase _ | .maintenance _ | .indexMaintenance _ | .systemConfig _ | .doBlock _ | .doOptions _ | .routine _ | .routineDeclaration _ | .quotedRoutine ..) then
    return ⟨Lean.Json.mkObj [("status","option-error"),("message","--transaction-state requires a transaction, maintenance command, ALTER SYSTEM, DO block or routine")],2⟩
  if level == .syntax then
    if let .roleDDL cmd := statement then
      if let some code := RoleContract.roleAction cmd then
        return ← report level "rejected" none (some ⟨"postgresql." ++ code,"PostgreSQL role grammar action rejected the name or option"⟩)
    return ← report level "parsed"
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
    | _, .selectInto .. => some SelectIntoContract.profileName
    | _, .view (.define _) => some ViewDefinitionContract.profileName
    | _, .view _ => some ViewContract.profileName
    | _, .withStatement _ => some WithContract.profileName
    | .declarative, .guc _ => some GucContract.profileName
    | _, .prepared _ => some PreparedContract.profileName
    | .declarative, .truncate _ => some TruncateContract.profileName
    | _, .routine _ => some RoutineContract.profileName
    | _, .explainCommand .. | .declarative, .explain .. => some ExplainContract.profileName
    | .declarative, .createAssertion _ => some AssertionContract.profileName
    | _, .doBlock _ => some PLpgSQL.profileName
    | .declarative, .utility _ => some UtilityContract.profileName
    | .declarative, .merge _ | .declarative, .delete _ | .declarative, .update _ | .declarative, .insert _ =>
        some "sqlean-pg16-mutation-v0.1"
    | _, _ => none
  if let some failed := PostgresScript.jsonEncodingRejection? source then
    let bad := if level == .declarative then "invalid" else "rejected"
    return ← report level bad none (some ⟨"postgresql." ++ failed.reason.sqlstate,failed.reason.description⟩)
      (profileName := statementProfile) (extraFields := [("refutation",toJson "postgresql-raw-action"),("productionId",toJson failed.production)])
  if let .createAssertion a := statement then return ← reportAssertion level a
  if let some code := StatementContract.rawDefinitionError statement then
    let bad := if level == .declarative then "invalid" else "rejected"
    return ← report level bad none (some ⟨"postgresql." ++ code,"PostgreSQL rejects this definition during its grammar reductions"⟩)
      (profileName := statementProfile) (extraFields := [("refutation",toJson "postgresql-raw-action")])
  let schemaSource ← match schemaInput,options.schemaFile with
    | some raw,_ => pure raw
    | none,some path => IO.FS.readFile path
    | none,none => pure "{\"tables\":[]}"
  let catalog ← match Advanced.decodeCatalogJson schemaSource with
    | .ok catalog => pure catalog
    | .error error =>
      return ← report level (if level == .declarative then "invalid" else "rejected") none
        (some ⟨"environment.decode", error⟩) (profileName := statementProfile)
  if level == .declarative && !(statement matches .createTable _) then
    match DDLContract.TableStorage.decode schemaSource with
    | .error err => return ← report level "invalid" none (some ⟨"environment.table_storage",err⟩) (profileName := statementProfile)
    | .ok (some st) =>
      if DDLContract.TableStorage.blocksPlainContract st statement then
        return ← report level "unsupported" none (some ⟨"ddl.storage_sensitive_target","A mutation or dependent DDL transition for this storage snapshot needs table-specific rules"⟩)
          (profileName := statementProfile)
    | .ok none => pure ()
  let fuel := options.maxDepth.getD 1024
  let modified := match statement with
    | .query q => TypeModifierContract.appliesQuery q
    | .createTable t => TypeModifierContract.appliesTable t
    | _ => false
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
  if let .quotedRoutine d _ := statement then
    if let .ok (some state) := LanguageRoutineContract.decode schemaSource then
      let bad := if level == .declarative then "invalid" else "rejected"
      let profile ← match SelectContract.decodeProfileJson schemaSource with
        | .ok p => pure p
        | .error msg => return ← report level bad none (some ⟨"environment.decode",msg⟩)
      let ctx : StatementContract.Context := {profile,catalog,languageRoutines := some state}
      return ← reportLanguageRoutine level schemaSource (!(options.parameterTypes.getD "").isEmpty)
        catalog options.transactionState (.inl d) fuel (PostgresScript.registeredRow? source ctx fuel)
  if let .routine r := statement then
    if let .ok (some state) := LanguageRoutineContract.decode schemaSource then
      if let some header := Advanced.quotedRoutineHeader? source then
        let hasParams := !(options.parameterTypes.getD "").isEmpty
        if !state.checkFunctionBodies then
          return ← reportLanguageRoutine level schemaSource hasParams catalog options.transactionState (.inl header) fuel
        if PostgresScript.PLDefinition.plRegistrationApplies (some state) r then
          let profile ← match SelectContract.decodeProfileJson schemaSource with
            | .ok p => pure p
            | .error msg => return ← report level (if level == .declarative then "invalid" else "rejected") none (some ⟨"environment.decode",msg⟩)
          let ctx : StatementContract.Context := {profile,catalog,languageRoutines := some state}
          let creation ← reportLanguageRoutine level schemaSource hasParams catalog options.transactionState
            (.inl header) fuel (PostgresScript.registeredRow? source ctx fuel)
          let body ← reportBuiltinRoutine level profile catalog schemaSource options.transactionState hasParams r fuel
          let mut result := creation.result.setObjVal! "bodyAssurance" body.result
          result := result.setObjVal! "stage" "plpgsql-creation"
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
    | .selectInto t q => reportSelectInto level catalog params schemaSource t q fuel
    | .queryInto c => reportQueryInto level schemaSource (!params.isEmpty) c fuel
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
    | .roleDDL cmd => reportRole level schemaSource (!params.isEmpty) cmd fuel
    | .enumDDL cmd => reportEnum level schemaSource (!params.isEmpty) cmd fuel
    | .schemaElements h es => reportSchemaElements level schemaSource h es fuel
    | .createSchema cmd => reportCreateSchema level schemaSource cmd fuel
    | .view cmd => reportView level profile catalog schemaSource cmd fuel
    | .createAssertion a => reportAssertion level a
    | .guc cmd => reportGuc level cmd options.gucState params fuel
    | .twoPhase cmd => reportTwoPhase level cmd schemaSource options.transactionState fuel
    | .transaction cmd => reportTransaction level cmd options.transactionState fuel
    | .routine definition => reportBuiltinRoutine level profile catalog schemaSource options.transactionState (!params.isEmpty) definition fuel
    | .doBlock body =>
      let caller ← plCaller schemaSource options.transactionState
      let checked : Except SelectContract.Failure Bool := do
        let ctx ← caller
        let _ ← PLpgSQL.check profile fuel body catalog ctx
        return plCatalogStable ctx body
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
      | .ok certificate =>
        let columns := certificate.output.map fun col =>
          Lean.Json.mkObj [("name", toJson col.name), ("type", toJson col.type.name), ("nullable", toJson col.nullable)]
        report level "valid" (some columns) none true
          (some (certificate.output.map (fun col => col.type.collation.map CollationId.label))) statementProfile
          ["Plans depend on the server, statistics and settings. ANALYZE executes the child query; privileges, locks, expression effects and runtime errors are external."]
      | .error (.invalid d) => report level "invalid" none (some d) (profileName := statementProfile)
      | .error (.unsupported d) => report level "unsupported" none (some d) (profileName := statementProfile)
      | .error (.inconclusive d) => report level "inconclusive" none (some d) (profileName := statementProfile)
    | .query query => reportQueryContract level profile catalog params schemaSource query fuel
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
      match DDLContract.check profile catalog params statement fuel with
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
    | .routine definition =>
      let collations ← match Advanced.decodeCollationEnvJson schemaSource with
        | .ok cs => pure cs
        | .error err => return ← report level "rejected" none (some ⟨"environment.collations.decode",err⟩) (profileName := statementProfile)
      reportBuiltinRoutine level (SelectContract.Profile.basicV37.withCollations collations) catalog schemaSource
        options.transactionState (!params.isEmpty) definition fuel
    | .doBlock body =>
      let caller ← plCaller schemaSource options.transactionState
      let checked : Except SelectContract.Failure Bool := do
        let ctx ← caller
        let coll ← (Advanced.decodeCollationEnvJson schemaSource).mapError (SelectContract.invalid "environment.collations.decode")
        let _ ← PLpgSQL.check (SelectContract.Profile.basicV37.withCollations coll) fuel body catalog ctx
        return plCatalogStable ctx body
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
    | .selectInto t q =>
      let exact ← match Assurance.parseContractParameterTypes (options.parameterTypes.getD "") with
        | .ok ps => pure ps
        | .error e => return ← report level "rejected" none (some ⟨"environment.parameters",e⟩) (profileName := statementProfile)
      reportSelectInto level catalog exact schemaSource t q fuel
    | .queryInto c => reportQueryInto level schemaSource (!params.isEmpty) c fuel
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
    | .roleDDL cmd => reportRole level schemaSource (!params.isEmpty) cmd fuel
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
      match Assurance.checkExpanded catalog params query fuel with
      | .checked certificate => report level "checked" (some (certificate.output.map expandedColumnJson)) none true
      | .rejected diagnostic =>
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
          | .error (.invalid d) | .error (.unsupported d) => report level "rejected" none (some d)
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

private def runAssurance (options : Options) (level : Assurance.Level) (source : String) : IO UInt32 := do
  let statement ← IO.ofExcept ((Advanced.parse source).mapError fun e => s!"parse error: {e}")
  let reply ← statementReport options level source statement
  if reply.exitCode == 2 then
    (← IO.getStderr).putStrLn (← IO.ofExcept ((reply.result.getObjVal? "message").bind Lean.Json.getStr?))
  else IO.println reply.result.compress
  return reply.exitCode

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
    let answer ← statementReport options .declarative item.text item.ast (inputAt i)
    return answer.result) (fun i item => do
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
