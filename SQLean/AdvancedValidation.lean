import SQLean.AdvancedDDL
import SQLean.UtilityContract

/-! Statement checks compose query typing, target-column checks, conflict-key
metadata, and catalog transitions. Certificates attest these executable static
checks; they do not prove row constraints, successful casts, or DDL execution. -/
namespace SQLean.Advanced

structure StatementResult where
  outputTypes : List SqlType
  catalog : Catalog
  deriving Repr, BEq, Inhabited

private def invalid (message : String) : Except ValidationError α := .error ⟨message⟩

private def findTarget (catalog : Catalog) (name : Name) : Except ValidationError CatalogTable :=
  match catalog.findTable name with
  | some table => pure table
  | none => invalid s!"unknown table '{name}'"

private def targetColumn (table : TableDef) (name : Name) : Except ValidationError ColumnDef :=
  match table.findColumn name with
  | some column => pure column
  | none => invalid s!"unknown target column '{name}'"

private def checkPredicate (schema : Schema) (params : ParameterEnv) (scope : Scope)
    (expr : Option Expr) : Except ValidationError Unit := do
  if let some expr := expr then
    let type ← inferExpr 1024 schema params [scope] false expr
    let accepted := match expr with
      | .literal (.text raw) => SelectContract.LiteralInput.boolean raw
      | _ => type.isNone || (finalizeType type).base == .bool
    requireCheck accepted "predicate must be boolean"

private def checkAssignments (schema : Schema) (params : ParameterEnv) (table : TableDef)
    (scope : Scope) (assignments : List Assignment) : Except ValidationError Unit := do
  let names := assignments.map Assignment.column
  requireCheck (!assignments.isEmpty && names.eraseDups.length == names.length)
    "assignments must be nonempty with distinct target columns"
  for assignment in assignments do
    let target ← targetColumn table assignment.column
    unless assignment.value matches .setToDefault do
      let source ← inferExpr 1024 schema params [scope] false assignment.value
      requireCheck (assignmentCompatible source target.type) s!"assignment type mismatch for '{target.name}'"

private def returningTypes (schema : Schema) (params : ParameterEnv) (table : TableDef)
    (alias : Option Name) (items : List SelectItem) : Except ValidationError (List SqlType) := do
  let scope := Scope.ofTable table alias
  let mut types := []
  for item in items do
    match item with
    | .all qualifier schema =>
        requireCheck schema.isNone "schema-qualified RETURNING requires an exact namespace model"
        requireCheck (qualifier.isNone || qualifier == some (alias.getD table.name))
          "unknown RETURNING qualifier"
        types := types ++ table.columns.map ColumnDef.type
    | .expression expr alias =>
        requireCheck (alias != some "") "empty RETURNING alias"
        types := types ++ [finalizeType (← inferExpr 1024 schema params [scope] false expr)]
  pure types

private def checkConflict (schema : Schema) (params : ParameterEnv) (table : CatalogTable)
    (alias : Option Name) (conflict : OnConflict) : Except ValidationError Unit := do
  requireCheck conflict.inferencePredicate.isNone "Index inference predicates require the independent mutation contract"
  if let some target := conflict.target then
    let names ← match target with
      | .columns names => pure names
      | .constraint name =>
        match table.namedKeys.find? (·.1 == name) with
        | some key => pure key.2
        | none => invalid s!"unknown conflict constraint '{name}'"
    requireCheck (!names.isEmpty && names.eraseDups.length == names.length)
      "conflict target must contain distinct columns"
    requireCheck (table.keys.any (fun key => key.length == names.length && names.all key.contains))
      "conflict target is not a declared unique key"
  match conflict.action with
  | .nothing => pure ()
  | .update assignments predicate =>
      requireCheck conflict.target.isSome "ON CONFLICT DO UPDATE requires a conflict target"
      requireCheck (alias.getD table.name != "excluded") "target must not hide EXCLUDED in an upsert"
      let target := table.toTableDef
      let scope := Scope.ofTable target alias
      let excluded := Scope.ofTable target (some "excluded")
      let scope := { scope with
        qualified := scope.qualified ++ excluded.qualified
        output := scope.output ++ excluded.output }
      checkAssignments schema params target scope assignments
      checkPredicate schema params scope predicate

private def checkInsert (catalog : Catalog) (params : ParameterEnv) (query : Insert) :
    Except ValidationError (List SqlType) := do
  let table ← findTarget catalog query.table
  let schema := catalog.toSchema
  let target := table.toTableDef
  requireCheck (query.alias != some "") "empty target alias"
  let names := if query.columns.isEmpty then table.columns.map Column.name else query.columns
  requireCheck (!names.isEmpty && names.eraseDups.length == names.length) "invalid INSERT target columns"
  let targets ← names.mapM (targetColumn target)
  for column in table.columns do
    if !names.contains column.name then
      let actual ← targetColumn target column.name
      requireCheck (actual.type.isNullable || column.defaultValue.isSome)
        s!"omitted required column '{column.name}' has no default"
  match query.source with
  | .values rows =>
      requireCheck (!rows.isEmpty) "INSERT VALUES needs rows"
      for row in rows do
        requireCheck (row.length == targets.length) "INSERT row arity mismatch"
        for (expr, column) in row.zip targets do
          let type ← inferExpr 1024 schema params [] false expr
          requireCheck (assignmentCompatible type column.type)
            s!"INSERT value type mismatch for '{column.name}'"
  | .valuesWithDefaults rows =>
      requireCheck (!rows.isEmpty) "INSERT VALUES needs rows"
      for row in rows do
        requireCheck (row.length == targets.length) "INSERT row arity mismatch"
        for (value, column) in row.zip targets do
          if let some expr := value then
            let type ← inferExpr 1024 schema params [] false expr
            requireCheck (assignmentCompatible type column.type) s!"INSERT value type mismatch for '{column.name}'"
  | .query source => checkQueryAgainst schema params source (targets.map ColumnDef.type)
  | .defaultValues =>
      requireCheck query.columns.isEmpty "DEFAULT VALUES cannot specify target columns in this subset"
      for column in table.columns do
        let actual ← targetColumn target column.name
        requireCheck (actual.type.isNullable || column.defaultValue.isSome)
          s!"required column '{column.name}' has no default"
  if let some conflict := query.onConflict then checkConflict schema params table query.alias conflict
  returningTypes schema params target query.alias query.returning

private def itemParameters (items : List SelectItem) : List Parameter :=
  items.flatMap fun item => match item with
    | .all .. => [] | .expression expr _ => expressionParameters 1024 expr

private def assignmentsParameters (items : List Assignment) : List Parameter :=
  items.flatMap fun item => expressionParameters 1024 item.value

private def statementParameters : Statement → List Parameter
  | .explain _ query | .query query => queryParameters 1024 query
  | .insert query =>
    (match query.source with
     | .valuesWithDefaults rows => rows.flatten.reduceOption.flatMap (expressionParameters 1024)
     | .values rows => rows.flatten.flatMap (expressionParameters 1024)
     | .query source => queryParameters 1024 source
     | .defaultValues => []) ++
    query.onConflict.toList.flatMap (fun conflict => conflict.inferencePredicate.toList.flatMap (expressionParameters 1024) ++ match conflict.action with
      | .nothing => []
      | .update assignments predicate => assignmentsParameters assignments ++
          predicate.toList.flatMap (expressionParameters 1024)) ++ itemParameters query.returning
  | .update query => assignmentsParameters query.assignments ++
      query.fromSource.toList.flatMap (sourceParameters 1024) ++
      query.whereClause.toList.flatMap (expressionParameters 1024) ++ itemParameters query.returning
  | .delete query => query.usingSource.toList.flatMap (sourceParameters 1024) ++
      query.whereClause.toList.flatMap (expressionParameters 1024) ++ itemParameters query.returning
  | _ => []

/-- Execute static checks and compute a catalog transition without executing SQL. -/
def checkStatementDetailed (catalog : Catalog) (params : ParameterEnv) (statement : Statement) :
    Except ValidationError StatementResult := do
  checkCatalogDefaults catalog
  unless statement matches .utility _ do
    requireCheck (!catalog.schemaAware) "schema-aware catalogs require the independent SELECT contract"
  checkParameterEnv params
  checkParameterUses (statementParameters statement)
  match statement with
  | .sequenceDDL _ => invalid "Sequence DDL requires a sequence and relation catalog"
  | .databaseDDL _ => invalid "Database DDL requires a database and role catalog"
  | .securityLabel _ => invalid "Security labels require registered providers and object addresses"
  | .rule _ => invalid "A rewrite rule requires its target and action contexts"
  | .relationSettings _ => invalid "Relation options require catalog settings"
  | .schemaMove _ => invalid "Schema relocation requires resolved catalog addresses and namespace privileges"
  | .queryInto _ => invalid "Query materialization requires a destination catalog"
  | .executeInto _ => invalid "CREATE TABLE AS EXECUTE requires the prepared registry and destination catalog"
  | .catalogObject _ => invalid "Catalog object operations require the resolved address and effective privileges"
  | .objectRename _ => invalid "Renaming an object requires its catalog identity and privileges"
  | .objectOwner _ => invalid "Ownership transfer requires current roles and object addresses"
  | .createTrigger _ => invalid "Trigger definitions require the target catalog and handler signature"
  | .handlerDDL _ => invalid "Handler declarations require registered function signatures"
  | .textSearch _ => invalid "Text search DDL requires parser and dictionary metadata"
  | .copyCommand _ => invalid "COPY requires its transfer catalog"
  | .callableDefinition _ => invalid "Aggregate and operator creation require PostgreSQL catalogs"
  | .createCollation _ | .searchDefinition _ => invalid "Object creation requires a catalog and its installed providers"
  | .structuredType _ => invalid "Structured PostgreSQL types require type, collation and namespace catalogs"
  | .baseType _ => invalid "PostgreSQL base types require type and support-function catalogs"
  | .mutationTree _ => invalid "Written mutations require a writable relation catalog"
  | .relationAlteration _ => invalid "Relation alterations require relation and dependency catalogs"
  | .writtenDomain _ | .typeDefinition _ => invalid "Type definitions require type and dependency catalogs"
  | .routineDeclaration _ | .quotedRoutine .. | .atomicRoutine .. | .doOptions _ => invalid "Routine declarations and anonymous execution require the procedural language catalog"
  | .misplacedInto .. => invalid "INTO requires the leftmost SELECT of the outer query"
  | .selectInto .. | .materialization _ => invalid "Query-created relations require a materialization catalog"
  | .conversionDDL _ => invalid "Cast or transform DDL requires a catalog"
  | .extensionDDL _ => invalid "Extension DDL requires extension package and catalog metadata"
  | .tablespaceDDL _ => invalid "Tablespace DDL requires cluster catalog metadata"
  | .commentOn _ => invalid "Object comments require catalog address metadata"
  | .defaultPrivileges _ => invalid "Default privileges require a template and role catalog"
  | .systemConfig _ => invalid "ALTER SYSTEM requires configuration file metadata"
  | .statistics _ => invalid "Extended statistics require a statistics catalog"
  | .rowPolicy _ => invalid "Row security policies require a role and table policy catalog"
  | .eventTrigger _ => invalid "Event trigger DDL requires registration metadata"
  | .replicationDDL _ => invalid "Replication DDL requires publication or subscription metadata"
  | .operatorObject _ => invalid "Operator and aggregate DDL requires catalog metadata"
  | .writtenOpFamily _ | .opFamily _ => invalid "Operator classes and families require an access-method catalog"
  | .foreignTable _ => invalid "Foreign table DDL requires namespace and foreign-server metadata"
  | .foreignDDL _ => invalid "Foreign DDL requires a foreign-object catalog"
  | .indexMaintenance _ => invalid "Index maintenance requires an index inventory"
  | .maintenance _ => invalid "Maintenance commands require their option and transaction contract"
  | .extendedPrivileges _ | .objectPrivileges _ => invalid "Object privileges require a role and ACL snapshot"
  | .refreshCollation _ => invalid "Collation refresh needs provider version metadata"
  | .loadLibrary _ => invalid "LOAD needs a backend library snapshot"
  | .routineProperties _ => invalid "ALTER routine properties need routine identity and attribute catalogs"
  | .alterObject _ => invalid "ALTER object needs a namespace and dependency inventory"
  | .ownedCommand _ => invalid "Bulk ownership commands require an ownership snapshot"
  | .roleDDL _ => invalid "Role DDL requires a role and privilege catalog"
  | .enumDDL _ => invalid "Enum DDL requires a type catalog"
  | .routine _ => invalid "Routine bodies require the independent routine contract"
  | .explain _ _ | .explainCommand .. => invalid "EXPLAIN requires the independent EXPLAIN contract"
  | .query query =>
      let columns ← checkQuery catalog.toSchema params query
      pure ⟨columns.map ColumnDef.type, catalog⟩
  | .insert query =>
      requireCheck query.schema.isNone "qualified targets require the independent mutation contract"
      pure ⟨← checkInsert catalog params query, catalog⟩
  | .update query =>
      requireCheck query.fromSource.isNone "joined mutation sources require the independent mutation contract"
      requireCheck query.schema.isNone "qualified targets require the independent mutation contract"
      let table ← findTarget catalog query.table
      requireCheck (query.alias != some "") "empty target alias"
      let target := table.toTableDef
      let scope := Scope.ofTable target query.alias
      checkAssignments catalog.toSchema params target scope query.assignments
      checkPredicate catalog.toSchema params scope query.whereClause
      pure ⟨← returningTypes catalog.toSchema params target query.alias query.returning, catalog⟩
  | .delete query =>
      requireCheck query.usingSource.isNone "joined mutation sources require the independent mutation contract"
      requireCheck query.schema.isNone "qualified targets require the independent mutation contract"
      let table ← findTarget catalog query.table
      requireCheck (query.alias != some "") "empty target alias"
      let target := table.toTableDef
      checkPredicate catalog.toSchema params (Scope.ofTable target query.alias) query.whereClause
      pure ⟨← returningTypes catalog.toSchema params target query.alias query.returning, catalog⟩
  | .guc _ => invalid "Session settings require the independent GUC contract"
  | .prepared _ => invalid "Prepared statements require a session registry and the independent prepared-statement contract"
  | .truncate _ => invalid "TRUNCATE requires the independent table target contract"
  | .withStatement _ => invalid "data-modifying WITH statements require the independent WITH contract"
  | .transactionControl _ => invalid "LOCK and SET CONSTRAINTS require the independent transaction-control session contract"
  | .cursor _ => invalid "Cursor validation requires a session cursor registry in CursorContract.check"
  | .indexDefinition _ | .createIndex _ => invalid "Index creation requires index names and operator-class evidence in IndexContract.check"
  | .objectRemoval _ => invalid "Object deletion needs a closed PostgreSQL dependency inventory"
  | .dropRoutine _ | .routineRemoval _ => invalid "Routine removal requires a routine registry in CallContract.checkDrop"
  | .procedureCall _ => invalid "CALL requires a procedure registry in CallContract.check"
  | .schemaElements .. | .createSchema _ => invalid "CREATE SCHEMA requires a role and namespace environment in SchemaContract.check"
  | .view _ => invalid "view validation requires the separate regular-view inventory in ViewContract.check"
  | .twoPhase _ => invalid "two-phase validation requires the transaction and prepared-transaction state"
  | .transaction _ => invalid "transaction validation requires TransactionContract.check with a declared session state"
  | .utility command =>
      let _ ← (UtilityContract.check command).mapError (fun message => ⟨message⟩)
      -- A session reset may drop temporary relations. This API promises a
      -- concrete next catalog; its snapshots do not identify persistence.
      if command == .discard .all || command == .discard .temp then
        requireCheck catalog.isEmpty "DISCARD of temporary objects requires a fresh session catalog snapshot"
      pure ⟨[], catalog⟩
  | .createAssertion _ => invalid "PostgreSQL 16 does not implement CREATE ASSERTION"
  | .doBlock _ => invalid "PL/pgSQL blocks require the independent body contract"
  | .merge _ => invalid "MERGE requires the independent mutation contract"
  | .createTable query => pure ⟨[], ← createTableCatalog catalog query⟩
  | .alterTable name actions => pure ⟨[], ← alterTableCatalog catalog name actions⟩
  | .dropTable name ifExists _cascade => pure ⟨[], ← dropTableCatalog catalog name ifExists⟩

def checkStatement (catalog : Catalog) (params : ParameterEnv) (statement : Statement) :
    Except ValidationError (List SqlType) :=
  (checkStatementDetailed catalog params statement).map StatementResult.outputTypes

/-- The advanced certificate's explicit contract is acceptance by the bounded
static specification above, not the older independent declarative relation. -/
abbrev StatementValid (catalog : Catalog) (params : ParameterEnv) (statement : Statement)
    (types : List SqlType) : Prop := checkStatement catalog params statement = .ok types

structure CertifiedStatement (catalog : Catalog) (params : ParameterEnv) (statement : Statement) where
  outputTypes : List SqlType
  valid : StatementValid catalog params statement outputTypes

def certifyStatement (catalog : Catalog) (params : ParameterEnv) (statement : Statement) :
    Except ValidationError (CertifiedStatement catalog params statement) :=
  match h : checkStatement catalog params statement with
  | .error error => .error error
  | .ok types => .ok ⟨types, h⟩

theorem certifyStatement_complete (valid : StatementValid catalog params statement types) :
    certifyStatement catalog params statement = .ok ⟨types, valid⟩ := by
  unfold certifyStatement
  split
  · rename_i error h
    have impossible := h.symm.trans valid
    contradiction
  · rename_i inferred h
    have equal : inferred = types := Except.ok.inj (h.symm.trans valid)
    cases equal
    rfl

theorem checkStatement_iff : checkStatement catalog params statement = .ok types ↔
    StatementValid catalog params statement types := Iff.rfl

/-- Apply a sequence of checked schema transitions in memory. Each next statement
sees the preceding DDL catalog; this is not a database transaction executor. -/
def checkStatements (catalog : Catalog) (params : ParameterEnv) (statements : List Statement) :
    Except ValidationError (List StatementResult) := do
  let mut catalog := catalog
  let mut results := []
  for statement in statements do
    let result ← checkStatementDetailed catalog params statement
    catalog := result.catalog
    results := results ++ [result]
  pure results

end SQLean.Advanced
