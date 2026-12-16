import SQLean.DDLContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.DDLContract
open Advanced SelectContract

private def unsupportedNamespace := unsupported "ddl_namespace"
  "The snapshot cannot establish a free relation name and its unqualified visibility"
private def opaqueDDL := unsupported "ddl_shape" "This table declaration or alteration needs an additional catalog rule"

private def requireName (name : Name) : Except Failure Unit := do
  if name.isEmpty || name.toList.contains '\u0000' then throw (invalid "ddl_name" "Empty or NUL-containing identifier")
  if !exactName name then throw (unsupported "ddl_name" "Identifier truncation requires PostgreSQL name normalization")

private def missing (table : Name) := invalid "ddl_missing_table" s!"Table '{table}' is absent from the visible catalog"

private def blocked {catalog stmt code} (_failure : IndexConflict catalog stmt code) : Failure :=
  invalid ("postgresql." ++ code) (if code == "42809" then
    "The requested relation is a key index"
  else "A key index already occupies this relation name")

private def run (catalog : Catalog) (stmt : Advanced.Statement) :
    Except Failure {result // Transition catalog stmt result} := do
  match form : stmt with
  | .dropTable name ifExists cascade =>
    requireName name
    match resolved : exposed catalog name with
    | [] =>
      if occupied : knownIndex catalog name then
        throw (blocked (.drop (ifExists := ifExists) (cascade := cascade) resolved occupied))
      if conditional : ifExists = true then
        if safe : exactName name && indexNameFree catalog name then
          have parts := Bool.and_eq_true_iff.mp safe
          return ⟨catalog, by rw [form, conditional]; exact .dropMissing parts.1 resolved parts.2⟩
        else throw unsupportedNamespace
      else if cascade then throw unsupportedNamespace
      else throw (missing name)
    | [table] =>
      if stable : unshadowed catalog table && removedIndexesStable catalog table (table.namedKeys.map Prod.fst) then
        have parts := Bool.and_eq_true_iff.mp stable
        return ⟨eraseTable catalog table, form.symm ▸ .drop resolved parts.1 parts.2⟩
      else throw unsupportedNamespace
    | _ => throw unsupportedNamespace
  | .alterTable name [.renameTable fresh] =>
    requireName name
    requireName fresh
    match resolved : exposed catalog name with
    | [] => throw (missing name)
    | [table] =>
      if catalog.any (fun other => other.identity == ⟨table.schema, fresh⟩) then
        throw (invalid "ddl_duplicate_table" s!"A relation named '{fresh}' already exists")
      if occupied : knownIndex catalog fresh then
        throw (blocked (.rename resolved occupied))
      if stable : unshadowed catalog table && exactName fresh && namespaceAvailable catalog fresh then
        have parts := Bool.and_eq_true_iff.mp stable
        have names := Bool.and_eq_true_iff.mp parts.1
        return ⟨replaceTable catalog table {table with name := fresh}, form.symm ▸ .renameTable resolved names.1 names.2 parts.2⟩
      else throw unsupportedNamespace
    | _ => throw unsupportedNamespace
  | .alterTable name [.renameColumn old fresh] =>
    requireName name
    requireName old
    requireName fresh
    match resolved : exposed catalog name with
    | [] => throw (missing name)
    | [table] =>
      if existsCol : old ∈ table.columns.map Column.name then
        if free : fresh ∉ table.columns.map Column.name then
          if valid : userColumn fresh then
            return ⟨replaceTable catalog table (renameColumns table old fresh), form.symm ▸ .renameColumn resolved existsCol valid free⟩
          else throw (invalid "ddl_system_column" s!"'{fresh}' conflicts with a system column")
        else throw (invalid "ddl_duplicate_column" s!"Column '{fresh}' already exists")
      else throw (invalid "ddl_missing_column" s!"Column '{old}' does not exist")
    | _ => throw unsupportedNamespace
  | .alterTable name [.addColumn column ifNotExists _] =>
    requireName name
    match resolved : exposed catalog name with
    | [] => throw (missing name)
    | [table] =>
      if plain : addableColumn column then
        if present : column.name ∈ table.columns.map Column.name then
          if conditional : ifNotExists = true then return ⟨catalog, by rw [form, conditional]; exact .addExisting resolved plain present⟩
          else throw (invalid "ddl_duplicate_column" s!"Column '{column.name}' already exists")
        else if room : table.columns.length < 1600 then
          return ⟨replaceTable catalog table {table with columns := table.columns ++ [column]},
            form.symm ▸ .addColumn resolved plain present room⟩
        else throw (invalid "ddl_column_limit" "A PostgreSQL table supports at most 1600 columns")
      else throw opaqueDDL
    | _ => throw unsupportedNamespace
  | .alterTable name [.dropColumn column ifExists false] =>
    requireName name
    requireName column
    match resolved : exposed catalog name with
    | [] => throw (missing name)
    | [table] =>
      if present : column ∈ table.columns.map Column.name then
        let changed := droppingColumn table column
        if nonempty : changed.columns ≠ [] then
          if stable : removedIndexesStable catalog table ((table.namedKeys.filter (fun key => key.2.contains column)).map Prod.fst) then
            return ⟨replaceTable catalog table changed, form.symm ▸ .dropColumn resolved present nonempty stable⟩
          else throw unsupportedNamespace
        else throw (unsupported "ddl_empty_table" "Zero-column tables require another catalog representation")
      else if valid : userColumn column then
        if conditional : ifExists = true then return ⟨catalog, by rw [form, conditional]; exact .dropColumnMissing resolved valid present⟩
        else throw (invalid "ddl_missing_column" s!"Column '{column}' does not exist")
      else throw (invalid "ddl_system_column" s!"'{column}' is a system column")
    | _ => throw unsupportedNamespace
  | .createTable query =>
    requireName query.name
    if single : catalog.all (fun table => table.schema.isNone && table.exposeUnqualified) then
      if plain : plainDefinition query then
        match resolved : exposed catalog query.name with
        | [] =>
          if occupied : knownIndex catalog query.name then
            if ordinary : indexDestination query then
              if conditional : query.ifNotExists then
                return ⟨catalog, form.symm ▸ .createExistingIndex ordinary conditional resolved occupied⟩
              else throw (blocked (.create ordinary (Bool.eq_false_iff.mpr conditional) resolved occupied))
            else throw unsupportedNamespace
          if free : namespaceAvailable catalog query.name then
            if shape : TableWellFormed (createdTable query) then
              return ⟨catalog ++ [createdTable query], form.symm ▸ .create single plain free shape⟩
            else throw (invalid "ddl_definition" "The table has malformed columns or type declarations")
          else throw unsupportedNamespace
        | [table] =>
          if conditional : query.ifNotExists then
            return ⟨catalog, form.symm ▸ .createExisting single plain conditional resolved⟩
          else throw (invalid "ddl_duplicate_table" s!"Table '{query.name}' already exists")
        | _ => throw unsupportedNamespace
      else throw opaqueDDL
    else throw unsupportedNamespace
  | _ => throw opaqueDDL

def check (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (statement : Advanced.Statement) (fuel : Nat := 1024) (closedTargets : Bool := true) :
    Except Failure (Certificate profile catalog params statement) := do
  if fuel == 0 then throw exhausted
  let ⟨grammar⟩ ← (show Except Failure (PLift (actionError statement = none)) from
    match actionError statement with
    | none => .ok ⟨rfl⟩
    | some code => .error (invalid ("postgresql." ++ code) "Unrecognized partitioning strategy"))
  let ⟨before⟩ ← checkEnvironment profile catalog params
  if isolation : isolatedTables catalog then
    -- The initial-catalog dispatcher starts with a placeholder empty catalog.
    -- It must still consult pg_catalog and system-object protection.
    if closedTargets then
      if let some ⟨code,_⟩ := earlyFailure? catalog statement then
        throw (invalid ("postgresql." ++ code) "PostgreSQL rejects this table action before column processing")
    else if statement matches .dropTable _ _ true then throw opaqueDDL
    let result ← run catalog statement
    let ⟨after⟩ ← checkEnvironment profile result.val params
    return ⟨grammar, result.val, before.wellFormed, before.collations, before.supported, isolation,
      result.property, after.wellFormed, after.collations, after.supported⟩
  else throw (unsupported "ddl_dependencies" "Catalog names or nonliteral defaults need additional dependency evidence")

end SQLean.DDLContract
