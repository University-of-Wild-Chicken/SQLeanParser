import SQLean.DDLContract.ForeignKeyRequirement
import SQLean.DDLContract.ParentRequirement
import SQLean.InitialCatalog.Relations
import SQLean.DDLContract.TableStorage
import SQLean.DefinitionPrerequisiteJson

namespace SQLean.DDLContract.CreationPrerequisites
open Advanced
open Lean (Json toJson)

def Defect.code : Defect → String
  | .defaultCheck => "ddl.check_default"
  | .defaultBound => "ddl.bound_default"
  | .repeatedParent => "ddl.repeated_parent"
  | .repeatedOverride => "ddl.repeated_override"
  | .temporaryParent => "ddl.temporary_parent"
  | .heapOption => "ddl.heap_option"
  | .heapValue => "ddl.heap_setting"
  | .columnRules => "ddl.column_rules"
  | .partitionRules => "ddl.partition_rules"
  | .boundShape => "ddl.bound_shape"
  | .physical => "ddl.storage_shape"
  | .binding => "ddl.field_binding"

def Defect.message : Defect → String
  | .defaultCheck => "DEFAULT cannot be a table check expression."
  | .defaultBound => "DEFAULT cannot be a list or range bound value."
  | .repeatedParent => "An inherited table appears more than once."
  | .repeatedOverride => "A typed table specifies the same column more than once."
  | .temporaryParent => "A temporary partition cannot reuse its parent's session-local name."
  | .heapValue => "The storage parameters cannot be applied to a stock PostgreSQL 16 heap."
  | .columnRules => "The column default, identity or generation clauses prevent table creation."
  | .boundShape => "The partition bound cannot describe a legal interval or hash bucket."
  | .physical => "The specified storage, compression or collation is unavailable for this declaration."
  | .binding => "The table fields cannot satisfy the partition key, generation expression or check."
  | .partitionRules => "The partition strategy, constraints or storage clauses prevent table creation."
  | .heapOption => "This option is unavailable on a stock PostgreSQL 16 heap."

def conditions := [
  "PostgreSQL 16.15 with the stock heap option inventory, a stable search path and no intervening DDL or event triggers.",
  "Lookup, permissions and existing names can fail first. These declaration checks do not select the first SQLSTATE."]

structure Report (source : String) (c : CreateTable) where
  input : DefinitionPrerequisites.Input
  decoded : DefinitionPrerequisites.decode source = some input
  consistent : input.coherent = true
  compact : input.data = .unspecified
  result : Option Defect
  inspected : defect c = result

def inspect? (source : String) (c : CreateTable) : Option (Report source c) := do
  match decoded : DefinitionPrerequisites.decode source with
  | none => none
  | some input =>
    match compact : input.data with
    | .unspecified =>
      if consistent : input.coherent then return ⟨input,decoded,consistent,compact,defect c,rfl⟩
      none
    | _ => none

theorem Report.excludes (r : Report source c) (bad : r.result = some issue) :
    ¬ Nonempty (TableStorage.Certificate p tables ps s st c) :=
  TableStorage.excludesCertificate (r.inspected.trans bad)

private def path (r : TableDefinitionRef) := r.schema.toList ++ [r.name]

private def sources (o : CreateTableOptions) : String × List TableDefinitionRef :=
  match o.origin with
  | .typed t => ("typed",[t])
  | .partition p _ => ("partition",[p])
  | .ordinary =>
    let copies := o.likeTable.toList.map Prod.fst ++
      o.declarations.filterMap (fun | .like r _ => some r | _ => none)
    ("ordinary",copies ++ o.inherits)

def Report.json (r : Report source c) : Json :=
  let failed := r.result.isSome
  let (origin,refs) := sources c.options
  let temp := c.options.persistence == .temporary || c.options.onCommit.isSome
  Json.mkObj [
    ("kind",toJson "table-prerequisites"),("stage",toJson "catalog-check"),
    ("target",toJson (c.schema.toList ++ [c.name])),("origin",toJson origin),
    ("guarded",toJson c.ifNotExists),("sources",toJson (refs.map path)),
    ("requiresTemporary",toJson temp),("accessMethod",toJson c.options.accessMethod),
    ("tablespace",toJson c.options.tablespace),("conditions",toJson conditions),
    ("obligations",toJson [
      Json.mkObj [("field",toJson "tableNamespace"),("type",toJson "TableNamespace.State")],
      Json.mkObj [("field",toJson "tableStorage"),("type",toJson "DDLContract.TableStorage.State")]]),
    ("status",toJson (if failed then "invalid" else "unsupported")),
    ("resolution",toJson (if failed then "declaration-refutation" else "registration"))]

open TableStorage

def parentConditions := [
  "The supplied PostgreSQL 16.15 tables cover all usable partition and inheritance parents, including temporary tables. No concurrent changes or event triggers intervene.",
  "Other relation names, type names and privileges are open. Earlier lookup or definition failures can change the first SQLSTATE."]

structure ParentFailure (source : String) (c : CreateTable) where
  tables : Catalog
  decoded : decodeCatalogJson source = .ok tables
  witness : Missing tables c

theorem ParentFailure.excludes (f : ParentFailure source c) {completed : Catalog}
    (covers : ∀ t ∈ completed, ∃ row ∈ f.tables, row.name = t.name) :
    ¬ Nonempty (TableStorage.Certificate p completed ps s st c) :=
  f.witness.excludesCompletion (fun t member _ => covers t member)

private def compactTables? (source : String) :
    Option {ts : Catalog // decodeCatalogJson source = .ok ts} := do
  let fields ← ((Json.parse source).bind Json.getObj?).toOption
  guard (fields.toList.all (fun (k,v) => k == "tables" || (k == "rawModeVariables" && v == .arr #[])))
  match decoded : decodeCatalogJson source with
  | .error _ => none
  | .ok tables =>
    let .ok _ := SelectContract.checkEnvironment .basicV37 tables [] | none
    guard (tables.all fun t => TableNamespace.idOK t.name)
    return ⟨tables,decoded⟩

def missingParent? (source : String) (c : CreateTable) : Option (ParentFailure source c) := do
  guard (!(parents c).isEmpty)
  let ⟨tables,decoded⟩ ← compactTables? source
  (parents c).attach.findSome? fun ⟨r,required⟩ =>
    if TableNamespace.idOK r.ref.name && r.ref.schema != some "pg_catalog" &&
        !InitialCatalog.relationNames.contains r.ref.name then
      if absent : ¬ ∃ t ∈ tables, t.name = r.ref.name then
        some ⟨tables,decoded,r,required,absent⟩
      else none
    else none

def ParentFailure.json (f : ParentFailure source c) (report : Report source c) : Json :=
  let r := f.witness.parent
  let kind := match r with | .partition _ => "partition" | .inherited _ => "inheritance"
  report.json.setObjVal! "status" (toJson "invalid")
    |>.setObjVal! "resolution" (toJson "parent-refutation")
    |>.setObjVal! "missingParent" (toJson (path r.ref))
    |>.setObjVal! "parentKind" (toJson kind)
    |>.setObjVal! "conditions" (toJson parentConditions)

def referenceConditions := [
  "The supplied PostgreSQL 16.15 tables cover every possible foreign-key target with its live user columns, including temporary and partitioned tables. No intervening DDL or event triggers.",
  "Schemas, visibility, indexes, types and privileges may affect the first error. No specific SQLSTATE is asserted."]

structure ReferenceFailure (source : String) (c : CreateTable) where
  tables : Catalog
  decoded : decodeCatalogJson source = .ok tables
  witness : MissingReference tables c

theorem ReferenceFailure.excludes (f : ReferenceFailure source c) {completed : Catalog}
    (coverage : coversTargets f.tables completed f.witness.request.target.name) :
    ¬ Nonempty (TableStorage.Certificate p completed ps s st c) :=
  f.witness.excludesCompletion coverage

def missingReference? (source : String) (c : CreateTable) : Option (ReferenceFailure source c) := do
  guard (TableNamespace.idOK c.name && !(foreignKeys c).isEmpty)
  if fresh : c.ifNotExists = false then
    let ⟨tables,decoded⟩ ← compactTables? source
    guard (tables.all (fun t => t.columns.all (fun col => userColumn col.name)))
    (foreignKeys c).attach.findSome? fun ⟨r,written⟩ => do
      guard (TableNamespace.idOK r.target.name &&
        !r.target.name.startsWith "pg_" && !InitialCatalog.relationNames.contains r.target.name &&
        r.target.schema.all (fun s => TableNamespace.idOK s && !s.startsWith "pg_" && s != "information_schema"))
      -- Only an attribute-level refusal assumes the requested keys are user columns.
      guard (!tables.any (·.name == r.target.name) || r.keyNames.all userColumn)
      if external : r.target.name ≠ c.name then
        if absent : ¬ ∃ t ∈ tables, r.candidate t = true then
          some ⟨tables,decoded,r,written,fresh,external,absent⟩
        else none
      else none
  else none

def ReferenceFailure.diagnostic (f : ReferenceFailure source c) : SelectContract.Diagnostic :=
  if f.tables.any (·.name == f.witness.request.target.name) then
    ⟨"ddl.reference_columns","No listed table with the referenced name has all the requested key columns."⟩
  else
    ⟨"ddl.reference_table","The supplied tables omit a distinct foreign-key target."⟩

def ReferenceFailure.json (f : ReferenceFailure source c) (report : Report source c) : Json :=
  let r := f.witness.request
  report.json.setObjVal! "status" (toJson "invalid")
    |>.setObjVal! "resolution" (toJson "foreign-key-refutation")
    |>.setObjVal! "localColumns" (toJson r.localNames)
    |>.setObjVal! "referencedTable" (toJson (path r.target))
    |>.setObjVal! "referencedColumns" (toJson r.keyNames)
    |>.setObjVal! "obstruction" (toJson f.diagnostic.code)
    |>.setObjVal! "obligations" (.arr #[])
    |>.setObjVal! "conditions" (toJson referenceConditions)

end SQLean.DDLContract.CreationPrerequisites
