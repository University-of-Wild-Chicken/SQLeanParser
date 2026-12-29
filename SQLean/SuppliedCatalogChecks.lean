import SQLean.InitialCatalog.Administration
import SQLean.InitialCatalog.Foreign
import SQLean.InitialCatalog.Objects
import SQLean.RoutineContract.Spec
import SQLean.SchemaJson

/-! Early PostgreSQL 16 catalog checks from a table-only snapshot. Never
infer absence in another namespace from the application tables. -/
namespace SQLean.SuppliedCatalogChecks
open Advanced SelectContract
open Lean (Json toJson)

def profileName := "sqlean-pg16-catalog-checks-v0.1"

inductive Error where
  | limit | options | databaseSyntax | createLimit | layout | repeated | conflict | assignment | wrongKind
  deriving DecidableEq

def Error.state : Error → String
  | .limit | .createLimit => "22023"
  | .options | .databaseSyntax => "42601"
  | .layout => "42P17"
  | .repeated => "42701"
  | .conflict => "42P07"
  | .assignment => "42804"
  | .wrongKind => "42809"

def Error.message : Error → String
  | .limit | .createLimit => "Database connection limit must be at least -1"
  | .options => "Conflicting options or non-integer database connection limit"
  | .databaseSyntax => "Unrecognized, conflicting or malformed database options"
  | .layout => "A binary cast requires physically compatible source and target types"
  | .repeated => "Column specified more than once"
  | .conflict => "A relation with this name already exists in the creation schema"
  | .assignment => "No assignment cast for this integer default"
  | .wrongKind => "A view or index cannot be truncated"

def Error.conditions : Error → List String
  | .layout =>
    ["The search path resolves the declared types to the stock PostgreSQL 16.15 pg_catalog base types. Their lengths, pass-by-value flags and alignments match the pinned 64-bit server. The actor can create casts. No premise about the absence of an existing cast is used."]
  | .wrongKind =>
    ["The qualified pg_catalog and information_schema view and index names retain their stock PostgreSQL 16.15 kinds. Only the first TRUNCATE target is inspected."]
  | .limit | .options =>
    ["PostgreSQL 16.15 processes ALTER DATABASE flags before opening the target database row."]
  | .databaseSyntax | .createLimit =>
    ["PostgreSQL 16.15 processes database option syntax and limits before checking the target database or creation privilege."]
  | _ =>
    ["The creation namespace is public. The actor has CREATE privilege and uses stock PostgreSQL 16.15 types and assignment casts. No intervening event triggers, hooks or concurrent changes."]

/-- The raw integer token is limited to INT_MAX even for a negated
literal. DefElem duplicate checks come before the lower limit check. -/
private def flags (opts : List DatabaseOption) : Option Error := do
  guard (DatabaseContract.flagsOnly opts)
  if !(opts.map DatabaseContract.optionName).Nodup then return .options
  if opts.any (fun | .connectionLimit n => n < -2147483647 || n > 2147483647 | _ => false) then
    return .options
  guard (!DatabaseContract.validLimits opts)
  return .limit

/-- Direct database option errors are independent of the inventory.
Stored commands keep their existing invocation-time rules. -/
private def databaseProblem (cmd : DatabaseDDL) : Option Error :=
  match DatabaseContract.decodeCommand cmd with
  | .error "42601" =>
    match cmd.edit with
    | .alter opts => (flags opts).orElse (fun _ => some .databaseSyntax)
    | _ => some .databaseSyntax
  | .error "22023" => some (if cmd.edit matches .create _ then .createLimit else .limit)
  | _ => none

structure BinaryRefutation (a b : RoutineTargetType) where
  source : ConversionContract.TypeEntry
  target : ConversionContract.TypeEntry
  left : InitialCatalog.Objects.endpoint a = some source
  right : InitialCatalog.Objects.endpoint b = some target
  physical : ConversionContract.binaryCompatible source target = false

theorem BinaryRefutation.impossible (p : BinaryRefutation a b) (s : ConversionContract.State) :
    ¬ ConversionContract.MethodValid s p.source p.target .binary method proc := by
  intro valid
  cases valid with
  | binary _ layout _ => simp [p.physical] at layout

private def mismatch (a b : RoutineTargetType) : Option (BinaryRefutation a b) := do
  match left : InitialCatalog.Objects.endpoint a, right : InitialCatalog.Objects.endpoint b with
  | some x, some y =>
    if h : ConversionContract.binaryCompatible x y = false then
      return ⟨x,y,left,right,h⟩
    none
  | _,_ => none

private def wrongKind (t : TruncateTarget) : Bool :=
  match t.schema with
  | some "pg_catalog" =>
    InitialCatalog.Administration.indexes.contains t.name ||
      InitialCatalog.SystemRelations.descriptors.any (fun d => d.name == t.name && d.kind == "v")
  | some "information_schema" =>
    InitialCatalog.SystemRelations.informationViews.any (fun d => d.name == t.name && d.kind == "v")
  | _ => false

structure Finding where
  error : Error
  obligation : Option String := none

private def truncate (c : TruncateTable) : Option Finding := do
  guard (wrongKind c.first)
  match c.first.database with
  | none => return ⟨.wrongKind,none⟩
  | some db =>
    guard (TableNamespace.idOK db)
    return ⟨.wrongKind,some s!"The current database must be {db}. A different database fails cross-database resolution first."⟩

/-- Duplicate fields are checked before pg_class insertion. A bad default
is analyzed afterwards. Only a positive qualified binding can establish a
conflict. Absence of an application table does not rule out an index,
sequence, type or other occupant of the same name. -/
private def foreign (catalog : Advanced.Catalog) (c : ForeignTableContract.Cmd) : Option Finding := do
  let .create schema n false fs _ [] := c | none
  guard (schema.all (· == "public") && TableNamespace.idOK n && fs.length ≤ 1600)
  match InitialCatalog.Foreign.tableFailure c with
  | some "42701" =>
    guard (!decide (fs.map (·.name)).Nodup)
    return ⟨.repeated,none⟩
  | some "42804" =>
    if catalog.any (fun t => t.matchesReference n (some "public")) then
      return ⟨.conflict,none⟩
    return ⟨.assignment,some s!"The name {n} must be available for relation and row-type creation in public before PostgreSQL can analyze its column defaults."⟩
  | _ => none

inductive Refutes (catalog : Advanced.Catalog) : Advanced.Statement → Finding → Prop where
  | database (h : flags options = some problem) :
      Refutes catalog (.databaseDDL ⟨name,.alter options⟩) ⟨problem,none⟩
  | decoded (h : databaseProblem cmd = some problem) :
      Refutes catalog (.databaseDDL cmd) ⟨problem,none⟩
  | cast (p : BinaryRefutation a b) :
      Refutes catalog (.conversionDDL (.createCast a b .binary ctx)) ⟨.layout,none⟩
  | table (h : foreign catalog c = some f) : Refutes catalog (.foreignTable c) f
  | kind (h : truncate c = some f) : Refutes catalog (.truncate c) f

private def derive? (catalog : Advanced.Catalog) (body : Bool) :
    (s : Advanced.Statement) → Option {f // Refutes catalog s f}
  | .databaseDDL cmd =>
    if body then
      match cmd with
      | ⟨_,.alter opts⟩ =>
        match h : flags opts with
        | some _ => some ⟨_,.database h⟩
        | none => none
      | _ => none
    else
      match h : databaseProblem cmd with
      | some _ => some ⟨_,.decoded h⟩
      | none => none
  | .conversionDDL (.createCast a b .binary _) => do
    let proof ← mismatch a b
    return ⟨_,.cast proof⟩
  | .foreignTable c =>
    match h : foreign catalog c with
    | some _ => some ⟨_,.table h⟩
    | none => none
  | .truncate c =>
    match h : truncate c with
    | some _ => some ⟨_,.kind h⟩
    | none => none
  | _ => none

def relevant : Advanced.Statement → Bool
  | .databaseDDL ⟨_,.alter _⟩ | .databaseDDL ⟨_,.create _⟩ | .conversionDDL (.createCast _ _ .binary _)
  | .foreignTable (.create ..) | .truncate _ | .quotedRoutine .. => true
  | _ => false

private def plan? : Advanced.Statement → Option (Bool × Advanced.Statement)
  | .quotedRoutine d [cmd] => do
    guard (d.languages == ["sql"] && d.clauses.length == 2 && d.parsedBody.isNone &&
      d.source.any (fun s => s.second.isNone) && d.arguments.isEmpty && d.defaults.isEmpty &&
      d.typeColumns.isEmpty && d.writtenTypes.isEmpty && (d.result == .procedure || d.result == .voidFunction))
    return (true,cmd)
  | s => some (false,s)

private def tablesOnly (schema : String) : Bool :=
  match Json.parse schema >>= Json.getObj? with
  | .ok fields =>
    (fields.get? "tables").isSome &&
    fields.toList.all (fun (k,v) => k == "tables" || (k == "rawModeVariables" && v == Json.arr #[]))
  | _ => false

structure Certificate (schema : String) (s : Advanced.Statement) where
  supplied : tablesOnly schema = true
  catalog : Advanced.Catalog
  decoded : Advanced.decodeCatalogJson schema = .ok catalog
  environment : EnvironmentEvidence .basicV37 catalog []
  body : Bool
  command : Advanced.Statement
  site : plan? s = some (body,command)
  finding : Finding
  proof : Refutes catalog command finding

def check? (schema : String) (s : Advanced.Statement) : Option (Certificate schema s) := do
  if supplied : tablesOnly schema then
    match decoded : Advanced.decodeCatalogJson schema, site : plan? s with
    | .ok catalog, some (body,cmd) =>
      let f ← derive? catalog body cmd
      let .ok env := checkEnvironment .basicV37 catalog [] | none
      return ⟨supplied,catalog,decoded,env.down,body,cmd,site,f.val,f.property⟩
    | _,_ => none
  none

def Certificate.conditionalReport? (cert : Certificate schema s) : Option Json := do
  let f := cert.finding
  let obligations := f.obligation.toList ++
    if cert.body then ["Establish valid SQL registration and invoke the routine in the stated catalog."] else []
  guard (!obligations.isEmpty)
  return Json.mkObj [("kind",toJson "utility"),("profile",toJson profileName),
    ("stage",toJson (if cert.body then "sql-body" else "statement")),
    ("failurePhase",toJson (if cert.body then "invocation" else "catalog-check")),
    ("conditions",toJson f.error.conditions),("obligations",toJson obligations),
    ("status",toJson "invalid"),("diagnostic",Json.mkObj [
      ("code",toJson ("postgresql." ++ f.error.state)),("message",toJson f.error.message)])]

end SQLean.SuppliedCatalogChecks
