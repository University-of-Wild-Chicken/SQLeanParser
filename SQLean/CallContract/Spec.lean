import SQLean.RoutineContract.Spec

namespace SQLean.CallContract
open Advanced SelectContract

def profileName := "sqlean-pg16-procedure-call-v0.1"

def Registry.wellFormed (reg : Registry) : Bool :=
  reg.searchPath.all RoutineContract.exactIdentifier && reg.searchPath.Nodup &&
    reg.definitions.all (fun r => r.schema.isSome && RoutineContract.headerSupported r) &&
    (reg.definitions.map (fun r => (r.schema, r.name, signature r))).Nodup

structure RegistryValid (profile : Profile) (catalog : Catalog) (reg : Registry) : Prop where
  inventory : reg.wellFormed = true
  definitions : ∀ r ∈ reg.definitions, RoutineContract.Certificate profile catalog r {registry := some reg}

/-- These expressions reach SetToDefault before routine lookup. AT TIME ZONE
passes the zone to timezone() first. The cast case uses the grammar's built-in
integer name, whose target lookup succeeds independently of user types. -/
def leadingDefault : Advanced.Expr → Bool
  | .setToDefault => true
  | .unary _ e | .collate e _ | .binary _ e _ | .pattern e .. | .regex e .. => leadingDefault e
  | .cast e ⟨.int,[]⟩ => leadingDefault e
  | .pgScalar .atTimeZone [_,.setToDefault] => true
  | .pgScalar .exponent (.setToDefault :: _) | .pgScalar .complement [.setToDefault]
  | .pgScalar (.escapedLike ..) (.setToDefault :: _) | .pgScalar (.similar ..) (.setToDefault :: _) => true
  | _ => false

def rejectsDefault (cmd : ProcedureCall) := cmd.arguments.head?.any leadingDefault

inductive ArgumentsValid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) :
    List Advanced.Expr → List ScalarInput → List Parameter → Prop where
  | nil : ArgumentsValid profile catalog params [] [] []
  | cons (allowed : operand arg = true)
      (type : ExprValidCore (QueryValid profile catalog params) params [] .empty arg t uses)
      (collation : ExprCollationValidCore (QueryValid profile catalog params) profile params [] .empty arg t coll)
      (tail : ArgumentsValid profile catalog params args inputs refs) :
      ArgumentsValid profile catalog params (arg :: args) (scalarInput arg t :: inputs) (uses ++ refs)

theorem ArgumentAnalysis.Fails.excludesArguments (bad : ArgumentAnalysis.Fails free args issue) :
    ¬ ArgumentsValid p catalog params args inputs uses := by
  intro valid
  induction bad generalizing inputs uses with
  | here _ excluded =>
    cases valid with
    | cons allowed _ _ _ => simp [excluded] at allowed
  | later _ _ ih =>
    cases valid with
    | cons _ _ _ tail => exact ih tail

inductive Valid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (reg : Registry) (cmd : ProcedureCall) : Routine → List Parameter → List OutputColumn → Prop where
  | invoke (first : rejectsDefault cmd = false) (arity : cmd.arguments.length ≤ 100) (environment : WellFormedEnvironment catalog params)
      (collations : CollationEnvironment profile catalog) (supported : SupportedEnvironment catalog params)
      (registry : RegistryValid profile catalog reg) (arguments : ArgumentsValid profile catalog params cmd.arguments inputs uses)
      (numbered : RoutineContract.nativeUses uses = true) (resolved : Resolved reg cmd inputs r)
      (procedure : r.result = .procedure) (result : RoutineContract.outputColumns? r = some cols) :
      Valid profile catalog params reg cmd r uses cols

structure Certificate (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (environment : Option Registry) (cmd : ProcedureCall) where
  registry : Registry
  supplied : environment = some registry
  definition : Routine
  uses : List Parameter
  output : List OutputColumn
  valid : Valid profile catalog params registry cmd definition uses output

theorem ArgumentAnalysis.Fails.excludesCall (bad : ArgumentAnalysis.Fails free cmd.arguments issue) :
    ¬ Nonempty (Certificate p catalog params env cmd) := by
  rintro ⟨cert⟩
  cases cert.valid with
  | invoke _ _ _ _ _ _ args _ _ _ _ => exact bad.excludesArguments args

theorem defaultHasNoCertificate (bad : rejectsDefault cmd = true) :
    ¬ Nonempty (Certificate p catalog params env cmd) := by
  rintro ⟨c⟩
  cases c.valid <;> simp_all

def dropProfileName := "sqlean-pg16-drop-routine-v0.1"

def rightKind (kind : DroppedRoutineKind) (r : Routine) : Bool :=
  match kind with
  | .routine => true
  | .procedure => r.result == .procedure
  | .function => r.result != .procedure

/-- Built-in, unqualified generic type spellings in the legacy registry profile. -/
def dropAlias (t : DataType) : DataType :=
  let alias : TypeName → TypeName := fun n => match n with
    | .named none "int2" => .smallInt | .named none "int4" => .int | .named none "int8" => .bigInt
    | .named none "bool" => .bool | .named none "float4" => .real | .named none "float8" => .doublePrecision
    | .named none "text" => .text | .named none "name" => .name | .named none "date" => .date
    | .named none "bytea" => .bytea | .named none "uuid" => .uuid | .named none "json" => .json
    | .named none "jsonb" => .jsonb | .named none "varbit" => .varbit
    | .named none "timetz" => .timeTZ | .named none "timestamptz" => .timestampTZ | other => other
  let base := alias t.name.scalarBase
  {t with name := if t.name.isArray then .array base else base}

def dropMatches (reg : Registry) (cmd : DropRoutine) : List Routine :=
  let types := cmd.types.filterMap (fun t => (RoutineContract.routineType (dropAlias t)).map ScalarType.unmodified)
  let inputs := (visible reg cmd.schema cmd.name types.length).filter (fun r => signature r == types)
  if cmd.kind == .function then inputs else
  let full := (visibleBy callSignature reg cmd.schema cmd.name types.length).filter
    (fun r => rightKind cmd.kind r && callSignature r == types)
  (inputs ++ full).eraseDups

def removeDefinition (reg : Registry) (r : Routine) : Registry :=
  {reg with definitions := reg.definitions.filter fun other =>
    !(other.schema == r.schema && other.name == r.name && signature other == signature r)}

inductive DropTransition (reg : Registry) (cmd : DropRoutine) : Option Routine → Registry → List OutputColumn → Prop where
  | drop (typed : cmd.types.all (fun t => RoutineContract.signatureType (dropAlias t)) = true) (resolved : dropMatches reg cmd = [r])
      (kind : rightKind cmd.kind r = true) (conditions : reg.dropConditions = some ⟨true, true⟩) :
      DropTransition reg cmd (some r) (removeDefinition reg r) []
  | skip (typed : cmd.types.all (fun t => RoutineContract.signatureType (dropAlias t)) = true) (absent : dropMatches reg cmd = [])
      (conditional : cmd.ifExists = true) : DropTransition reg cmd none reg []

structure DropCertificate (profile : Profile) (catalog : Catalog) (environment : Option Registry) (cmd : DropRoutine) where
  before : Registry
  supplied : environment = some before
  removed : Option Routine
  after : Registry
  validBefore : RegistryValid profile catalog before
  transition : DropTransition before cmd removed after []
  validAfter : RegistryValid profile catalog after

def CreationContext.wellFormed (c : CreationContext) : Bool :=
  c.namespaces.Nodup && c.namespaces.all RoutineContract.exactIdentifier &&
    c.writableSchemas.Nodup && c.writableSchemas.all c.namespaces.contains &&
    c.currentSchema.all c.namespaces.contains

def definitionMatches (reg : Registry) (r : Routine) : List Routine :=
  reg.definitions.filter fun old => old.schema == r.schema && old.name == r.name && signature old == signature r

private def nominalResult? (catalog : Catalog) (t : DataType) : Option (Option RelationIdentity) := do
  let .named schema n := t.name | none
  if n == "record" && (schema.isNone || schema == some "pg_catalog") then return none
  let [table] := catalog.filter (·.matchesReference n schema) | none
  return some table.identity

def compatibleResult (old fresh : RoutineResult) (catalog : Catalog := []) : Bool :=
  match old, fresh with
  | .procedure, .procedure | .voidFunction, .voidFunction => true
  | .scalar x, .scalar y | .setOf x, .setOf y =>
    match RoutineContract.routineType x, RoutineContract.routineType y with
    | some a, some b => a == b
    | none, none => (nominalResult? catalog x).any (fun a => nominalResult? catalog y == some a)
    | _, _ => false
  | _, _ => false

private def recordResult (r : Routine) : Bool :=
  match RoutineContract.effectiveResult r with
  | .procedure => true
  | .scalar ⟨.named schema "record",[]⟩ | .setOf ⟨.named schema "record",[]⟩ =>
    schema.isNone || schema == some "pg_catalog"
  | _ => false

def compatibleDeclaration (old fresh : Routine) (catalog : Catalog) : Bool :=
  old.defaults.length ≤ fresh.defaults.length &&
  compatibleResult (RoutineContract.effectiveResult old) (RoutineContract.effectiveResult fresh) catalog &&
  (!recordResult old || RoutineContract.outputColumns? old == RoutineContract.outputColumns? fresh)

def namesPreserved (old fresh : Routine) : Bool :=
  let previous := RoutineContract.inputArgs old
  let next := RoutineContract.inputArgs fresh
  previous.length == next.length && (previous.zip next).all
    (fun (a,b) => a.name.all (fun n => b.name == some n))

inductive InstallIn (catalog : Catalog) (ctx : CreationContext) (reg : Registry) (r : Routine) : Option Routine → Registry → Prop where
  | create (free : definitionMatches reg r = []) :
      InstallIn catalog ctx reg r none {reg with definitions := reg.definitions ++ [r]}
  | replace (found : definitionMatches reg r = [old]) (requested : r.replace = true)
      (owner : ctx.mayReplaceAll = true) (result : compatibleDeclaration old r catalog = true)
      (names : namesPreserved old r = true) :
      InstallIn catalog ctx reg r (some old) {reg with definitions := (removeDefinition reg old).definitions ++ [r]}

abbrev Install := InstallIn []

structure InstallCertificate (p : Profile) (catalog : Catalog) (ctx : CreationContext) (reg : Registry)
    (source : Routine) (atomic : Bool := false) where
  schema : Name
  resolved : source.schema.orElse (fun _ => ctx.currentSchema) = some schema
  contextValid : ctx.wellFormed = true
  writable : schema ∈ ctx.writableSchemas
  beforeValid : RegistryValid p catalog reg
  previous : Option Routine
  after : Registry
  transition : InstallIn catalog ctx reg {source with schema := some schema} previous after
  sourceValid : RoutineContract.Certificate p catalog source {registry := some after, atomic}
  afterValid : RegistryValid p catalog after

end SQLean.CallContract
