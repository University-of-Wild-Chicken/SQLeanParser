import SQLean.ConversionContract.Spec

namespace SQLean.LanguageRoutineContract
open Advanced

def profileName := "sqlean-pg16-language-routines-v0.1"

structure TypeBinding where
  oid : Nat
  schema : Name
  name : Name
  usage : Bool
  ordinary : Bool
  arrayOid : Option Nat
  /-- PL/pgSQL record storage, including record and domains over row types.
  An older snapshot without type-kind information leaves this unknown. -/
  composite : Option Bool := none
  deriving Repr, BEq, DecidableEq, Inhabited

structure Language where
  name : Name
  oid : Nat
  trusted : Bool
  usage : Bool
  validator : Nat
  inlineHandler : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

structure Identity where
  schema : Name
  name : Name
  args : List Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Each present symbol has a PostgreSQL V1 function information record in
a loadable, ABI-compatible library. Negative observations are separate. -/
structure Library where
  spelling : String
  symbols : List String
  absentSymbols : List String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Positive pg_class and pg_attribute facts for declaration-time PL/pgSQL
lookups. Only live attributes of relations with a composite row type may
be supplied. An omitted relation or column gives no negative evidence. -/
structure DeclarationRelation where
  schema : Name
  name : Name
  rowType : Nat
  columns : List (Name × Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  actor : Name
  superuser : Bool
  creationSchema : Name
  schemas : List Name
  createSchemas : List Name
  searchPath : List Name
  types : List TypeBinding
  languages : List Language
  closedLanguages : List Name
  existing : List Identity
  closedRoutines : List Name
  internalSymbols : List String
  absentInternal : List String
  libraries : List Library
  absentLibraries : List String
  /-- Concrete namespace identified by pg_my_temp_schema() in this backend.
  The initial catalog alone may use pg_temp for a freshly allocated namespace. -/
  temporarySchema : Option Name := none
  checkFunctionBodies : Bool := true
  /-- All types in every namespace of searchPath are present, including their array types. -/
  closedTypes : Bool := false
  /-- If supplied, every pg_class name in the effective search path (including hidden names). -/
  visibleRelations : Option (List (Name × Name)) := none
  declarationRelations : List DeclarationRelation := []
  /-- Enable the creation-stage SQL validator on catalog-aware requests. -/
  registerSql : Bool := false
  /-- Optional closed inventories used by GUC role and text search hooks. -/
  configurationRoles : Option (List Name) := none
  textSearchConfigs : Option (List Name) := none
  /-- Resolved OID of pg_catalog.plpgsql_validator(oid) in this installation. -/
  plpgsqlValidator : Option Nat := none
  /-- Declared type OID to get_base_element_type-or-self for TRANSFORM FOR TYPE. -/
  transformTypeIds : List (Nat × Nat) := []
  transforms : List (Nat × Nat) := []
  closedTransforms : Bool := false
  /-- Initial-cluster projection only. A zero result OID denotes allocation
  of the fresh, previously undefined shell named by shellResult?. -/
  freshShellTypes : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

private def declarationRelationOk (s : State) (r : DeclarationRelation) : Bool :=
  s.visibleRelations.any (·.contains (r.schema,r.name)) &&
  s.types.any (fun t => t.oid == r.rowType && t.schema == r.schema &&
    t.name == r.name && t.ordinary && t.composite == some true) &&
  (r.columns.map Prod.fst).Nodup &&
  r.columns.all (fun (n,oid) => ConversionContract.nameOk n &&
    s.types.any (fun t => t.oid == oid && t.ordinary))

def legal (s : State) : Bool :=
  ConversionContract.nameOk s.actor && s.schemas.Nodup && s.schemas.contains s.creationSchema &&
  s.temporarySchema.all (fun n => (n == "pg_temp" || n.startsWith "pg_temp_") && s.schemas.contains n) &&
  s.createSchemas.all s.schemas.contains && s.searchPath.Nodup && s.searchPath.all s.schemas.contains &&
  s.visibleRelations.all (fun names => names.all (fun t => s.searchPath.contains t.1)) &&
  (s.declarationRelations.map (fun r => (r.schema,r.name))).Nodup &&
  s.declarationRelations.all (declarationRelationOk s) &&
  (s.types.map (·.oid)).Nodup && (s.types.map (fun t => (t.schema,t.name))).Nodup &&
  s.types.all (fun t => s.schemas.contains t.schema && ConversionContract.oidOk t.oid) &&
  (s.languages.map (·.oid)).Nodup && (s.languages.map (·.name)).Nodup &&
  s.languages.all (fun l => ConversionContract.oidOk l.oid && ConversionContract.nameOk l.name) &&
  (s.existing.map (fun i => (i.schema,i.name,i.args))).Nodup &&
  (s.internalSymbols ++ s.absentInternal).Nodup &&
  (s.libraries.map (·.spelling) ++ s.absentLibraries).Nodup &&
  s.libraries.all (fun l => (l.symbols ++ l.absentSymbols).Nodup) &&
  (s.transformTypeIds.map Prod.fst).Nodup && s.transforms.Nodup

structure Attributes where
  volatility : String := "v"
  strict : Bool := false
  securityDefiner : Bool := false
  leakproof : Bool := false
  parallelSafety : String := "u"
  cost : Nat := 1
  rows : Nat := 0
  costScale : Nat := 0
  rowsScale : Nat := 0
  configuration : Option (List String) := none
  deriving Repr, BEq, DecidableEq, Inhabited

structure ParameterLayout where
  allTypes : List Nat
  modes : List String
  variadic : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

structure ProcRow extends Identity, Attributes where
  parameterLayout : Option ParameterLayout := none
  argumentNames : Option (List Name) := none
  owner : Name
  kind : String
  language : Nat
  result : Nat
  setResult : Bool
  source : String
  binary : Option String
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Error where | sql (code : String) | outside (rule : String) deriving Repr, BEq

def authorized (s : State) (l : Language) := s.superuser || (l.trusted && l.usage)

def findLanguage (s : State) (n : Name) : Except Error Language :=
  match s.languages.find? (·.name == n) with
  | some l => if authorized s l then .ok l else .error (.sql "42501")
  | none => if s.closedLanguages.contains n then .error (.sql "42704") else .error (.outside "language")

/-- pg_temp is a session alias. An absent binding may mean that PostgreSQL
will allocate a namespace, so its absence does not imply SQLSTATE 3F000. -/
def creationNamespace (s : State) : Option Name → Except Error Name
  | none => .ok s.creationSchema
  | some "pg_temp" => match s.temporarySchema with
    | some ns => .ok ns
    | none => .error (.outside "session temporary namespace")
  | some ns => .ok ns

/-- PostgreSQL runs typmodin during type lookup, even though pg_proc stores
only the resulting OID. An array uses the element's typmodin. The raw
catalog spelling pg_catalog.interval takes a range mask, unlike INTERVAL(p). -/
private def checkModifiers (base : TypeBinding) (head : TypeName)
    (items : List Advanced.Expr) : Except Error Unit := do
  if items.isEmpty then return
  if (head matches .named ..) && base.name == "interval" then
    throw (.outside "raw interval range mask")
  if base.schema == "pg_catalog" &&
      [16,17,18,19,20,21,23,25,26,114,700,701,1082,1790,2950,3802].contains base.oid then
    throw (.sql "42601")
  match ConversionContract.checkTypeModifiers (some base.schema) base.name "" items with
  | .ok () => return
  | .error (.sql code) => throw (.sql code)
  | .error .outside => throw (.outside "type modifier")

private def typeWithModifiers (s : State) (t : DataType) (items : List Advanced.Expr)
    (allowedPseudo : List Nat) : Except Error Nat := do
  let head := t.name.scalarBase
  let normalized := match head with | .intervalRange _ => TypeName.interval | _ => head
  let some (ns,n) := ConversionContract.typeName normalized | throw (.outside "type name")
  -- These constructors denote unqualified GenericType spellings in gram.y
  -- (PG16), unlike INTEGER or BIT VARYING which use SystemTypeName.
  -- Explicitly qualified types retain their namespace through .named.
  let ns := match t.name.scalarBase with
    | .text | .name | .date | .uuid | .json | .jsonb | .bytea => none
    | _ => ns
  unless ns.all s.searchPath.contains do throw (.outside "type namespace usage")
  let some base := (ns.map List.singleton |>.getD s.searchPath).findSome? (fun schema =>
    s.types.find? fun ty => ty.schema == schema && ty.name == n) |
      throw (if s.closedTypes && ConversionContract.nameOk n then .sql "42704" else .outside "type lookup")
  let ty ← if t.name.isArray then do
    if base.arrayOid.isNone && s.closedTypes then throw (.sql "42704")
    let some a := base.arrayOid.bind (fun id => s.types.find? (·.oid == id)) | throw (.outside "array type")
    pure a
    else pure base
  checkModifiers base head items
  unless ty.usage || s.superuser do throw (.sql "42501")
  unless ty.ordinary || allowedPseudo.contains ty.oid do throw (.outside "pseudo-type")
  return ty.oid

def typeOid (s : State) (t : DataType) (allowedPseudo : List Nat := []) : Except Error Nat :=
  typeWithModifiers s t (ConversionContract.modifierExprs {t with name := t.name.scalarBase}) allowedPseudo

/-- A failed lookup for the base name precedes any array or modifier
lookup. Closed registrations report a missing type in either case. -/
theorem typeOid_absent {s : State} {t : DataType} {ns : Option Name} {n : Name}
    (base : t.name.scalarBase = .named ns n)
    (path : ns.all s.searchPath.contains = true)
    (closed : s.closedTypes = true) (ok : ConversionContract.nameOk n = true)
    (absent : (ns.map List.singleton |>.getD s.searchPath).findSome? (fun schema =>
      s.types.find? fun ty => ty.schema == schema && ty.name == n) = none) :
    typeOid s t = .error (.sql "42704") := by
  simp [typeOid,typeWithModifiers,base,ConversionContract.typeName,path,closed,ok,absent]
  rfl

/-- Keep written typmods at the point PostgreSQL visits the corresponding
argument. A later malformed typmod must not mask an earlier missing type. -/
private def signatureTypeOid (s : State) (r : RoutineDeclaration) (pos : RoutineTypePosition)
    (t : DataType) (pseudo : List Nat) : Except Error Nat := do
  let some written := r.writtenTypes.lookup pos | return ← typeOid s t pseudo
  let (spelling,items) ← match written with
    | .named w => pure (w, ConversionContract.modifierExprs w.base)
    | .modified w items [] => do
      unless w.base.modifierValues.isEmpty && !items.isEmpty do throw (.outside "type modifier shape")
      pure (w,items)
    | _ => throw (.outside "qualified or column-referenced type")
  unless spelling.lookupType == t do throw (.outside "signature type position")
  let oid ← typeWithModifiers s t items pseudo
  if spelling.setOf then throw (Error.sql "42P13")
  return oid

def attrKey : RoutineProperty → String
  | .volatility _ => "volatility" | .strict _ => "strict" | .security _ => "security"
  | .leakproof _ => "leakproof" | .parallelSafety _ => "parallel" | .cost _ => "cost"
  | .rows _ => "rows" | .support _ => "support" | .config _ => "set"

def amount (n : String) : Except Error Nat := do
  let some i := (n.dropPrefix "+").toString.toInt? | throw (.outside "float4 planner estimate")
  if i ≤ 0 then throw (.sql "22023")
  if i > 16777216 then throw (.outside "float4 rounding")
  return i.toNat

/-- The planner stores single-precision values. Inside the six significant
decimal digit round-trip range, the shortest printed value represents the
same decimal number. Store the coefficient and scale instead of rounding
fractional estimates to a natural number. -/
def estimate (literal : String) : Except Error (Nat × Nat) := do
  let spelling := (literal.dropPrefix "+").toString
  if let [whole,frac] := spelling.splitOn "." then
    unless whole.toList.all Char.isDigit && frac.toList.all Char.isDigit && frac.length ≤ 30 do
      throw (.outside "float4 decimal syntax")
    let some n := (whole ++ frac).toNat? | throw (.outside "float4 decimal syntax")
    if n == 0 then throw (.sql "22023")
    if n > 999999 then throw (.outside "float4 rounding")
    return (n,frac.length)
  return (← amount literal,0)

private def insertSetting (settings : List String) (key value : String) : List String :=
  let keyStart := key ++ "="
  if settings.any (·.startsWith keyStart) then
    settings.map (fun item => if item.startsWith keyStart then keyStart ++ value else item)
  else settings ++ [keyStart ++ value]

private def simpleName (name : String) : Bool :=
  ConversionContract.nameOk name && name.toList.all (fun c => c.isLower || c.isDigit || c == '_') &&
    name.toList.head?.any (fun c => c.isLower || c == '_')

/-- These spellings unconditionally require quote_identifier quoting, so
no keyword classification is needed. Embedded quotes are doubled. -/
private def quotedSetting (v : ConfigValue) : Except Error String := do
  let .text name := v | throw (.outside "library name spelling")
  if name.toList.head?.any (fun c => c.isLower || c == '_') &&
     name.toList.all (fun c => c.isLower || c.isDigit || c == '_') then
    throw (.outside "library name keyword")
  return "\"" ++ name.replace "\"" "\"\"" ++ "\""

/-- The role setting is positive only for a superuser choosing itself.
The text search inventory is the effective search path at entry. For
other visible roles, SET permissions need additional information. -/
def installedSetting (s : State) (l : Language) (key value : String) : Bool :=
  s.superuser && ((l.oid == 14 && l.name == "sql" && s.registerSql) ||
    (l.name == "plpgsql" && l.validator != 0 && s.plpgsqlValidator == some l.validator)) &&
  match key with
  | "role" => value == s.actor && s.configurationRoles.any (·.contains value)
  | "default_text_search_config" => s.textSearchConfigs.any (·.contains value)
  | _ => false

private def messageLevel (value : String) : Bool :=
  ["debug5","debug4","debug3","debug2","debug1","debug","log","info","notice","warning","error"].contains value.toLower

/-- These checks run while constructing proconfig, even when validators
are disabled. Only canonical unsigned decimal inputs use base kB here. -/
private def invalidScalarSetting (r : RoutineDeclaration) (l : Language) : Bool := Id.run do
  unless ["plpgsql","sql"].contains l.name do return false
  let [.config (.set key (some v))] := r.properties | return false
  if key.toLower == "client_min_messages" then
    return simpleName v.toLower && !messageLevel v
  unless key.toLower == "work_mem" && v.length ≤ 10 &&
      (v == "0" || !v.startsWith "0") && v.toList.all Char.isDigit do return false
  return v.toNat?.any fun n => n < 64 || n > 2147483647

/-- Search-path and date changes require the opt-in SQL registration
profile's independent body check in the resulting environment. -/
def configure (s : State) (l : Language) (settings : List String) (edit : PersistentEdit) :
    Except Error (List String) := do
  let sql := l.oid == 14 && s.registerSql
  if let .configuration (.assign .implicit [name] (.values values)) := edit then
    unless sql do throw (.outside "routine configuration edit")
    if name.toLower == "datestyle" then
      let [.text style,.text ordering] := values | throw (.outside "DateStyle syntax")
      unless ["iso","sql","postgres","german"].contains style.toLower &&
        ["dmy","mdy","ymd"].contains ordering.toLower do throw (.outside "DateStyle values")
      return insertSetting settings "DateStyle" (style ++ ", " ++ ordering)
    if name.toLower == "local_preload_libraries" then
      return insertSetting settings "local_preload_libraries" (String.intercalate ", " (← values.mapM quotedSetting))
    throw (.outside "routine configuration list")
  let .set name (some value) := edit | throw (.outside "routine configuration edit")
  let key := name.toLower
  match key with
  | "work_mem" =>
    let digits := value.toList.takeWhile Char.isDigit
    let some n := (String.ofList digits).toNat? | throw (.outside "work_mem syntax")
    let factor ← match (value.drop digits.length).toString with
      | "" | "kB" => pure 1
      | "MB" => pure 1024
      | "GB" => pure 1048576
      | _ => throw (.outside "work_mem units")
    if digits.length > 1 && digits.head? == some '0' then throw (.outside "work_mem leading zero")
    if n * factor < 64 || n * factor > 2147483647 then throw (.outside "work_mem bounds")
  | "client_min_messages" =>
    unless messageLevel value do
      throw (.outside "client_min_messages setting")
  | "extra_float_digits" =>
    unless sql && value.toInt?.any (fun i => i ≥ -15 && i ≤ 3) do throw (.outside "extra_float_digits setting")
  | "search_path" =>
    unless sql && value == "pg_catalog" do throw (.outside "routine search_path")
  | "role" =>
    unless value != "none" && simpleName value &&
        (installedSetting s l key value || (s.actor != value &&
          s.configurationRoles.any (fun names => !names.contains value))) do
      throw (.outside "role setting")
  | "default_text_search_config" =>
    unless simpleName value && (installedSetting s l key value ||
        s.textSearchConfigs.any (fun names => !names.contains value)) do
      throw (.outside "text search configuration")
  | "transaction_read_only" =>
    unless ["true","false","on","off","1","0","yes","no"].contains value.toLower do
      throw (.outside "transaction_read_only value")
  | _ => throw (.outside "routine configuration")
  return insertSetting settings key value

private def readAttributes (s : State) (r : RoutineDeclaration) (l : Language) : Except Error Attributes := do
  let setResult := r.result matches .setOf _ | .table _
  let mut a : Attributes := {cost := if [12,13].contains l.oid then 1 else 100, rows := if setResult then 1000 else 0}
  for p in r.properties do
    match p with
    | .volatility v =>
      let some code := [("volatile","v"),("stable","s"),("immutable","i")].lookup v | throw (.outside "volatility")
      a := {a with volatility := code}
    | .strict v => a := {a with strict := v}
    | .security d => a := {a with securityDefiner := d}
    | .leakproof b =>
      if b && !s.superuser then throw (.sql "42501")
      a := {a with leakproof := b}
    | .parallelSafety v =>
      let some code := [("unsafe","u"),("safe","s"),("restricted","r")].lookup v | throw (.sql "42601")
      a := {a with parallelSafety := code}
    | .cost v =>
      let (n,scale) ← estimate v
      a := {a with cost := n, costScale := scale}
    | .rows v =>
      let (n,scale) ← estimate v
      a := {a with rows := n, rowsScale := scale}
    | .config edit =>
      let settings ← configure s l (a.configuration.getD []) edit
      a := {a with configuration := some settings}
    | .support fn =>
      if s.superuser && fn.database.isNone && fn.schema.isNone && ConversionContract.nameOk fn.name &&
          s.closedRoutines.contains fn.name && !s.existing.any (·.name == fn.name) then
        throw (.sql "42883")
      throw (.outside "routine support")
  return a

def tableColumns (r : RoutineDeclaration) : List (Name × DataType) :=
  match r.result with | .table columns => columns | _ => []

def storedArgumentNames (r : RoutineDeclaration) : Option (List Name) :=
  let names := (r.arguments.map (·.name)) ++ (tableColumns r).map (fun c => some c.1)
  if names.any Option.isSome then some (names.map fun n => n.getD "") else none

/-- pg_type_d.h's two disjoint polymorphic families. A range or multirange
result additionally needs a range or multirange argument in its family. -/
def simpleFamily : List Nat := [2283,2277,2776,3500,3831,4537]
def compatibleFamily : List Nat := [5077,5078,5079,5080,4538]

def determinedByInputs (inputs : List Nat) (result : Nat) : Bool :=
  let family := if simpleFamily.contains result then simpleFamily else
    if compatibleFamily.contains result then compatibleFamily else []
  let ranges := [3831,4537,5080,4538]
  family.isEmpty || inputs.any fun oid =>
    family.contains oid && (!ranges.contains result || ranges.contains oid)

private def modeCode : RoutineMode → String
  | .input => "i" | .output => "o" | .inout => "b" | .variadic => "v"

structure Parameters where
  inputs : List Nat
  outputs : List Nat
  layout : Option ParameterLayout

/-- Only IN, INOUT and VARIADIC enter the identity. The full mode vector and
all argument OIDs are stored together when any mode is not IN. -/
def parameters (s : State) (r : RoutineDeclaration) : Except Error Parameters := do
  let pl := r.languages == ["plpgsql"]
  let sql := r.languages == ["sql"] || (r.language.isNone && r.hasInlineBody)
  let pseudo := if pl || sql then 2249 :: (simpleFamily ++ compatibleFamily)
    else if r.languages == ["internal"] then [2275,2281,2283]
    -- A C input function can receive cstring. A record argument,
    -- internal pointers and polymorphic slots use their own pg_type OIDs.
    else if s.freshShellTypes && r.languages == ["c"] then [2249,2275,2281,2283,3500] else []
  let mut args := #[]
  let mut outputs := #[]
  let mut allTypes := #[]
  let mut modes := #[]
  let mut variadic := 0
  let mut inputNames := #[]
  let mut outNames := #[]
  for (a,i) in r.arguments.zipIdx do
    let id ← signatureTypeOid s r (.argument i) a.type pseudo
    if let some n := a.name then
      if a.mode != .output then
        if inputNames.contains n then throw (.sql "42P13")
        inputNames := inputNames.push n
      if a.mode == .output || a.mode == .inout then
        if outNames.contains n then throw (.sql "42P13")
        outNames := outNames.push n
    if a.mode != .output then
      if variadic != 0 then throw (Error.sql "42P13")
      args := args.push id
    if a.mode == .variadic then
      if id == 2277 then variadic := 2283
      else if id == 5078 then variadic := 5077
      else
        if [16,17,19,20,21,23,25,26,700,701,1042,1043,1082,1083,1114,1184,1186,1700,2950,3802].contains id then
          throw (Error.sql "42P13")
        let some t := s.types.find? (fun x => x.arrayOid == some id)
          | throw (.outside "variadic array element")
        variadic := t.oid
    if a.mode == .output || a.mode == .inout then outputs := outputs.push id
    allTypes := allTypes.push id
    modes := modes.push (modeCode a.mode)
  let cols := tableColumns r
  if !cols.isEmpty && !outputs.isEmpty then throw (.sql "42601")
  for ((col,t),i) in cols.zipIdx do
    let id ← signatureTypeOid s r (.tableColumn i) t pseudo
    if outNames.contains col then throw (.sql "42P13")
    outNames := outNames.push col
    outputs := outputs.push id
    allTypes := allTypes.push id
    modes := modes.push "t"
  if args.size > 100 then throw (.sql "54023")
  if pl && s.checkFunctionBodies then
    unless (r.arguments.filterMap (·.name) ++ cols.map Prod.fst).Nodup do throw (Error.sql "42P13")
    -- The PG16 validator does not substitute a concrete input for this pseudo-type.
    if args.contains 4538 then throw (.sql "0A000")
  if sql && s.checkFunctionBodies && args.contains 2249 then throw (Error.sql "42P13")
  let layout := if modes.all (· == "i") then none else some (ParameterLayout.mk allTypes.toList modes.toList variadic)
  return ⟨args.toList,outputs.toList,layout⟩

/-- The declaration position is one-based. OUT parameters occupy positions
but do not consume entries in pg_proc.proargdefaults. -/
structure InputDefault where
  position : Nat
  typeOid : Nat
  value : String
  deriving Repr, BEq, DecidableEq

/-- Stock literal conversions for INTERNAL declarations. Bounded whole
numbers are exact in all three target types. Limit decimal input to
short, unsigned finite values and container input to empty constructors.
The value retains the source literal before the assignment cast. -/
private def internalLiteral? (oid : Nat) : Advanced.Expr → Option String
  | .literal (.bool b) => if oid == 16 then some (toString b) else none
  | .literal (.int n) => do
    guard ([20,23,701].contains oid && n >= 0 && n <= 2147483647)
    return toString n
  | .decimal v => do
    let [whole,fraction] := v.splitOn "." | none
    guard (oid == 701 && v.length <= 16 && !whole.isEmpty && !fraction.isEmpty &&
      whole.toList.all Char.isDigit && fraction.toList.all Char.isDigit)
    return v
  | .literal (.text v) => do
    guard ((oid == 25 && !v.toList.contains '\u0000') ||
      (v == "{}" && [1009,3802].contains oid))
    return v
  | _ => none

/-- Defaults form a suffix of the input positions, including VARIADIC.
Resolve the written type at each position before considering the literal.
The initial catalog supplies the built-in types and assignment casts. -/
def internalDefaults? (s : State) (r : RoutineDeclaration) : Option (List InputDefault) := do
  guard (s.freshShellTypes && r.languages == ["internal"] && r.typeColumns.isEmpty &&
    r.result != .procedure)
  let inputs := r.arguments.zipIdx.filterMap fun (a,i) =>
    if a.mode == .output then none else some i
  guard (r.defaults.map Prod.fst == inputs.drop (inputs.length - r.defaults.length))
  r.defaults.mapM fun (i,value) => do
    let a ← r.arguments[i]?
    let oid ← (signatureTypeOid s r (.argument i) a.type []).toOption
    return ⟨i + 1,oid,← internalLiteral? oid value⟩

/-- C functions in the initialized database can also declare input
defaults before their OUT columns. Retain the input position, target
OID and original literal. A NULL or integer accepted here is assigned
only to a known built-in scalar, never an arbitrary domain or shell. -/
def objectDefaults? (s : State) (r : RoutineDeclaration) : Option (List InputDefault) := do
  guard (s.freshShellTypes && r.languages == ["c"] && r.typeColumns.isEmpty &&
    r.result != .procedure && r.arguments.all (fun a => a.mode == .input || a.mode == .output))
  let inputs := r.arguments.zipIdx.filterMap fun (a,i) => if a.mode == .input then some i else none
  guard (r.defaults.map Prod.fst == inputs.drop (inputs.length - r.defaults.length))
  r.defaults.mapM fun (i,value) => do
    let a ← r.arguments[i]?
    let oid ← (signatureTypeOid s r (.argument i) a.type []).toOption
    guard ([16,20,23,25,26].contains oid)
    let literal ← match value with
      | .null => some "NULL"
      | .literal (.int n) => if oid == 26 && n ≤ 2147483647 then some (toString n) else internalLiteral? oid value
      | _ => internalLiteral? oid value
    return ⟨i + 1,oid,literal⟩

/-- In other catalogs retain the single trailing int4 default for
all-input internal and PL/pgSQL signatures. -/
private def literalDefault (s : State) (r : RoutineDeclaration) : Bool := Id.run do
  if (internalDefaults? s r).isSome || (objectDefaults? s r).isSome then return true
  unless r.arguments.all (·.mode == .input) do return false
  unless r.languages == ["internal"] ||
      (r.languages == ["plpgsql"] && r.typeColumns.isEmpty && r.writtenTypes.isEmpty) do return false
  let [(i,.literal (.int n))] := r.defaults | return false
  let some a := r.arguments[i]? | return false
  unless i + 1 == r.arguments.length && n >= 0 && n <= 2147483647 do return false
  return (signatureTypeOid s r (.argument i) a.type []).toOption == some 23

/-- PostgreSQL can allocate a scalar or SETOF shell result for an
internal or C declaration. Missing argument types cannot take this path.
The identity is a fresh binding, not a guessed physical OID. -/
def shellResult? (s : State) (r : RoutineDeclaration) : Option Name := do
  guard (s.freshShellTypes && s.closedTypes && s.superuser &&
    (r.languages == ["internal"] || r.languages == ["c"]))
  guard (s.searchPath == ["pg_catalog","public"] && s.creationSchema == "public" &&
    s.createSchemas.contains "public" && r.typeColumns.isEmpty)
  let t ← match r.result with
    | .scalar t | .setOf t => some t
    | _ => none
  -- If an array lookup failed because the named base is absent,
  -- ProcedureCreate receives the shell for the base name. The new
  -- pg_type row is undefined and has no array companion.
  let .named ns name := t.name.scalarBase | none
  guard (ns.all (· == "public") && ConversionContract.nameOk name &&
    !s.types.any (fun ty => ty.name == name && ns.all (· == ty.schema)))
  if let some written := r.writtenTypes.lookup .result then
    let .named w := written | none
    guard (!w.setOf && w.lookupType == t)
  return name

private def inputAndResult (s : State) (r : RoutineDeclaration) : Except Error (Parameters × Nat × Bool) := do
  let pl := r.languages == ["plpgsql"]
  let sql := r.languages == ["sql"] || (r.language.isNone && r.hasInlineBody)
  let argPseudo := if pl || sql then 2249 :: (simpleFamily ++ compatibleFamily) else []
  let resultPseudo := if pl || sql then [2278,2279,3838] ++ argPseudo
    else if r.languages == ["internal"] then
      if s.freshShellTypes && (r.arguments.filter fun a =>
          a.mode == .output || a.mode == .inout).length >= 2 then [2283,2249,2281]
      else if s.freshShellTypes then [2283,2281] else [2283]
    -- RECORD, INTERNAL, TRIGGER and the installed PL, FDW, index access
    -- method and TABLESAMPLE handlers. No invocation rights follow.
    else if s.freshShellTypes && r.languages == ["c"] then [2249,2281,2279,2280,3115,325,3310]
    else argPseudo
  unless (r.writtenTypes.map Prod.fst).Nodup do throw (.outside "duplicate written type")
  for (pos,_) in r.writtenTypes do
    let present : Bool := match pos with
      | .argument i => i < r.arguments.length
      | .result => (r.result matches .scalar _ | .setOf _)
      | .tableColumn i => i < (tableColumns r).length
    unless present do throw (.outside "signature type position")
  unless r.defaults.isEmpty || literalDefault s r do throw (.outside "external-language parameter defaults")
  let p ← parameters s r
  let implied : Option Nat := match p.outputs with
    | [] => none
    | [t] => some (if r.result == RoutineResult.procedure then 2249 else t)
    | _ => some 2249
  let set := r.result matches .table _ | .setOf _
  let result : Nat ← match r.result with
    | .procedure => pure (implied.getD 2278)
    | .voidFunction =>
      -- VOID is an unqualified type spelling. Do not apply the void
      -- validator's RETURN rules to a user-defined type shadowing it.
      let resolved := s.searchPath.findSome? fun ns => s.types.find? fun t => t.schema == ns && t.name == "void"
      if resolved.any (·.oid != 2278) then
        unless pl && s.closedTypes do throw (Error.outside "shadowed void result")
        typeOid s ⟨.named none "void",[]⟩
      else pure 2278
    | .scalar t | .setOf t =>
      if (shellResult? s r).isSome then do
        unless t.modifierValues.isEmpty do throw (Error.sql "42601")
        pure 0
      else
        match signatureTypeOid s r .result t resultPseudo with
        | .error (.sql "42704") =>
          if s.freshShellTypes && (r.languages == ["c"] || r.languages == ["internal"]) then
            throw (Error.outside "unmodeled shell result namespace or spelling")
          else throw (Error.sql "42704")
        | other => other
    | .inferredOutput | .table _ => match implied with
      | some oid => pure oid
      | none => throw (Error.sql "42P13")
  unless implied.all (· == result) do throw (Error.sql "42P13")
  return (p,result,set)

def signature (s : State) (r : RoutineDeclaration) : Except Error (List Nat × Nat × Bool) := do
  let pl := r.languages == ["plpgsql"]
  let sql := r.languages == ["sql"] || (r.language.isNone && r.hasInlineBody)
  let (p,result,set) ← inputAndResult s r
  unless (result :: p.outputs).all (determinedByInputs p.inputs) do throw (Error.sql "42P13")
  if s.freshShellTypes && (r.languages == ["c"] || r.languages == ["internal"]) &&
      (result :: p.outputs).contains 2281 &&
      !p.inputs.contains 2281 then throw (Error.sql "42P13")
  if s.checkFunctionBodies && [2279,3838].contains result then
    if sql || (pl && !p.inputs.isEmpty) then throw (Error.sql "42P13")
    if set then throw (Error.outside "trigger set result")
  if pl && result == 2278 && r.result != .voidFunction && r.result != .procedure then
    throw (Error.outside "explicit or set-valued PL/pgSQL void result")
  return (p.inputs,result,set)

/-- Only the first signature position is examined here. An unresolved earlier
type or default could otherwise take precedence over a missing relation. -/
def absentAnchor (s : State) (d : RoutineDeclaration) : Bool := Id.run do
  let some names := s.visibleRelations | return false
  let (pos,_) :: _ := d.typeColumns | return false
  let some ty := (match pos with
    | .argument 0 => d.arguments.head?.map RoutineArgument.type
    | .result => if d.arguments.isEmpty then
          match d.result with | .scalar t | .setOf t => some t | _ => none
        else none
    | _ => none) | return false
  let .named ns rel := ty.name | return false
  unless ns.all s.searchPath.contains && ConversionContract.nameOk rel do return false
  return !names.any (fun n => ns.all (· == n.1) && rel == n.2)

def bodyStrings (l : Language) (n : Name) (body : Option RoutineSource) :
    Except Error (String × Option String) := do
  let some src := body | throw (Error.sql "42P13")
  if l.oid == 13 then
    let symbol := src.second.getD "-"
    return (if symbol == "-" then n else symbol,some src.first)
  if src.second.isSome then throw (Error.sql "42P13")
  return (if l.oid == 12 && src.first.isEmpty then n else src.first,none)

/-- Stock internal and C validators inspect the link name even with
check_function_bodies disabled. A zero validator performs no callback. -/
inductive BodyBound (s : State) (l : Language) (symbol : String) (file : Option String)
    (sqlBody : String → Prop := fun _ => False) : Prop where
  | sqlAnalyzed (enabled : s.checkFunctionBodies = true) (sourceOnly : file = none)
      (builtin : l.oid = 14 ∧ l.name = "sql" ∧ l.validator = 2248)
      (body : sqlBody symbol) : BodyBound s l symbol file sqlBody
  | plCompiled (enabled : s.checkFunctionBodies = true) (sourceOnly : file = none)
      (builtin : l.name = "plpgsql" ∧ l.validator ≠ 0 ∧ s.plpgsqlValidator = some l.validator)
      (body : sqlBody symbol) : BodyBound s l symbol file sqlBody
  | deferred (disabled : s.checkFunctionBodies = false) (sourceOnly : file = none)
      (builtin : (l.oid = 14 ∧ l.name = "sql" ∧ l.validator = 2248) ∨
        (l.name = "plpgsql" ∧ l.validator ≠ 0 ∧ s.plpgsqlValidator = some l.validator)) :
      BodyBound s l symbol file sqlBody
  | internal (lang : l.oid = 12) (validator : l.validator = 2246)
      (bound : symbol ∈ s.internalSymbols) (noFile : file = none) : BodyBound s l symbol file sqlBody
  | objectFile (lang : l.oid = 13) (validator : l.validator = 2247)
      (bound : lib ∈ s.libraries) (path : file = some lib.spelling) (entry : symbol ∈ lib.symbols) : BodyBound s l symbol file sqlBody
  | noValidator (externalLang : l.oid ∉ [12,13,14] ∧ l.name ≠ "plpgsql")
      (validator : l.validator = 0) : BodyBound s l symbol file sqlBody

def declarationOptions (r : RoutineDeclaration) : Except Error Unit := do
  let mut seen : List String := []
  for clause in r.clauses do
    let key := match clause with
      | .language _ => "language" | .source _ => "as" | .window => "window"
      | .transforms _ | .writtenTransforms _ => "transform" | .property p => attrKey p
    if r.result == .procedure && !["language","as","transform","security","set"].contains key then
      throw (Error.sql "42P13")
    if key != "set" && seen.contains key then throw (.sql "42601")
    seen := key :: seen

def effectiveLanguage (r : RoutineDeclaration) := r.language.orElse (fun _ => if r.hasInlineBody then some "sql" else none)

def transformTypes (s : State) (r : RoutineDeclaration) (l : Language) : Except Error (List Nat) := do
  let mut oids := #[]
  for clause in r.clauses do
    let types ← match clause with
      | .transforms ts => pure ts
      | .writtenTransforms ts => ts.mapM fun t => do
        let .named n := t | throw (.outside "transform type modifiers or column reference")
        pure n.lookupType
      | _ => pure []
    for t in types do
      let oid ← typeOid s t
      let some normalized := s.transformTypeIds.lookup oid | throw (.outside "transform base type")
      if !s.transforms.contains (normalized,l.oid) then
        throw (if s.closedTransforms then .sql "42704" else .outside "registered transforms")
      oids := oids.push normalized
  return oids.toList

/-- A positive ROWS estimate on a scalar result fails only after parameter
and return type lookup. The validator installs the final proconfig even
later, after catalog insertion, and only when check_function_bodies is on.
Role and text-search hooks consult the closed inventories used by
configure. Only final entries are installed, in first-key order. -/
def attributes (s : State) (r : RoutineDeclaration) (l : Language) : Except Error Attributes := do
  if invalidScalarSetting r l then throw (.sql "22023")
  let a ← readAttributes s r l
  let badRows := a.rows != 0 && !(r.result matches .setOf _ | .table _)
  let deferred := if s.checkFunctionBodies && l.validator != 0 then
      (a.configuration.getD []).findSome? fun setting =>
        if setting.startsWith "transaction_read_only=" then some "0A000"
        else if setting.startsWith "role=" || setting.startsWith "default_text_search_config=" then
          match setting.splitOn "=" with
          | [key,value] => if installedSetting s l key value then none else some "22023"
          | _ => some "22023"
        else none
    else none
  unless badRows || deferred.isSome do return a
  let _ ← transformTypes s r l
  if absentAnchor s r then throw (.sql "42P01")
  unless r.typeColumns.isEmpty do throw (.outside "column-referenced signature")
  let (p,result,_) ← inputAndResult {s with checkFunctionBodies := false} r
  if badRows then throw (.sql "22023")
  let some code := deferred | return a
  unless (result :: p.outputs).all (determinedByInputs p.inputs) do throw (.sql "42P13")
  if r.hasInlineBody then throw (.outside "inline body before configuration")
  let _ ← bodyStrings l r.name r.source
  let ns ← creationNamespace s r.schema
  unless s.closedRoutines.contains r.name do throw (.outside "overload inventory")
  if s.existing.contains ⟨ns,r.name,p.inputs⟩ then
    throw (if r.replace then .outside "replacement compatibility" else .sql "42723")
  throw (.sql code)

def routineKind (r : RoutineDeclaration) := if r.result == .procedure then "p" else if r.isWindow then "w" else "f"

structure Certificate (s : State) (r : RoutineDeclaration) (sqlBody : String → Prop := fun _ => False) where
  row : ProcRow
  wf : legal s = true
  targetSchema : creationNamespace s r.schema = .ok row.schema
  create : row.schema ∈ s.createSchemas
  options : declarationOptions r = .ok ()
  lang : Language
  named : effectiveLanguage r = some lang.name
  languageLookup : findLanguage s lang.name = .ok lang
  attrs : attributes s r lang = .ok row.toAttributes
  writtenTypes : r.typeColumns = []
  transformOids : List Nat
  resolvedTransforms : transformTypes s r lang = .ok transformOids
  externalSource : r.hasInlineBody = false
  types : signature s r = .ok (row.args,row.result,row.setResult)
  layout : (parameters s r).map (·.layout) = .ok row.parameterLayout
  names : row.argumentNames = storedArgumentNames r
  strings : bodyStrings lang r.name r.source = .ok (row.source,row.binary)
  validated : BodyBound s lang row.source row.binary sqlBody
  kind : row.kind = routineKind r
  name : row.name = r.name
  owner : row.owner = s.actor
  languageOid : row.language = lang.oid
  closed : r.name ∈ s.closedRoutines
  fresh : s.existing.contains row.toIdentity = false

/-- With a snapshot the language must be visible and callable by this actor.
Without a snapshot the public PL body contract assumes stock language access. -/
inductive InlineAccess : Option State → Prop where
  | assumed : InlineAccess none
  | registered (wf : legal s = true) (authorizedLang : findLanguage s "plpgsql" = .ok l)
      (inlineHandler : l.inlineHandler ≠ 0) : InlineAccess (some s)

def builtinLanguage (r : Routine) : Name := if r.body matches .plpgsql _ then "plpgsql" else "sql"

structure CreationAccess (s : State) (r : Routine) where
  wf : legal s = true
  schema : Name
  target : creationNamespace s r.schema = .ok schema
  create : schema ∈ s.createSchemas
  language : Language
  authorizedLang : findLanguage s (builtinLanguage r) = .ok language
  validator : language.validator ≠ 0
  bodies : s.checkFunctionBodies = true
  namespaceIdentity : schema ∈ s.schemas

inductive BuiltinAccess (r : Routine) : Option State → Prop where
  | assumed : BuiltinAccess r none
  | registered (access : Nonempty (CreationAccess s r)) : BuiltinAccess r (some s)

structure Registered (state : Option State) (r : RoutineDeclaration) (sqlBody : String → Prop := fun _ => False) where
  before : State
  supplied : state = some before
  certificate : Certificate before r sqlBody

def doLanguages (opts : List DoOption) := opts.filterMap fun | .language n => some n | _ => none
def doBodies (opts : List DoOption) := opts.filterMap fun | .body b => some b | _ => none

/-- An inline language handler must justify its own body. Built-in PL/pgSQL
blocks with a typed body use Statement.doBlock and its PL certificate. -/
structure Anonymous (s : Option State) (opts : List DoOption) (bodyValid : String → Prop) where
  before : State
  supplied : s = some before
  lang : Language
  found : findLanguage before ((doLanguages opts).head?.getD "plpgsql") = .ok lang
  oneLanguage : (doLanguages opts).length ≤ 1
  body : String
  single : doBodies opts = [body]
  inlineHandler : lang.inlineHandler ≠ 0
  installedPL : Language
  plRegistration : before.languages.find? (·.name == "plpgsql") = some installedPL
  sameHandler : lang.inlineHandler = installedPL.inlineHandler
  typedBody : bodyValid body

end SQLean.LanguageRoutineContract
