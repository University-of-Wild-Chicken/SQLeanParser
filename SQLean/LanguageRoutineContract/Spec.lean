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
  checkFunctionBodies : Bool := true
  /-- Resolved OID of pg_catalog.plpgsql_validator(oid) in this installation. -/
  plpgsqlValidator : Option Nat := none
  /-- Declared type OID to get_base_element_type-or-self for TRANSFORM FOR TYPE. -/
  transformTypeIds : List (Nat × Nat) := []
  transforms : List (Nat × Nat) := []
  closedTransforms : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

def legal (s : State) : Bool :=
  ConversionContract.nameOk s.actor && s.schemas.Nodup && s.schemas.contains s.creationSchema &&
  s.createSchemas.all s.schemas.contains && s.searchPath.Nodup && s.searchPath.all s.schemas.contains &&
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
  deriving Repr, BEq, DecidableEq, Inhabited

structure ProcRow extends Identity, Attributes where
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

def typeOid (s : State) (t : DataType) : Except Error Nat := do
  unless t.modifierValues.isEmpty do throw (.outside "type modifier")
  let some (ns,n) := ConversionContract.typeName t.name.scalarBase | throw (.outside "type name")
  unless ns.all s.searchPath.contains do throw (.outside "type namespace usage")
  let some base := (ns.map List.singleton |>.getD s.searchPath).findSome? (fun schema =>
    s.types.find? fun ty => ty.schema == schema && ty.name == n) | throw (.outside "type lookup")
  let ty ← if t.name.isArray then do
    let some a := base.arrayOid.bind (fun id => s.types.find? (·.oid == id)) | throw (.outside "array type")
    pure a
    else pure base
  unless ty.usage || s.superuser do throw (.sql "42501")
  unless ty.ordinary do throw (.outside "pseudo-type")
  return ty.oid

def attrKey : RoutineProperty → String
  | .volatility _ => "volatility" | .strict _ => "strict" | .security _ => "security"
  | .leakproof _ => "leakproof" | .parallelSafety _ => "parallel" | .cost _ => "cost"
  | .rows _ => "rows" | .support _ => "support" | .config _ => "set"

def amount (n : String) : Except Error Nat := do
  let some i := (n.dropPrefix "+").toString.toInt? | throw (.outside "float4 planner estimate")
  if i ≤ 0 then throw (.sql "22023")
  if i > 16777216 then throw (.outside "float4 rounding")
  return i.toNat

def attributes (s : State) (r : RoutineDeclaration) (l : Language) : Except Error Attributes := do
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
    | .cost v => a := {a with cost := ← amount v}
    | .rows v =>
      let n ← amount v
      if !setResult then throw (.sql "22023")
      a := {a with rows := n}
    | .support _ | .config _ => throw (.outside "routine configuration or support")
  return a

def storedArgumentNames (r : RoutineDeclaration) : Option (List Name) :=
  if r.arguments.any (·.name.isSome) then some (r.arguments.map fun a => a.name.getD "") else none

def signature (s : State) (r : RoutineDeclaration) : Except Error (List Nat × Nat × Bool) := do
  for (pos,typ) in r.writtenTypes do
    let .named t := typ | throw (.outside "signature type modifier or column reference")
    let declared := match pos with
      | .argument i => (r.arguments[i]?).map (·.type)
      | .result => match r.result with | .scalar d | .setOf d => some d | _ => none
      | .tableColumn i => match r.result with | .table cs => cs[i]?.map Prod.snd | _ => none
    unless declared == some t.lookupType do throw (.outside "signature type position")
    let _ ← typeOid s t.lookupType
    if t.setOf then throw (.sql "42P13")
  unless r.defaults.isEmpty do throw (.outside "external-language parameter defaults")
  unless r.arguments.all (fun a => a.mode == .input) do throw (.outside "argument modes")
  unless (r.arguments.filterMap (·.name)).Nodup do throw (.sql "42P13")
  if r.arguments.length > 100 then throw (.sql "54023")
  let inputs ← r.arguments.mapM (fun a => typeOid s a.type)
  match r.result with
  | .voidFunction | .procedure => return (inputs,2278,false)
  | .scalar t => return (inputs,← typeOid s t,false)
  | .setOf t => return (inputs,← typeOid s t,true)
  | .inferredOutput => throw (.sql "42P13")
  | .table _ => throw (.outside "table result")

def bodyStrings (l : Language) (n : Name) (body : Option RoutineSource) :
    Except Error (String × Option String) := do
  let some src := body | throw (.sql "42P13")
  if l.oid == 13 then
    let symbol := src.second.getD "-"
    return (if symbol == "-" then n else symbol,some src.first)
  if src.second.isSome then throw (.sql "42P13")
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
      | .transforms _ => "transform" | .property p => attrKey p
    if r.result == .procedure && !["language","as","transform","security","set"].contains key then
      throw (.sql "42P13")
    if key != "set" && seen.contains key then throw (.sql "42601")
    seen := key :: seen

def effectiveLanguage (r : RoutineDeclaration) := r.language.orElse (fun _ => if r.hasInlineBody then some "sql" else none)

def transformTypes (s : State) (r : RoutineDeclaration) (l : Language) : Except Error (List Nat) := do
  let mut oids := #[]
  for clause in r.clauses do
    if let .transforms ts := clause then
      for t in ts do
        let oid ← typeOid s t
        let some normalized := s.transformTypeIds.lookup oid | throw (.outside "transform base type")
        if !s.transforms.contains (normalized,l.oid) then
          throw (if s.closedTransforms then .sql "42704" else .outside "registered transforms")
        oids := oids.push normalized
  return oids.toList

def routineKind (r : RoutineDeclaration) := if r.result == .procedure then "p" else if r.isWindow then "w" else "f"

structure Certificate (s : State) (r : RoutineDeclaration) (sqlBody : String → Prop := fun _ => False) where
  row : ProcRow
  wf : legal s = true
  targetSchema : row.schema = r.schema.getD s.creationSchema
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
  create : r.schema.getD s.creationSchema ∈ s.createSchemas
  language : Language
  authorizedLang : findLanguage s (builtinLanguage r) = .ok language
  validator : language.validator ≠ 0
  bodies : s.checkFunctionBodies = true
  namespaceIdentity : r.schema.getD s.creationSchema ∈ s.schemas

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
