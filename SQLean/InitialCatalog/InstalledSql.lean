import SQLean.InitialCatalog.Creation
import SQLean.InitialCatalog.FunctionInventory
import SQLean.InitialCatalog.SystemRelations
import SQLean.LanguageRoutineContract.Json
import SQLean.PostgresScript
import SQLean.RoutineContract.CatalogSQL
import SQLean.RoutineContract.InformationSQL

/-! Definition-time checks for SQL-standard RETURN and BEGIN ATOMIC
bodies over the stock catalog. A compact list of user tables supplies no
routine registry. Registration therefore assumes a fresh public namespace.
The body and the declaration independently resolve the parameter and result
types. Their ordered OIDs must coincide before issuing either judgment. -/
namespace SQLean.InitialCatalog.InstalledSql
open Advanced LanguageRoutineContract RoutineContract SelectContract
open PostgresScript (inlineHeader)
open Lean (Json toJson)

private def names : InformationSQL.Names :=
  ⟨fun n => (SystemRelations.descriptors.find? (·.name == n)).map fun d =>
    d.fields.map (·.name),routineNames⟩

/-- An array of XML or regdictionary retains the element type here, even
when that array is outside the ordinary scalar function inventory. -/
private def catalogType : Nat → Option ScalarType
  | 143 => some (.array (.catalogAtom .xml))
  | 3770 => some (.array (.catalogAtom .regdictionary))
  | 4089 => some (.catalogAtom .regnamespace)
  | n => FunctionInventory.scalar n

private def informationType : Nat → Option InformationSQL.Atom
  | 21 => some .int2
  | 23 => some .int4
  | 25 => some .text
  | 26 => some .oid
  | 71 => some .typ
  | 75 => some .attr
  | _ => none

private def catalogAgrees (p : ProcRow) (s : CatalogSQL.Signature) : Bool := Id.run do
  unless p.args.mapM catalogType == some s.inputs do return false
  if let some layout := p.parameterLayout then
    let slots := layout.modes.zip layout.allTypes
    let outputs := (slots.filter (·.1 == "o")).map Prod.snd
    let labels := ((layout.modes.zip (p.argumentNames.getD [])).filter (·.1 == "o")).map Prod.snd
    return p.result == 2249 && p.setResult && labels == s.outColumns.map (·.name) &&
      outputs.mapM catalogType == some s.results
  return !p.setResult && s.outColumns.isEmpty && [p.result].mapM catalogType == some s.results

private def informationAgrees (p : ProcRow) (s : InformationSQL.Signature) : Bool :=
  s.concrete && p.parameterLayout.isNone && !p.setResult &&
  p.args.mapM informationType == some s.inputs && [p.result].mapM informationType == some s.results

/-- The row is a candidate until body analysis succeeds. For an inline
body prosrc is empty. The body evidence concerns prosqlbody. -/
structure Declaration (r : Routine) (p : ProcRow) where
  state : State
  initial : initialRoutineState [] = some state
  usable : legal state = true ∧ state.registerSql = true ∧ state.checkFunctionBodies = true
  inlineBody : (inlineHeader r).hasInlineBody = true
  concrete : hasPolySignature r = false
  namespaceLookup : creationNamespace state r.schema = .ok p.schema
  target : p.schema = "public"
  allowed : p.schema ∈ state.createSchemas
  options : declarationOptions (inlineHeader r) = .ok ()
  lang : Language
  lookup : findLanguage state "sql" = .ok lang
  validator : lang.oid = 14 ∧ lang.validator = 2248
  attributes : LanguageRoutineContract.attributes state (inlineHeader r) lang = .ok p.toAttributes
  signature : LanguageRoutineContract.signature state (inlineHeader r) = .ok (p.args,p.result,p.setResult)
  layout : (LanguageRoutineContract.parameters state (inlineHeader r)).map (·.layout) = .ok p.parameterLayout
  fields : p.name = r.name ∧ p.owner = state.actor ∧ p.language = lang.oid ∧
           p.kind = routineKind (inlineHeader r) ∧ p.source = "" ∧ p.binary = none ∧
           p.argumentNames = storedArgumentNames (inlineHeader r)

private def observe {α : Type} (v : Except LanguageRoutineContract.Error α) :
    Option {x // v = .ok x} :=
  match v with
  | .error _ => none
  | .ok x => some ⟨x,rfl⟩

def candidate? (r : Routine) : Option {p : ProcRow // Nonempty (Declaration r p)} := do
  let d := inlineHeader r
  guard (exactIdentifier r.name && r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty)
  if inlineBody : d.hasInlineBody = true ∧ hasPolySignature r = false then
    let ⟨s,stock⟩ ← (initialRoutineState []).attach
    if enabled : legal s = true ∧ s.registerSql = true ∧ s.checkFunctionBodies = true then
      let ⟨ns,target⟩ ← observe (creationNamespace s r.schema)
      if ok : ns = "public" ∧ ns ∈ s.createSchemas then
        let ⟨_,options⟩ ← observe (declarationOptions d)
        let ⟨lang,lookup⟩ ← observe (findLanguage s "sql")
        if validator : lang.oid = 14 ∧ lang.validator = 2248 then
          let ⟨attrs,a⟩ ← observe (attributes s d lang)
          let ⟨(args,result,set),sig⟩ ← observe (signature s d)
          let ⟨layout,l⟩ ← observe ((LanguageRoutineContract.parameters s d).map (·.layout))
          let row : ProcRow := {
            toIdentity := ⟨ns,r.name,args⟩, toAttributes := attrs, parameterLayout := layout,
            argumentNames := storedArgumentNames d, owner := s.actor, kind := routineKind d,
            language := lang.oid, result, setResult := set, source := "", binary := none}
          return ⟨row,⟨⟨s,stock,enabled,inlineBody.1,inlineBody.2,target,ok.1,ok.2,
            by simpa using options,lang,lookup,validator,a,sig,l,by simp [row,d]⟩⟩⟩
  none

inductive Analysis (r : Routine) (p : ProcRow) where
  | catalog (body : CatalogSQL.Certificate r) (aligned : catalogAgrees p body.signature = true)
  | information (body : InformationSQL.Certificate r) (aligned : informationAgrees p body.signature = true)
  | badCatalog (failure : CatalogSQL.Rejection r) (aligned : catalogAgrees p failure.signature = true)
  | badInformation (failure : InformationSQL.Rejection names r)
      (aligned : informationAgrees p failure.signature = true)

def analyze? (r : Routine) (p : ProcRow) : Option (Analysis r p) := do
  if let some c := CatalogSQL.refute? r then
    if same : catalogAgrees p c.signature then return .badCatalog c same
  if let some c := CatalogSQL.check? r then
    if same : catalogAgrees p c.signature then return .catalog c same
  if let some c := InformationSQL.refute? names r then
    if same : informationAgrees p c.signature then return .badInformation c same
  if let some c := InformationSQL.check? r then
    if same : informationAgrees p c.signature then return .information c same
  none

structure Certificate (r : Routine) where
  candidate : ProcRow
  header : Nonempty (Declaration r candidate)
  declared : candidate? r = some ⟨candidate,header⟩
  analysis : Analysis r candidate
  checked : analyze? r candidate = some analysis

def check? (r : Routine) : Option (Certificate r) := do
  let ⟨⟨p,header⟩,bound⟩ ← (candidate? r).attach
  let ⟨a,ok⟩ ← (analyze? r p).attach
  return ⟨p,header,bound,a,ok⟩

/-- Existing procedures in pg_catalog or information_schema cannot cause
a replacement. The actual precondition is absence in the target namespace,
independent of the spelling of the name or the number of other overloads. -/
theorem Certificate.fresh (c : Certificate r) (existing : List Identity)
    (empty : ∀ i ∈ existing, i.schema ≠ "public") : c.candidate.toIdentity ∉ existing := by
  obtain ⟨h⟩ := c.header
  exact fun present => empty _ present h.target

theorem Certificate.unique (a b : Certificate r) : a = b := by
  rcases a with ⟨p,_,h,x,hx⟩
  rcases b with ⟨q,_,g,y,hy⟩
  have pq : p = q := congrArg Subtype.val (Option.some.inj (h.symm.trans g))
  subst q
  have xy : x = y := Option.some.inj (hx.symm.trans hy)
  subst y
  rfl

def Certificate.issue (c : Certificate r) : Option String :=
  match c.analysis with
  | .badCatalog p _ => some p.issue.code
  | .badInformation p _ => some p.issue.code
  | _ => none

def Certificate.row? (c : Certificate r) : Option ProcRow :=
  if c.issue.isSome then none else some c.candidate

theorem Certificate.failureExcludesRow (a b : Certificate r) (failed : a.issue = some code) :
    b.row? = none := by
  rw [← a.unique b]
  simp [row?,failed]

def Certificate.json (c : Certificate r) : Json :=
  let kind := match c.analysis with
    | .catalog .. | .badCatalog .. => "catalog"
    | .information .. | .badInformation .. => "information"
  let form := match r.body with
    | .directReturn _ => "return"
    | _ => "atomic"
  Json.mkObj [("analysis",kind),("body",form),("validator",toJson (2248 : Nat)),
    ("inputs",toJson c.candidate.args),("result",toJson c.candidate.result),
    ("setResult",toJson c.candidate.setResult)]

def Certificate.fields (c : Certificate r) : List (String × Json) :=
  match c.row? with
  | some p => [("stage","sql-creation"),("outputRoutine",p.reportJson)]
  | none => [("stage","sql-body")]

def Certificate.conditions (_ : Certificate r) := creationConditions ++ [
  "The empty user table list alone does not establish the stock catalog. Assume the initialized pg_catalog and information_schema relations, operators, casts, routines and search path, without hooks or concurrent DDL.",
  "The inline SQL body is analyzed before installing a fresh public function. No call, result cardinality, volatility promise or runtime effect is certified."]

end SQLean.InitialCatalog.InstalledSql
