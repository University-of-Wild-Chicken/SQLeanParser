import SQLean.RoutineContract.InitialFamilyRegistration
import SQLean.InitialCatalog.RoutineBindings
import SQLean.RoutineContract.InformationSQL
import SQLean.RoutineContract.PolymorphicFamily
import SQLean.PLpgSQL.InvocationFlow
import SQLean.PLpgSQL.InitialValidator
import SQLean.PgCatalogContract.Inventory
import SQLean.LanguageRoutineContract.Json

/-!
PostgreSQL parses a polymorphic SQL definition before the concrete argument
OIDs are available. Registration, first-use analysis over a specified
domain of bindings, and execution with a specified value are separate.
-/
namespace SQLean.InitialCatalog.ControlBodies
open Advanced PostgresScript RoutineContract
open Lean (Json toJson)
open SelectContract (ScalarType)
open LanguageRoutineContract (ProcRow)

structure Entry where
  rule : String
  error : Option String
  facts : Json
  assumptions : List String

private def alternatives := InformationSQL.domain

private def infoError (r : Routine) (s : InformationSQL.Signature) (v : String × ScalarType) :
    Option String := do
  let labels := if s.textFamily then
      s.inputs.map fun (a : InformationSQL.Atom) => if a == InformationSQL.Atom.text then "text" else v.1
    else [v.1 ++ "[]"]
  let doc := Json.mkObj [("tables",.arr #[]),("routineInvocationTypes",toJson labels)]
  let cert ← InformationSQL.invalidCall? r (InformationSQL.arguments s v.2) doc.compress
  return cert.error.code

/-- Each member of a uniform rejection has an independent concrete binding,
resolution and refutation from the information-schema SQL checker. -/
structure Uniform (r : Routine) where
  signature : InformationSQL.Signature
  resolved : InformationSQL.signature? r = some signature
  code : String
  allRejected : ∀ v ∈ alternatives, infoError r signature v = some code

private def uniform? (r : Routine) : Option (Uniform r) := do
  match h : InformationSQL.signature? r with
  | none => none
  | some s =>
    let code ← infoError r s (← alternatives.head?)
    if ok : alternatives.all fun v => decide (infoError r s v = some code) then
      return ⟨s,h,code,fun v hv => of_decide_eq_true (List.all_eq_true.mp ok v hv)⟩
    none

def Uniform.report {r : Routine} (c : Uniform r) : Entry :=
  ⟨"invocation-error", some c.code,
   Json.mkObj [("elements",toJson (alternatives.map Prod.fst)), ("sqlstate",toJson c.code)],
   InformationSQL.invalidConditions ++
     ["The same error occurs for each listed element specialization after binding the declared arguments."]⟩

private def anyElement : DataType := ⟨.named none "anyelement",[]⟩

private def simpleQuery? (r : Routine) : Option (Advanced.Expr × Option Advanced.From) := do
  guard (r.arguments == [⟨none,anyElement,.input⟩] && r.result == .scalar anyElement)
  let .quoted [.query ⟨.select ⟨[.expression e none],src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩] :=
    r.body | none
  return (e,src)

/-- A single unqualified missing field can resolve neither to a function
argument nor to a column or whole-row variable of the stock pg_class. -/
private def missing (name : Name) : Bool :=
  ConversionContract.nameOk name && name != "pg_class" &&
    !["tableoid","cmax","xmax","cmin","xmin","ctid","oid"].contains name &&
    !PgCatalogContract.Relation.pgClass.fields.any (·.name == name)

inductive ScalarRule where
  | position | unavailableColumn | identity | booleanResult
  deriving BEq

private def scalar? (r : Routine) : Option ScalarRule := do
  match ← simpleQuery? r with
  | (.parameter (.numbered i),none) =>
    if i == 1 then return .identity
    guard (i > 1)
    return .position
  | (.column none n none,some (.table "pg_class" none [] none)) =>
    guard (missing n)
    return .unavailableColumn
  | (.literal (.bool _),none) => return .booleanResult
  | _ => none

/-- An SQL function result uses assignment coercion. In this domain a
boolean can be returned directly, or through the string I/O coercion.
The stock boolean-to-integer cast is explicit only. -/
def ScalarRule.state (t : ScalarType) : ScalarRule → Option String
  | .position => some "42P02"
  | .unavailableColumn => some "42703"
  | .identity => none
  | .booleanResult => if t == .bool || t == .text then none else some "42P13"

theorem boolean_cases (t : ScalarType) :
    ScalarRule.state t .booleanResult = none ↔ t == .bool || t == .text := by
  cases h : (t == ScalarType.bool) <;> cases j : (t == ScalarType.text) <;> simp [ScalarRule.state,h,j]

private def binding (r : Routine) (t : ScalarType) : Bool := Id.run do
  let .ok d := invocationRoutine r (some [t]) (arrayPolymorphic r) | return false
  let .scalar ty := d.result | return false
  return (inputArgs d).mapM (fun a => routineType a.type) == some [t] && routineType ty == some t

structure ScalarCalls (r : Routine) where
  rule : ScalarRule
  shape : scalar? r = some rule
  bound : ∀ v ∈ alternatives, binding r v.2 = true

private def scalarCalls? (r : Routine) : Option (ScalarCalls r) := do
  match shape : scalar? r with
  | none => none
  | some rule =>
    if h : alternatives.all (fun v => binding r v.2) then
      return ⟨rule,shape,List.all_eq_true.mp h⟩
    none

def ScalarCalls.report {r : Routine} (c : ScalarCalls r) : Entry :=
  let rows := alternatives.map fun v =>
    Json.mkObj [("element",toJson v.1),("sqlstate",toJson (c.rule.state v.2))]
  let uniform := match c.rule with
    | .unavailableColumn => some "42703"
    | .position => some "42P02"
    | _ => none
  ⟨"scalar-bindings",uniform,Json.mkObj [("bindings",toJson rows)],
   ["The complete call domain here is the seven listed stock scalar argument OIDs. Each row binds the same input and result OID. A null SQLSTATE means that the specialized body passes result checking.",
    "The routine was selected by OID. No additional casts, relations or parameter hooks are installed."]⟩

private def utility? (r : Routine) : Option Entry := do
  guard (r.arguments.isEmpty && r.result == .voidFunction && r.properties.isEmpty)
  let .quotedCommands [.guc cmd] := r.body | none
  let tag ← match cmd with
    | .resetAll => some "RESET"
    | .special .implicit (.names (some v)) =>
      if v.toLower == "utf8" then some "SET" else none
    | _ => none
  return ⟨"session-utility",none,Json.mkObj [("commandTag",toJson tag),("result","void")],
    ["No session overrides or local variables. Client and database encoding are UTF8, RESET ALL sees only defaults. The SQL function returns void."]⟩

private def analyze? (r : Routine) : Option Entry := do
  if let some u := utility? r then return u
  guard (rawPolymorphicBody r)
  if let some uniform := uniform? r then return uniform.report
  if let some calls := scalarCalls? r then return calls.report
  if let some bindings := RoutineBindings.check? r then
    return ⟨bindings.rule,bindings.state,bindings.facts,RoutineBindings.conditions⟩
  guard (r.arguments.any (·.mode == .variadic))
  let part ← PolymorphicFamily.partition? r
  return ⟨"variadic-bindings",none,part.report,
    ["The body is analyzed after selection with the listed packed variadic arrays. The partition includes both accepted calls and first-failure SQLSTATEs. No result value is asserted."]⟩

/-- A bare parameter has no search-path-dependent lookups. PostgreSQL
allows absent schemas in a SET search_path clause. Check its storage
separately from the parsed body and function identity. -/
private def configured? (source : String) (r : Routine) (outer : Advanced.parse source = .ok (.routine r))
    (d : RoutineDeclaration) (s : LanguageRoutineContract.State) : Option ProcRow := do
  guard (scalar? r == some .identity && s.checkFunctionBodies)
  let [.config (.set "search_path" (some path))] := r.properties | none
  guard (ConversionContract.nameOk path && path.toList.head?.any (fun c => c.isLower || c == '_') &&
    path.toList.all (fun c => c.isLower || c.isDigit || c == '_') &&
    (PostgresGrammar.Generated.keyword path).isNone)
  let deferred ← checkDeferredBody source r outer
  let c ← (LanguageRoutineContract.checkWithValidator (some s) {d with clauses := d.clauses.filter (fun c => !(c matches .property _))} [] 1024
    (fun text => text = deferred.text)
    (fun text => pure (if h : text = deferred.text then some ⟨h⟩ else none))).toOption
  let row := c.certificate.row
  guard (row.language == 14 && row.source == deferred.text && row.configuration.isNone)
  return {row with configuration := some ["search_path=" ++ path]}

structure Outcome where
  row : ProcRow
  entry : Entry

private def derive? (source : String) (r : Routine) (reason : String) : Option Outcome := do
  let d ← quotedRoutineHeader? source
  guard (r.schema.all (· == "public") && d.defaults.isEmpty && !r.replace &&
    r.typeColumns.isEmpty && r.writtenTypes.isEmpty && InitialFamilyRegistration.agrees r d)
  if reason == "routine_plpgsql_fallthrough" then
    let .plpgsql (.caseStmt ..) := r.body | none
    let st ← creation? d
    let .ok row ← PLpgSQL.InitialValidator.row? source st | none
    let invocation := "{\"tables\":[],\"routineInvocationArguments\":[null]}"
    let flow ← PLpgSQL.InvocationFlow.check? r invocation [] {}
    let .normal := flow.result | none
    return ⟨row, ⟨"case-fallthrough",some "2F005",Json.mkObj flow.fields,
      ["The supplied int4 NULL witness reaches the empty ELSE and falls off the end. Other inputs may return normally."] ++
        PLpgSQL.InvocationFlow.conditions⟩⟩
  guard (d.languages == ["sql"] &&
    ((reason == "routine_polymorphic_invocation" && rawPolymorphicBody r) ||
     (reason == "routine_utility_execution" && (utility? r).isSome)))
  let st ← polymorphicCreation? d
  match h : Advanced.parse source with
  | .ok (.routine parsed) =>
    guard (parsed == r)
    let row ← if parsed.properties.isEmpty then do
        let reg ← (registerSQL source parsed (InitialFamilyRegistration.context st) 1024 h).toOption
        pure reg.registration.certificate.row
      else configured? source parsed h d st
    guard (row.schema == "public" && row.name == r.name)
    return ⟨row, ← analyze? parsed⟩
  | _ => none

structure Certificate (source : String) (r : Routine) (reason : String) where
  parsed : Routine
  outer : Advanced.parse source = .ok (.routine parsed)
  same : (parsed == r) = true
  answer : Outcome
  checked : derive? source r reason = some answer

def check? (source : String) (r : Routine) (reason : String) : Option (Certificate source r reason) := do
  match outer : Advanced.parse source with
  | .ok (.routine parsed) =>
    if same : parsed == r then
      let ⟨result,h⟩ ← (derive? source r reason).attach
      return ⟨parsed,outer,same,result,h⟩
    none
  | _ => none

end SQLean.InitialCatalog.ControlBodies
