import SQLean.PLpgSQL.DynamicEntry

/-! Conditional entry into a dynamic function or a text-argument procedure.
The procedure discards the result of its only EXECUTE. Each invocation
environment must specialize the whole stored program and pass the ordinary
routine checker. No submitted environment is merged with a default. -/
namespace SQLean.PLpgSQL.DynamicInvocationContext
open Advanced PostgresScript.PLDefinition
open Lean (Json toJson)

private def environment (text : String) : Json :=
  Json.mkObj [("tables",.arr #[]),("plpgsqlCommandText",toJson text)]

def requested : Option Json → List Json
  | none => ["SELECT 3 AS a","SELECT 7 AS a"].map environment
  | some doc =>
    let xs := (doc.getObjVal? "plpgsqlCommandBindings" >>= Json.getArr?).toOption.getD #[]
    if doc == Json.mkObj [("tables",.arr #[]),("plpgsqlCommandBindings",.arr xs)] then
      xs.toList
    else []

/-- A binding must resolve to this very program with the first command
replaced and a checked procedure continuation. Capture or catalog probe
rules alone cannot justify this discard frame. -/
structure Invocation (r : Routine) (doc : Json) where
  text : String
  exactInput : (doc == environment text) = true
  bound : Routine
  specialized : CommandBinding.specialize r (some text) = some bound
  checked : RoutineContract.Certificate .basicV37 [] bound {}

private def invocation? (r : Routine) (doc : Json) : Option (Invocation r doc) := do
  let text ← (doc.getObjValAs? String "plpgsqlCommandText").toOption
  if exactInput : doc == environment text then
    match h : CommandBinding.specialize r (some text) with
    | some bound =>
      let ok ← (RoutineContract.check .basicV37 [] bound 1024 {}).toOption
      return ⟨text,exactInput,bound,h,ok.down⟩
    | none => none
  else none

private def checkAll (r : Routine) : (xs : List Json) →
    Option (PLift (∀ x ∈ xs, Nonempty (Invocation r x)))
  | [] => some ⟨by simp⟩
  | x :: xs => do
    let head ← invocation? r x
    let tail ← checkAll r xs
    return ⟨by
      intro y h
      rcases List.mem_cons.mp h with eq | later
      · subst y; exact ⟨head⟩
      · exact tail.down y later⟩

private def eligible (r : Routine) : Bool :=
  r.result == .procedure && r.schema.all (· == "public") && !r.replace &&
    r.properties.isEmpty && r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    match r.body with
    | .plpgsql (.executeSQL (.runtime expression) [] .discard .done) =>
      CommandBinding.parameter r expression
    | _ => false

structure Procedure (source : String) (stmt : Advanced.Statement) (request : Option Json) where
  routine : Routine
  linked : (stmt == .routine routine) = true
  shape : eligible routine = true
  state : LanguageRoutineContract.State
  registration : RegisteredPL source routine (some state)
  installed : InitialCatalog.creation? registration.definition = some state
  checked : registration.registration.before.checkFunctionBodies = true
  schema : registration.registration.certificate.row.schema = "public"
  nonempty : requested request ≠ []
  resolved : ∀ x ∈ requested request, Nonempty (Invocation routine x)

variable {source : String} {stmt : Advanced.Statement} {request : Option Json}

theorem Procedure.specialize (p : Procedure source stmt request) {x : Json}
    (h : x ∈ requested request) :
    Nonempty (StoredPLDefinition source p.routine p.registration.definition (some p.state)
      p.registration.registration.certificate.row.source) ∧ Nonempty (Invocation p.routine x) :=
  ⟨p.registration.compiled p.checked,p.resolved x h⟩

def procedure? (source : String) (stmt : Advanced.Statement) (request : Option Json) :
    Option (Procedure source stmt request) := do
  match parsed : Advanced.parse source, header : Advanced.quotedRoutineHeader? source with
  | .ok (.routine r),some d =>
    if linked : stmt == .routine r then
      if shape : eligible r = true then
        match initial : InitialCatalog.creation? d with
        | some s =>
          let registration ← (registerPL source r (some s) [] 1024 parsed).toOption
          if checks : registration.registration.before.checkFunctionBodies = true ∧
              registration.registration.certificate.row.schema = "public" then
            if nonempty : (requested request).isEmpty = false then
              have same := Option.some.inj (registration.header.symm.trans header)
              return ⟨r,linked,shape,s,registration,by rw [same]; exact initial,checks.1,checks.2,
                by intro h; simp [h] at nonempty,(← checkAll r (requested request)).down⟩
        | none => none
    none
  | _,_ => none

inductive Certificate (source : String) (stmt : Advanced.Statement) (request : Option Json) where
  | function (proof : DynamicEntry.Certificate source stmt request)
  | procedure (proof : Procedure source stmt request)

def certify? (source : String) (stmt : Advanced.Statement) (request : Option Json := none) :
    Option (Certificate source stmt request) := do
  if let .routine r := stmt then
    if r.result == .procedure then return .procedure (← procedure? source stmt request)
  return .function (← DynamicEntry.certify? source stmt request)

private def conditions := [
  "Install this PL/pgSQL procedure in public as the bootstrap role in a fresh PostgreSQL 16.15 database with validation enabled.",
  "Each commandContext.bindings entry supplies the sole non-null text argument in an independent session with default search path, stock built-ins and empty user catalog.",
  "The judgment concerns command typing and discarding the result. No actual argument, planner outcome, execution effects or exception-free execution is assumed."]

def Certificate.conditions : Certificate source stmt request → List String
  | .function p => p.conditions
  | .procedure _ => DynamicInvocationContext.conditions

def Certificate.fields (cert : Certificate source stmt request) (prior : Json) : List (String × Json) :=
  match cert with
  | .function p => p.fields prior
  | .procedure p =>
    let r := p.routine
    let input := Json.mkObj [("position",toJson 1),("name",toJson (r.arguments.head?.bind (·.name))),
      ("type","text"),("field","plpgsqlCommandText")]
    let target := Json.mkObj [("schema",toJson r.schema),("routine",toJson r.name),("binding","argument"),
      ("initialCatalog",.bool false),("callerSupplied",.bool false)]
    let plan := Json.mkObj [("kind","dynamic"),("stage","conditional-plpgsql-body"),("rule","procedure-discard"),
      ("conditions",toJson cert.conditions),("routineKind","procedure"),("resultTypes",.arr #[]),
      ("inputs",toJson [input]),("specialization",target),
      ("obligations",toJson ["registered-declaration","non-null-inputs","command-resolution"])]
    let context := Json.mkObj [("kind","dynamic"),("installation","public"),("schema","public"),
      ("rule","procedure-discard"),("bindings",toJson (requested request)),
      ("policy",toJson (if request.isSome then "supplied-bindings" else "checked-bindings"))]
    [("stage","plpgsql-body"),("commandContext",context),
      ("invocationAssurance",prior.setObjVal! "staticContract" plan)]

end SQLean.PLpgSQL.DynamicInvocationContext
