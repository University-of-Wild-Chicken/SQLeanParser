import SQLean.PLpgSQL.InitialInlineType
import SQLean.PLpgSQL.InlineTypes
import SQLean.PLpgSQL.CompositeReturn
import SQLean.InitialCatalog.SignatureRegistration

/-! A missing type prevents compilation of a DO block in the initial catalog.
Recompile the same stored text in a separate catalog before judging its
writes. The supplied declaration, the checker for local assignments and
the independent compact profile must agree on the binding and outcome. -/
namespace SQLean.PLpgSQL.InlineEntry
open Advanced LanguageRoutineContract InitialCatalog PostgresScript.PLDefinition BodyTransfer
open Lean (Json)
variable {src name : String} {p : PLProgram}

private def requireProof (P : Prop) [Decidable P] : Option (PLift P) :=
  if h : P then some ⟨h⟩ else none

def predicateBase (array : Bool) : Nat := if array then 1007 else 23

structure Helper (doc : Json) (array : Bool) where
  sql : String
  text : doc.getObjValAs? (List String) "checks" = .ok [sql]
  routine : Routine
  parsed : Advanced.parse sql = .ok (.routine routine)
  prior : State
  initial : initialRoutineState ["is_positive"] = some prior
  enabled : prior.checkFunctionBodies = true
  registration : RegisteredPL sql routine (some prior)
  accepted : registerPL sql routine (some prior) [] 1024 parsed = .ok registration
  identity : registration.registration.certificate.row.toIdentity =
    ⟨"public","is_positive",[predicateBase array]⟩
  declared : SignatureRegistration.rowShape registration.registration.certificate.row =
    ([predicateBase array],16,false)
  immutable : registration.registration.certificate.row.volatility = "i"
  notStrict : registration.registration.certificate.row.strict = false

private def checkHelper? (doc : Json) (array : Bool) : Option (Helper doc array) := do
  match text : doc.getObjValAs? (List String) "checks" with
  | .ok [sql] =>
    match parsed : Advanced.parse sql with
    | .ok (.routine r) =>
      let ⟨s,initial⟩ ← (initialRoutineState ["is_positive"]).attach
      let ⟨enabled⟩ ← requireProof (s.checkFunctionBodies = true)
      match accepted : registerPL sql r (some s) [] 1024 parsed with
      | .ok registered =>
        let row := registered.registration.certificate.row
        let ⟨identity⟩ ← requireProof (row.toIdentity = ⟨"public","is_positive",[predicateBase array]⟩)
        let ⟨declared⟩ ← requireProof (SignatureRegistration.rowShape row = ([predicateBase array],16,false))
        let ⟨immutable⟩ ← requireProof (row.volatility = "i")
        let ⟨notStrict⟩ ← requireProof (row.strict = false)
        return ⟨sql,text,r,parsed,s,initial,enabled,registered,accepted,identity,declared,immutable,notStrict⟩
      | _ => none
    | _ => none
  | _ => none

inductive Installation (target : Name) : InlinePlan → Type where
  | record (widths : List Nat) : Installation target (.into widths)
  | domain {array : Bool} {xs : List Nat}
      (helper : Helper (InlineTypes.binding target (.positive array xs)) array) :
      Installation target (.positive array xs)
  | hstore (key v : String) (named : target = "hstore") : Installation target (.hstore key v)

def Installation.project {plan : InlinePlan} (s : State) : Installation name plan → State
  | .record _ => CompositeReturn.project s name [("a",23),("b",23)]
  | .domain h =>
    SignatureRegistration.model
      {h.prior with existing := [h.registration.registration.certificate.row.toIdentity]} name false
  | .hstore .. =>
    -- The language catalog has no model of every auxiliary extension object.
    {SignatureRegistration.model s name false with closedTypes := false}

private def install? (target : Name) : (plan : InlinePlan) → Option (Installation target plan)
  | .into widths => do
    -- A wider target list fails during query preparation, before assignment.
    guard (widths.all (· ≤ 1664))
    return .record widths
  | .positive array xs => do
    guard (target != "is_positive")
    return .domain (← checkHelper? (InlineTypes.binding target (.positive array xs)) array)
  | .hstore key v => do
    let ⟨named⟩ ← requireProof (target = "hstore")
    return .hstore key v named

def composite : InlinePlan → Bool
  | .into _ => true
  | _ => false

def environment (w : LocalEntry.Inline p) : Json :=
  InlineTypes.environment "plpgsqlLocalBinding" (InlineTypes.binding w.body.target w.body.plan)

structure Outcome where
  state : Option String
  value : Option String
  failedWrite : Option Nat
  deriving DecidableEq

def evaluate : InlinePlan → Outcome
  | .into widths =>
    let bad := LocalEntry.into true 2 widths
    ⟨bad.map (fun _ => "42804"),none,bad⟩
  | .positive _ xs =>
    let bad := LocalEntry.failure (· != 0) xs
    ⟨bad.map (fun _ => "23514"),none,bad⟩
  | .hstore key v => ⟨none,[(key,v)].lookup key,none⟩

theorem positivePass (xs : List Nat) (array : Bool) :
    (evaluate (.positive array xs)).state = none ↔ ∀ x ∈ xs, x ≠ 0 := by
  simp [evaluate,LocalEntry.passes]

theorem intoPass (xs : List Nat) :
    (evaluate (.into xs)).state = none ↔ ∀ x ∈ xs, x = 2 := by
  simp [evaluate,LocalEntry.strict]

theorem positiveFailure (xs ys : List Nat) (array : Bool) (prior : ∀ x ∈ xs, x ≠ 0) :
    evaluate (.positive array (xs ++ 0 :: ys)) = ⟨some "23514",none,some (xs.length + 1)⟩ := by
  have h := LocalEntry.first (· != 0) xs 0 ys (by simpa using prior) rfl
  simp [evaluate,h]

theorem widthFailure (xs ys : List Nat) (w : Nat) (prior : ∀ x ∈ xs, x = 2) (bad : w ≠ 2) :
    evaluate (.into (xs ++ w :: ys)) = ⟨some "42804",none,some (xs.length + 1)⟩ := by
  have h := LocalEntry.first (fun a => !true || a == 2) xs w ys
    (by simpa using prior) (by simp [bad])
  simp only [evaluate,LocalEntry.into,h,Option.map_some]

theorem readsOwnWrite (key v : String) :
    evaluate (.hstore key v) = ⟨none,some v,none⟩ := by
  simp [evaluate,List.lookup]

def extract (r : ResolvedLocals.Result) := Outcome.mk r.state r.value r.failedWrite

structure Certificate (source : String) (p : PLProgram) where
  outer : Advanced.parse source = .ok (.doBlock p)
  refusal : InitialInlineType.Refusal source p
  localUse : LocalEntry.Inline p
  chosen : LocalEntry.inline? p = some localUse
  named : refusal.site.typeName = localUse.body.target
  installation : Installation localUse.body.target localUse.body.plan
  state : State
  projected : state = installation.project refusal.state
  lawful : legal state = true
  access : InlineAccess (some state)
  resolved : typeOid state refusal.site.written = .ok 17000
  companion : typeOid state ⟨.array (.named none localUse.body.target),[]⟩ = .ok 17001
  kind : localRecord? (inlineContext (some state)) refusal.site.written = some (composite localUse.body.plan)
  compiled : CompiledBlock refusal.stored p (inlineContext (some state))
  call : ResolvedLocals.Inline (environment localUse).compress p
  instantiated : ResolvedLocals.inline? (environment localUse).compress p = some call
  aligned : call.localProof = localUse
  value : extract call.result = evaluate localUse.body.plan
  compact : InlineTypes.Checked "{\"tables\":[]}" source p
  sameBody : compact.stored = refusal.stored
  environmentMatch : (compact.projection.json.getObjVal? "environment").toOption.map Json.compress = some (environment localUse).compress
  resultMatch : (compact.projection.json.getObjVal? "resolvedLocal").toOption.map Json.compress = some (call.result.report true).compress
  target : call.result.target = refusal.site.typeName

theorem Certificate.stock (c : Certificate src p) :
    ¬ Nonempty (CompiledBlock c.refusal.stored p (inlineContext (some c.refusal.state))) :=
  c.refusal.noCompilation

theorem Certificate.agreement (c : Certificate src p) :
    c.call.result.state = (evaluate c.localUse.body.plan).state ∧
    c.call.result.failedWrite = (evaluate c.localUse.body.plan).failedWrite ∧
    c.call.result.value = (evaluate c.localUse.body.plan).value :=
  ⟨congrArg Outcome.state c.value,congrArg Outcome.failedWrite c.value,congrArg Outcome.value c.value⟩

private theorem selected {w : LocalEntry.Inline p} {call : ResolvedLocals.Inline src p}
    (chosen : LocalEntry.inline? p = some w) (found : ResolvedLocals.inline? src p = some call) :
    call.localProof = w := by
  unfold ResolvedLocals.inline? at found
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp found
  have eq := Option.some.inj (ha.symm.trans chosen)
  subst a
  split at rest
  · cases rest; rfl
  · contradiction

def certify? (outer : Advanced.parse src = .ok (.doBlock p)) : Option (Certificate src p) := do
  let stock ← InitialInlineType.certify? src p
  let ⟨w,chosen⟩ ← (LocalEntry.inline? p).attach
  let t := w.body.target
  guard (SignatureRegistration.freshName t && !t.startsWith "_" && t.utf8ByteSize < 63 &&
    SignatureRegistration.freshName ("_" ++ t))
  let ⟨named⟩ ← requireProof (stock.site.typeName = t)
  let installed ← install? t w.body.plan
  let s := installed.project stock.state
  let ⟨lawful⟩ ← requireProof (legal s = true)
  let ⟨access⟩ ← (checkPLAccess (some s)).toOption
  let ctx := inlineContext (some s)
  match resolved : typeOid s stock.site.written, arr : typeOid s ⟨.array (.named none t),[]⟩ with
  | .ok 17000, .ok 17001 =>
    let ⟨kind⟩ ← requireProof (localRecord? ctx stock.site.written = some (composite w.body.plan))
    let compiled ← (checkBlock stock.stored p ctx).toOption
    let ⟨call,invoked⟩ ← (ResolvedLocals.inline? (environment w).compress p).attach
    let ⟨value⟩ ← requireProof (extract call.result = evaluate w.body.plan)
    let compact ← InlineTypes.certify? "{\"tables\":[]}" src p
    have sameBody := Option.some.inj (compact.extracted.symm.trans stock.extracted)
    let ⟨environmentMatch⟩ ← requireProof ((compact.projection.json.getObjVal? "environment").toOption.map Json.compress =
      some (environment w).compress)
    let ⟨resultMatch⟩ ← requireProof ((compact.projection.json.getObjVal? "resolvedLocal").toOption.map Json.compress =
      some (call.result.report true).compress)
    let ⟨target⟩ ← requireProof (call.result.target = stock.site.typeName)
    return ⟨outer,stock,w,chosen,named,installed,s,rfl,lawful,access,resolved,arr,kind,compiled,call,invoked,
      selected chosen invoked,value,compact,sameBody,environmentMatch,resultMatch,target⟩
  | _,_ => none


def check? (source : String) : Option (Σ p : PLProgram, Certificate source p) := do
  match parsed : Advanced.parse source with
  | .ok (.doBlock p) => return ⟨p,← certify? parsed⟩
  | _ => none

def Certificate.report (c : Certificate src p) : Json :=
  Json.mkObj [("kind","inline-local"),("initialSqlstate","42704"),("compiled",.bool true),
    ("environment",environment c.localUse),("resolvedLocal",c.call.result.report true)]

def Certificate.conditions (c : Certificate src p) : List String :=
  let setup := match c.localUse.body.plan with
    | .into _ => "Install a public composite with exactly two live integer attributes a and b. Set plpgsql.extra_errors to strict_multi_assignment before compiling the block."
    | .positive .. => "Register the displayed immutable predicate with check_function_bodies enabled, then install the named nullable domain with one CHECK calling that predicate on VALUE. Write positions count explicit initializers and assignments, excluding an implicit NULL."
    | .hstore .. => "Install hstore 1.8 in public with its stock subscript handler before compiling the block."
  ["In the initial database the inline handler rejects the block with 42704. The body judgment recompiles the unchanged text in a separate fresh UTF8 PostgreSQL 16.15 database with bootstrap access, default search path and no competing objects.", setup] ++
    c.call.result.assumptions

end SQLean.PLpgSQL.InlineEntry
