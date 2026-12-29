import SQLean.PLpgSQL.ArgumentInvocation
import SQLean.PLpgSQL.SignatureEntry

/-! Missing ordinary scalar inputs. Check the same declaration after supplying
one public scalar and its array. For the Boolean wrapper, install and compile
the helper first and give its actual registered identity to the wrapper.
The base representation and enum labels are separate catalog assumptions. -/
namespace SQLean.PLpgSQL.ScalarArgument

open Advanced InitialCatalog LanguageRoutineContract PostgresScript.PLDefinition
open SignatureObligation SignatureRegistration
open Lean (Json toJson)

variable {src : String} {r : Routine} {t fn : Name} {b : Rejected src r}

private def requireProof (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

/-- A checked CREATE in the given state, with the exact non-STRICT scalar
signature. The validator runs before the registration is accepted. -/
structure Installed (src : String) (r : Routine) (s : State) (name : Name) (shape : Shape) where
  parsed : Advanced.parse src = .ok (.routine r)
  enabled : s.checkFunctionBodies = true
  path : s.searchPath = ["pg_catalog","public"]
  registration : RegisteredPL src r (some s)
  checked : registerPL src r (some s) [] 1024 parsed = .ok registration
  identity : registration.registration.certificate.row.toIdentity = ⟨"public",name,shape.1⟩
  nonStrict : registration.registration.certificate.row.strict = false
  signature : rowShape registration.registration.certificate.row = shape

theorem Installed.compiled {s name shape} (p : Installed src r s name shape) :
    Nonempty (StoredPLDefinition src r p.registration.definition (some s)
      p.registration.registration.certificate.row.source) := by
  apply p.registration.compiled
  rw [← Option.some.inj p.registration.registration.supplied]
  exact p.enabled

private def install? (parsed : Advanced.parse src = .ok (.routine r)) (s : State)
    (name : Name) (shape : Shape) : Option (Installed src r s name shape) := do
  let ⟨enabled⟩ ← requireProof (s.checkFunctionBodies = true)
  let ⟨path⟩ ← requireProof (s.searchPath = ["pg_catalog","public"])
  match checked : registerPL src r (some s) [] 1024 parsed with
  | .error _ => none
  | .ok p =>
    let row := p.registration.certificate.row
    let ⟨ident⟩ ← requireProof (row.toIdentity = ⟨"public",name,shape.1⟩)
    let ⟨nonStrict⟩ ← requireProof (row.strict = false)
    let ⟨signature⟩ ← requireProof (rowShape row = shape)
    return ⟨parsed,enabled,path,p,checked,ident,nonStrict,signature⟩

/-- SignatureRegistration.model supplies precisely the ordinary scalar and
array lookup facts. It does not determine the type's representation. -/
private def beforeHelper (s : State) (r : Routine) (t fn : Name) : State :=
  model {s with closedRoutines := [r.name,fn]} t false

private def helperSQL (t fn : Name) : String :=
  "CREATE FUNCTION \"" ++ fn ++ "\"(\"" ++ t ++ "\", \"" ++ t ++
  "\") RETURNS BOOLEAN LANGUAGE plpgsql IMMUTABLE AS $$ BEGIN " ++
  "IF $1 IS NULL AND $2 IS NULL THEN RETURN TRUE; " ++
  "ELSE RETURN $1::int = $2::int; END IF; END; $$;"

private def helperInput (t fn : Name) : Json :=
  Json.mkObj [("type",toJson t),("representation","binary-int4"),
    ("definition",toJson (helperSQL t fn))]

/-- The routine used to derive comparison semantics is the one parsed from
the helper text. Do not identify two routines by their spelling alone. -/
private theorem parsedHelper {d : ScalarHelper.Definition} {input : Json} {text : String}
    (source : (input.getObjValAs? String "definition").toOption = some text)
    (found : ScalarHelper.resolve? r t fn input = some d) :
    Advanced.parse text = .ok (.routine d.helper) := by
  unfold ScalarHelper.resolve? at found
  rw [source] at found
  obtain ⟨_,same,rest⟩ := Option.bind_eq_some_iff.mp found
  cases same
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨stmt,read,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  cases h : Advanced.parse text <;> rw [h] at read
  · contradiction
  · exact congrArg Except.ok (Option.some.inj read)

abbrev comparisonShape : Shape := ([17000,17000],16,false)

structure Helper (r : Routine) (s : State) (t fn : Name) where
  names : (freshName fn && fn != r.name && fn != t && fn != "_" ++ t) = true
  definition : ScalarHelper.Definition
  resolved : ScalarHelper.resolve? r t fn (helperInput t fn) = some definition
  target : definition.comparison.plan.target = t
  bothNull : definition.comparison.plan.bothNull = true
  fallback : definition.comparison.plan.fallback = none
  calledOnNull : definition.strict = false
  registered : Installed (helperSQL t fn) definition.helper (beforeHelper s r t fn) fn comparisonShape
  immutable : registered.registration.registration.certificate.row.volatility = "i"
  freshCatalog : (beforeHelper s r t fn).existing = []

def Helper.after {s : State} (h : Helper r s t fn) : State :=
  {beforeHelper s r t fn with existing := [h.registered.registration.registration.certificate.row.toIdentity]}

theorem Helper.unique {s : State} (h : Helper r s t fn) :
    fn ∈ h.after.closedRoutines ∧ h.after.existing = [⟨"public",fn,[17000,17000]⟩] := by
  refine ⟨by simp [after,beforeHelper,model],?_⟩
  simp [after,h.registered.identity,comparisonShape]

/-- Execute the registered helper on the original argument pair. A single
NULL is propagated, while two NULLs enter the explicit true branch. -/
theorem Helper.execution {s : State} (h : Helper r s t fn) (x y : Option Int) :
    ScalarHelper.Execution h.definition.comparison.plan h.definition.strict x y
      (ScalarHelper.evaluate ⟨t,true,none⟩ false x y) ∧
    ∀ other, ScalarHelper.Execution h.definition.comparison.plan h.definition.strict x y other →
      other = ScalarHelper.evaluate ⟨t,true,none⟩ false x y := by
  have same : h.definition.comparison.plan = ⟨t,true,none⟩ := by
    change BodyTransfer.Comparison.mk h.definition.comparison.plan.target
      h.definition.comparison.plan.bothNull h.definition.comparison.plan.fallback = _
    rw [h.target,h.bothNull,h.fallback]
  rw [same,h.calledOnNull]
  exact ⟨ScalarHelper.evaluate_iff.mp rfl,fun _ p => (ScalarHelper.evaluate_iff.mpr p).symm⟩

private def helper? (r : Routine) (s : State) (t fn : Name) : Option (Helper r s t fn) := do
  let ⟨names⟩ ← requireProof ((freshName fn && fn != r.name && fn != t && fn != "_" ++ t) = true)
  let doc := helperInput t fn
  let ⟨source⟩ ← requireProof ((doc.getObjValAs? String "definition").toOption = some (helperSQL t fn))
  let ⟨d,resolved⟩ ← (ScalarHelper.resolve? r t fn doc).attach
  let ⟨target⟩ ← requireProof (d.comparison.plan.target = t)
  let ⟨both⟩ ← requireProof (d.comparison.plan.bothNull = true)
  let ⟨fallback⟩ ← requireProof (d.comparison.plan.fallback = none)
  let ⟨nonStrict⟩ ← requireProof (d.strict = false)
  let base := beforeHelper s r t fn
  let installed ← install? (parsedHelper source resolved) base fn comparisonShape
  let ⟨immutable⟩ ← requireProof (installed.registration.registration.certificate.row.volatility = "i")
  let ⟨empty⟩ ← requireProof (base.existing = [])
  return ⟨names,d,resolved,target,both,fallback,nonStrict,installed,immutable,empty⟩

/-- The one missing type fills every occurrence in the real header. -/
structure Binding (b : Rejected src r) (t : Name) (s : State) (shape : Shape) where
  names : installationNames r t = true
  header : InputBinding.Header b
  target : header.plan.target = t
  filled : InputBinding.Filled header s
  oid : filled.oid = 17000
  inputs : header.plan.apply 17000 = shape
  array : typeOid s ⟨.array (.named none t),[]⟩ = .ok 17001
  registered : Installed src r s r.name shape

theorem Binding.signature {s shape} (p : Binding b t s shape) :
    LanguageRoutineContract.signature s b.decl = .ok shape := by
  rw [← p.inputs,← p.oid]
  exact p.filled.linked

private def bind? (outer : Advanced.parse src = .ok (.routine r)) (b : Rejected src r)
    (t : Name) (s : State) (shape : Shape) : Option (Binding b t s shape) := do
  let ⟨names⟩ ← requireProof (installationNames r t = true)
  let header ← InputBinding.header? b
  let ⟨target⟩ ← requireProof (header.plan.target = t)
  let filled ← InputBinding.fill? header s
  let ⟨oid⟩ ← requireProof (filled.oid = 17000)
  let ⟨inputs⟩ ← requireProof (header.plan.apply 17000 = shape)
  match array : typeOid s ⟨.array (.named none t),[]⟩ with
  | .ok 17001 => return ⟨names,header,target,filled,oid,inputs,array,← install? outer s r.name shape⟩
  | _ => none

/-- Parameterize over the installed enum, including one with no labels.
There is no fixture list and no finite sampling of suffixes. -/
structure EnumLabels where
  labels : List String
  unique : labels.Nodup
  valid : ∀ x ∈ labels, x.utf8ByteSize < 64 ∧ x.contains '\u0000' = false

def EnumLabels.admits (e : EnumLabels) (x : Option String) : Prop :=
  x = none ∨ ∃ label ∈ e.labels, some label = x

private theorem labelImage (suffix : String) (e : EnumLabels) (v : Option String) :
    v ∈ ScalarPlanning.enumValues e.labels suffix none ↔
      ∃ x, e.admits x ∧ ScalarCalls.suffixValue suffix x = v := by
  simp only [ScalarPlanning.enum_iff,ScalarPlanning.matchesNull,Option.all,and_true,
    EnumLabels.admits]

/-- Index the installation by the actual reported operation. In particular
there is no constructor for a binary equality, a domain or a composite. -/
inductive Installation (b : Rejected src r) : ArgumentInvocation.Certificate r → Type where
  | identity {t block body proof}
      (binding : Binding b t (model b.initial t false) ([17000],17000,false))
      (transfer : ∀ v : Option Int, BodyDefect.Transfers v r.arguments block v ∧
        ∀ w, BodyDefect.Transfers v r.arguments block w → w = v) :
      Installation b (.identity t block body proof)
  | label {t suffix op eq}
      (binding : Binding b t (model b.initial t false) ([17000],25,false))
      (transfer : BodyEffects.Operation.Law (.appendLabel t suffix))
      (image : ∀ e : EnumLabels, ∀ v, v ∈ ScalarPlanning.enumValues e.labels suffix none ↔
        ∃ x, e.admits x ∧ ScalarCalls.suffixValue suffix x = v) :
      Installation b (.label t suffix op eq)
  | negate {t fn op eq total}
      (helper : Helper r b.initial t fn)
      (binding : Binding b t helper.after comparisonShape) :
      Installation b (.negate t fn op eq total)

private def installEntry? (outer : Advanced.parse src = .ok (.routine r)) (b : Rejected src r) :
    (entry : ArgumentInvocation.Certificate r) → Option (Installation b entry)
  | .identity t _ _ proof => do
    let binding ← bind? outer b t (model b.initial t false) ([17000],17000,false)
    return .identity binding (fun v => proof.exact v)
  | .label t suffix op eq => do
    let binding ← bind? outer b t (model b.initial t false) ([17000],25,false)
    return .label binding (eq ▸ op.transfer) (labelImage suffix)
  | .negate t fn .. => do
    let helper ← helper? r b.initial t fn
    let binding ← bind? outer b t helper.after comparisonShape
    return .negate helper binding
  | _ => none

structure Certificate (src : String) (r : Routine) where
  outer : Advanced.parse src = .ok (.routine r)
  refused : Rejected src r
  diagnostic : SelectContract.Diagnostic
  initial : registerPL src r (some refused.initial) [] 1024 outer = .error (.invalid diagnostic)
  missing : diagnostic.code = "postgresql.42704"
  plan : ScalarCalls.Plan r
  projected : ScalarCalls.project? r = some plan
  entry : ArgumentInvocation.Certificate r
  selected : ArgumentInvocation.check? r plan.pending = some entry
  installed : Installation refused entry

theorem Certificate.unavailable (c : Certificate src r) :
    ¬ Nonempty (RegisteredPL src r (some c.refused.initial)) := by
  rintro ⟨p⟩
  have failed := c.refused.rejected
  rw [Option.some.inj p.registration.supplied,Option.some.inj (c.refused.read.symm.trans p.header),
      p.registration.certificate.types] at failed
  contradiction

def certify? (src : String) : Option (Σ r : Routine, Certificate src r) := do
  match outer : Advanced.parse src with
  | .ok (.routine r) =>
    let ⟨plan,projected⟩ ← (ScalarCalls.project? r).attach
    let ⟨entry,selected⟩ ← (ArgumentInvocation.check? r plan.pending).attach
    let b ← refusal? src r
    match initial : registerPL src r (some b.initial) [] 1024 outer with
    | .error (.invalid d) =>
      let ⟨missing⟩ ← requireProof (d.code = "postgresql.42704")
      let installed ← installEntry? outer b entry
      return ⟨r,outer,b,d,initial,missing,plan,projected,entry,selected,installed⟩
    | _ => none
  | _ => none

private def assumptions {entry : ArgumentInvocation.Certificate r} :
    Installation b entry → List String
  | .identity .. =>
    ["Use a public, non-domain base type with binary int4 representation and stock int4 input and output semantics. Each input is SQL NULL or a signed int4 payload. The result preserves the input."]
  | .label .. =>
    ["Use a public enum with any distinct UTF8 labels of at most 63 bytes, without NUL, and stock enum output. The result appends the displayed suffix to the label and preserves SQL NULL."]
  | .negate .. =>
    ["Use a public base type with binary int4 representation and stock int4 input and output semantics. Supply binary casts to and from int4. Both arguments are independently SQL NULL or signed int4 payloads.",
     "Before the wrapper, install only the indicated immutable, non-STRICT public Boolean helper on two arguments of this type. It returns true for two NULLs and otherwise compares the int4 casts with stock equality. This is the sole visible overload. The wrapper negates that result, preserving SQL NULL."]

def Certificate.conditions (c : Certificate src r) : List String :=
  c.entry.conditions ++ [
    "The initial CREATE fails with 42704. In a separate fresh PostgreSQL 16.15 catalog with effective search path pg_catalog, public, supply the named scalar and its array, then compile this same PL/pgSQL declaration with check_function_bodies enabled.",
    "Use bootstrap privileges, distinct type I/O function names, stock settings and no competing objects or later changes. The symbolic type OIDs do not prescribe actual allocated OIDs."] ++
  assumptions c.installed

end SQLean.PLpgSQL.ScalarArgument
