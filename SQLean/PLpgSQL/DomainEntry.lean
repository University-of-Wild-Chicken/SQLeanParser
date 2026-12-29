import SQLean.PLpgSQL.ArgumentInvocation
import SQLean.PLpgSQL.SignatureEntry

/-! Register and evaluate a PL/pgSQL routine with an external domain.
The separate caller supplies a plain nullable domain over the stated
base with no typmod, checks or default. PostgreSQL type identity alone
cannot establish the premise about its base or constraints. -/
namespace SQLean.PLpgSQL.DomainEntry
open Advanced InitialCatalog LanguageRoutineContract SignatureObligation
open ValueEntry DomainCalls ArgumentInvocation
variable {src : String} {r : Routine}

def base : Form → Advanced.TypeName
  | .integer => .int
  | .text => .text
  | .pair | .overwrite => .array .int

structure Result (d : ValueEntry.Domain src r) where
  registered : SignatureRegistration.Certificate d.failed d.body.target false (d.form.inputs,17000,false)
  storage : typeOid registered.state ⟨base d.form,[]⟩ = .ok d.form.baseOid

def Result.binding {d : ValueEntry.Domain src r} (e : Result d) :
    Binding d e.registered.state :=
  ⟨17000,e.registered.domain,e.registered.signature,d.form.baseOid,rfl,DomainChecks.check false []⟩

theorem Result.exact {d : ValueEntry.Domain src r} (e : Result d)
    (args : d.form.Args) (v : d.form.Value) :
    run d.form e.binding.check args = .ok v ↔ (writes d.form args).2 = v := by
  rw [e.binding.returned]
  exact and_iff_left (fun _ _ => rfl)

structure Input (b : Rejected src r) (target : Name) (form : Form)
    (expected : SignatureRegistration.Shape) where
  registered : SignatureRegistration.Certificate b target false expected
  storage : typeOid registered.state ⟨base form,[]⟩ = .ok form.baseOid
  header : InputBinding.Header b
  named : header.plan.target = target
  filled : InputBinding.Filled header registered.state
  aligned : filled.oid = 17000

theorem Input.shape {b : Rejected src r} {target form expected}
    (e : Input b target form expected) : e.header.plan.apply 17000 = expected := by
  rw [← e.aligned]
  exact Except.ok.inj (e.filled.linked.symm.trans e.registered.signature)

private def result? (outer : Advanced.parse src = .ok (.routine r)) (d : ValueEntry.Domain src r) :
    Option (Result d) := do
  let reg ← SignatureRegistration.certify? outer d.failed d.body.target false (d.form.inputs,17000,false)
  match storage : typeOid reg.state ⟨base d.form,[]⟩ with
  | .ok oid =>
    if h : oid = d.form.baseOid then return ⟨reg,storage.trans (congrArg Except.ok h)⟩
    none
  | _ => none

private def input? (outer : Advanced.parse src = .ok (.routine r)) (b : Rejected src r)
    (target : Name) (form : Form) (expected : SignatureRegistration.Shape) :
    Option (Input b target form expected) := do
  let reg ← SignatureRegistration.certify? outer b target false expected
  let head ← InputBinding.header? b
  let filled ← InputBinding.fill? head reg.state
  match storage : typeOid reg.state ⟨base form,[]⟩ with
  | .ok oid =>
    if h : oid = form.baseOid ∧ head.plan.target = target ∧ filled.oid = 17000 then
      return ⟨reg,storage.trans (congrArg Except.ok h.1),head,h.2.1,filled,h.2.2⟩
    none
  | _ => none

def AdmittedInput (amounts : Option (Nat × Nat)) (x : Option Int) : Prop :=
  ∀ v, x = some v → minimum (amounts.getD (0,0)).1 (amounts.getD (0,0)).2 ≤ v ∧ v ≤ 2147483647

def returned (amounts : Option (Nat × Nat)) (x : Option Int) :=
  match amounts with
  | none => x
  | some (a,b) => x.map (fun n => n - a - b)

/-- Both subtractions must be safe. Allow SQL NULL independently of the range bound. -/
theorem positiveExact (init x : Option Int) (steps : Option (Nat × Nat)) (ok : AdmittedInput steps x)
    (v : Option Int) :
    positiveRun false [] init x steps = .ok v ↔ returned steps x = v := by
  cases steps with
  | none =>
    change Except.ok (ε := String) x = .ok v ↔ x = v
    exact ⟨Except.ok.inj,congrArg Except.ok⟩
  | some step =>
    obtain ⟨a,b⟩ := step
    rw [subtract init x a b ok]
    exact ⟨Except.ok.inj,congrArg Except.ok⟩

variable {p : DomainCalls.Plan r}

inductive Linked (src : String) : DomainCalls.Plan r → Type where
  | writes {body : BodyTransfer.DomainProof r} {form align} (b : Rejected src r true)
      (declared : (r.result == .scalar ⟨.named none body.target,[]⟩) = true)
      (absent : typeOid b.initial ⟨.named none body.target,[]⟩ = .error (.sql "42704"))
      (e : Result ⟨b,body,form,align,declared,absent⟩) :
      Linked src (.writes body form align)
  | positive {w : BodyTransfer.PositiveProof r} (b : Rejected src r)
      (e : Input b w.target .integer ([17000],17000,false))
      (initial : Option Int) (steps : Option (Nat × Nat))
      (operands : positiveValues? w = some (initial,steps)) :
      Linked src (.positive w)
  | equal {op t h} (b : Rejected src r)
      (e : Input b t .pair ([17000,17000],16,false)) :
      Linked src (.equal op t h)

def Linked.initial : Linked src p → State
  | .writes b .. | .positive b .. | .equal b .. => b.initial

theorem Linked.unavailable (c : Linked src p) :
    ¬ Nonempty (PostgresScript.PLDefinition.RegisteredPL src r (some c.initial)) := by
  cases c with
  | writes _ _ _ e | positive _ e _ _ _ | equal _ e =>
    exact e.registered.noStockRegistration

/-- Every installation uses the exact original routine and PL validator. -/
theorem Linked.validated (c : Linked src p) :
    ∃ s : State, s.checkFunctionBodies = true ∧
      Nonempty (PostgresScript.PLDefinition.RegisteredPL src r (some s)) := by
  cases c with
  | writes _ _ _ e | positive _ e _ _ _ | equal _ e =>
    exact ⟨e.registered.state,e.registered.enabled,⟨e.registered.registration⟩⟩

private def link? (outer : Advanced.parse src = .ok (.routine r)) :
    (p : DomainCalls.Plan r) → Option (Linked src p)
  | .writes body form align => do
    let b ← refusal? src r true
    if declared : r.result == .scalar ⟨.named none body.target,[]⟩ then
      match absent : typeOid b.initial ⟨.named none body.target,[]⟩ with
      | .error (.sql "42704") =>
        let entry ← result? outer ⟨b,body,form,align,declared,absent⟩
        return .writes b declared absent entry
      | _ => none
    else none
  | .positive w => do
    let b ← refusal? src r
    let e ← input? outer b w.target .integer ([17000],17000,false)
    match ab : positiveValues? w with
    | some (init,steps) => return .positive b e init steps ab
    | none => none
  | .equal _ t _ => do
    let b ← refusal? src r
    return .equal b (← input? outer b t .pair ([17000,17000],16,false))

/-- The exact plan used by the independently checked invocation.
In particular, two decrements with the same total are not interchangeable. -/
def invocationPlan : ArgumentInvocation.Certificate r → Option (DomainCalls.Plan r)
  | .domain p _ => some p
  | .decrement w .. => some (.positive w)
  | _ => none

private theorem selectedPlan {e : ArgumentInvocation.Certificate r}
    (selected : DomainCalls.project? r = some p)
    (read : ArgumentInvocation.check? r p.pending = some e) : invocationPlan e = some p := by
  unfold ArgumentInvocation.check? at read
  rw [selected] at read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  dsimp only at read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  split at read
  · split at read
    · cases read
      rfl
    · obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp read
      cases result
      rfl
  · obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp read
    cases result
    rfl

structure Certificate (src : String) (r : Routine) where
  outer : Advanced.parse src = .ok (.routine r)
  plan : DomainCalls.Plan r
  selected : DomainCalls.project? r = some plan
  names : SignatureRegistration.installationNames r plan.target = true
  installation : Linked src plan
  entry : ArgumentInvocation.Certificate r
  read : ArgumentInvocation.check? r plan.pending = some entry
  aligned : invocationPlan entry = some plan
  decided : entry.issue = none

def certify? (src : String) : Option (Σ r : Routine, Certificate src r) := do
  match outer : Advanced.parse src with
  | .ok (.routine r) =>
    let ⟨p,selected⟩ ← (DomainCalls.project? r).attach
    let ⟨ordinaryNames⟩ ← if h : SignatureRegistration.installationNames r p.target then
      some (PLift.up h) else none
    let linked ← link? outer p
    let ⟨e,read⟩ ← (ArgumentInvocation.check? r p.pending).attach
    if ok : e.issue = none then return ⟨r,outer,p,selected,ordinaryNames,linked,e,read,selectedPlan selected read,ok⟩
    none
  | _ => none


def Certificate.conditions (c : Certificate src r) : List String :=
  c.entry.conditions ++ [
    "The initial CREATE fails with 42704. In a separate fresh PostgreSQL 16.15 catalog, keep the default search path and install the domain and its array in public before registering the same function with validation enabled.",
    "Install the displayed nullable domain over its stock base in public, with no typmod, default, NOT NULL or CHECK. Use the same binding for every occurrence, including local variables and return conversions."]

end SQLean.PLpgSQL.DomainEntry
