import SQLean.PLpgSQL.DomainPlanning
import SQLean.PLpgSQL.ScalarPlanning
import SQLean.PLpgSQL.CompositeTransfer

/-! Conditional first use with a named argument or result type. A compact
schema has no catalog facts about these names. Give the exact requirements
of a successful invocation, independently of any CREATE completion. -/
namespace SQLean.PLpgSQL.ArgumentInvocation
open Advanced CompositeArithmetic CompositeTransfer
open Lean (Json toJson)

/-- The two nonnegative decrements yield a single lower bound on input.
NULL propagates through both operations on the nullable domain. -/
def minimum (a b : Nat) : Int := -2147483648 + a + b

theorem subtract (init x : Option Int) (a b : Nat)
    (fits : ∀ n, x = some n → minimum a b ≤ n ∧ n ≤ 2147483647) :
    DomainCalls.positiveRun false [] init x (some (a,b)) =
      .ok (x.map (fun n => n - a - b)) := by
  cases x with
  | none => rfl
  | some n =>
    have h := fits n rfl
    unfold minimum at h
    have h₁ : ¬InvocationFlow.OutOfRange (n - a) := by unfold InvocationFlow.OutOfRange; omega
    have h₂ : ¬InvocationFlow.OutOfRange (n - a - b) := by unfold InvocationFlow.OutOfRange; omega
    simp [DomainCalls.positiveRun,DomainCalls.write,DomainChecks.check,
      DomainPlanning.decrement_some,h₁,h₂,bind,Except.bind]
    <;> rfl

/-- Named field lookups make layout order irrelevant. NULL rows are
represented by their NULL cells, as in CompositeTransfer.inputs?. -/
inductive Admitted : Plan → Row → Option Int → Prop where
  | transition (first : row.lookup a = some (.number .i4 x))
      (second : row.lookup b = some (.number .i4 y))
      (range : ∀ z, n = some z → Width.i4.fits z)
      (sums : ∀ z, n = some z → allNull row = false →
        (x.map (· + z)).all Width.i4.fits ∧ (y.map (· + 1)).all Width.i4.fits) :
      Admitted (.state ty (.transition a b)) row n
  | divide (first : row.lookup a = some (.number .i4 x))
      (second : row.lookup b = some (.number .i4 y))
      (safe : ∀ i j, x = some i → y = some j → j ≠ 0 ∧ Width.i4.fits (i.tdiv j)) :
      Admitted (.state ty (.finish a (some b))) row none
  | narrow (first : row.lookup a = some (.number .i4 x)) (range : x.all Width.i4.fits) :
      Admitted (.state ty (.finish a none)) row none
  | compare (first : row.lookup a = some (.number .i4 x)) :
      Admitted (.predicate ty a k) row none

theorem Admitted.total (h : Admitted p row n) : ∃ v, Execution p row n (.ok v) := by
  cases h with
  | @transition _ _ _ a b x y first second range sums =>
    have ok : ∃ v, accumulate row a b .i4 .i4 x y n = .ok v := by
      cases n with
      | none => exact ⟨_,rfl⟩
      | some z =>
        cases fresh : allNull row with
        | true =>
          rw [accumulate_fresh fresh]
          have hz := range z rfl
          rw [convert_ok.mpr ⟨rfl,show (some z).all Width.i4.fits from hz⟩]
          exact ⟨_,rfl⟩
        | false =>
          rw [accumulate_update fresh]
          obtain ⟨left,right⟩ := sums z rfl fresh
          rw [convert_ok.mpr ⟨rfl,left⟩,convert_ok.mpr ⟨rfl,right⟩]
          exact ⟨_,rfl⟩
    obtain ⟨v,hv⟩ := ok
    refine ⟨v,?_⟩
    rw [← hv]
    exact .transition first second
  | @divide x y ty _ _ _ first second safe =>
    have ok : ∃ v, CompositeArithmetic.divide .i4 .i4 x y = .ok v := by
      cases x with
      | none => exact ⟨_,rfl⟩
      | some i =>
        cases y with
        | none => exact ⟨_,rfl⟩
        | some j =>
          have s := safe i j rfl rfl
          exact ⟨some (i.tdiv j),(divide_success _ _ _ _).2 ⟨s.1,s.2,s.2,rfl⟩⟩
    obtain ⟨v,hv⟩ := ok
    have run := Execution.divide (ty := ty) first second
    rw [hv] at run
    exact ⟨.number v,run⟩
  | @narrow ty _ _ x first range =>
    have run := Execution.narrow (ty := ty) first
    rw [convert_ok.mpr ⟨rfl,range⟩] at run
    exact ⟨_,run⟩
  | compare first => exact ⟨_,.compare first⟩

private def binding {r : Routine} (p : DomainCalls.Plan r) : Json :=
  Json.mkObj [
    ("schema","public"),("layers",toJson [p.target]),("baseOid",toJson p.base),
    ("typmod",toJson (-1 : Int)),("notNull",toJson false),("checks",.arr #[]),("default",.null)]

private def plain {r : Routine} (p : DomainCalls.Plan r) : Json :=
  Json.mkObj [("tables",.arr #[]),("plpgsqlLocalBinding",binding p)]

private def scalar {r : Routine} (p : ScalarCalls.Plan r) : Json :=
  Json.mkObj [("tables",.arr #[]),("plpgsqlScalarInput",ScalarCalls.binary p.target)]

inductive Certificate (r : Routine) where
  | domain (p : DomainCalls.Plan r) (proof : DomainPlanning.Certificate p (plain p))
  | decrement (w : BodyTransfer.PositiveProof r) (a b : Nat)
      (eq : w.plan = .decrement a b)
      (safe : ∀ init x : Option Int, (∀ n, x = some n → minimum a b ≤ n ∧ n ≤ 2147483647) →
        DomainCalls.positiveRun false [] init x (some (a,b)) = .ok (x.map (fun n => n - a - b)))
  | binary (p : ScalarCalls.Plan r) (proof : ScalarPlanning.Certificate p (scalar p))
  | identity (t : Name) (block : PLProgram) (body : r.body = .plpgsql block)
      (proof : BodyDefect.Identity r.arguments r.result block t)
  | label (t suffix : Name) (p : BodyEffects.OperationProof r)
      (eq : p.plan = .appendLabel t suffix)
  | negate (t fn : Name) (p : BodyEffects.OperationProof r)
      (eq : p.plan = .negateResult t fn)
      (total : ∀ v : Option Bool, ScalarHelper.Negates v (v.map (!·)))
  | composite (p : CompositeTransfer.Projection r)
      (safe : ∀ row n, Admitted p.plan row n → ∃ v, Execution p.plan row n (.ok v))

private def available (t : Name) : Bool :=
  RoutineContract.exactIdentifier t && !t.startsWith "_" && t.utf8ByteSize < 63 &&
    InitialCatalog.hasType? none t == some false

def check? (r : Routine) (pending : Json) : Option (Certificate r) := do
  guard (r.schema.all (· == "public") && RoutineContract.headerSupportedWith r (fun _ => true))
  if let some p := DomainCalls.project? r then
    guard (pending == p.pending && available p.target)
    if let .positive w := p then
      match h : w.plan with
      | .decrement a b => return .decrement w a b h (fun init x => subtract init x a b)
      | _ => pure ()
    return .domain p (← DomainPlanning.check? p (plain p))
  if let some p := ScalarCalls.project? r then
    guard (pending == p.pending && available p.target)
    match p with
    | .identity t block h proof => return .identity t block h proof
    | .label t s op eq =>
      guard (s.utf8ByteSize ≤ 1048576 && !s.contains '\u0000')
      return .label t s op eq
    | .negate t fn op eq =>
      guard (RoutineContract.exactIdentifier fn)
      return .negate t fn op eq (fun _ => ScalarHelper.negates_iff.mpr rfl)
    | _ => return .binary p (← ScalarPlanning.check? p (scalar p))
  let p ← CompositeTransfer.project? r
  guard (pending == p.plan.pending && available p.plan.target &&
    p.plan.fields.Nodup && p.plan.fields.all RoutineContract.exactIdentifier)
  return .composite p (fun _ _ h => h.total)

def Certificate.issue : Certificate r → Option String
  | .domain _ proof => if proof.sqlstate == "00000" then none else some proof.sqlstate
  | _ => none

def Certificate.report (c : Certificate r) : Json :=
  let facts := match c with
    | .domain p proof => proof.report.setObjVal! "binding" (binding p)
    | .decrement w a b .. => Json.mkObj [("domain",toJson w.target),("operation","decrement"),
        ("minimumNonNull",toJson (minimum a b)),("subtract",toJson [a,b]),
        ("binding",binding (.positive w))]
    | .binary _ proof => proof.report.setObjVal! "representation" "binary-int4"
    | .identity t .. => Json.mkObj [("type",toJson t),("rule","identity")]
    | .label t s .. => Json.mkObj [("type",toJson t),("rule","enum"),("suffix",toJson s)]
    | .negate t fn .. => Json.mkObj [("type",toJson t),("rule","negate"),("function",toJson fn)]
    | .composite p _ => Json.mkObj [("type",toJson p.plan.target),("operation",toJson p.plan.label),
        ("fields",toJson p.plan.fields),("fieldOid",toJson 23)]
  ((facts.setObjVal! "scope" "every-admitted-input").setObjVal! "sqlstate"
    (toJson (c.issue.getD "00000"))).setObjVal! "schema" "public"

def Certificate.conditions (c : Certificate r) : List String :=
  ["Assume the function is installed with the displayed invocation types in public, independently of the CREATE profile. Use evaluated typed arguments, stock operators and casts, no shadowing, hooks or resource errors."] ++
  match c with
  | .domain .. => DomainPlanning.conditions
  | .decrement .. => DomainPlanning.conditions ++
    ["A non-NULL input is at least minimumNonNull. Both subtractions then fit int4."]
  | .binary .. => ScalarPlanning.conditions
  | .identity .. => ["The named type is an ordinary scalar base type. Any value and SQL NULL are allowed."]
  | .label .. => ["The named type is an enum with stock text output. Any label and SQL NULL are allowed."]
  | .negate .. => ["The named type is an ordinary scalar. The named helper resolves uniquely on the two inputs and returns a Boolean or SQL NULL successfully."]
  | .composite p _ => ["The visible composite has the listed distinct int4 fields. NOTICE formatting and row_to_json succeed."] ++
    match p.plan with
    | .state _ (.transition ..) =>
      ["For a non-NULL increment and a row that does not test IS NULL, both the first field plus the increment and the second field plus one must be NULL or fit int4."]
    | .state _ (.finish _ (some _)) =>
      ["When both fields are non-NULL, the second is nonzero and the first divided by the second, truncated toward zero, fits int4."]
    | _ => []

end SQLean.PLpgSQL.ArgumentInvocation
