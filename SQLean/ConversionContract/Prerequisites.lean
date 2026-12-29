import SQLean.ConversionContract.Spec

/-! Syntactic exclusions for CREATE CAST and CREATE TRANSFORM. These
proofs quantify over the supplied catalog and every possible successor.
In particular, a rejected registration need not have a unique first
SQLSTATE before type, ownership and function lookups are resolved. -/
namespace SQLean.ConversionContract.Prerequisites
open Advanced

inductive Defect where
  | selfCast | arrayBinary | castArity | transformArity | sharedHandler
  deriving DecidableEq, Repr

def arity (f : RoutineTarget) : Option Nat :=
  f.arguments.map fun args => (args.filter (·.mode != .output)).length

def sameType : RoutineTargetType → RoutineTargetType → Bool
  | .named a, .named b => decide (a.base = b.base ∧ a.lookupType = b.lookupType)
  | _,_ => false

def arrayTarget : RoutineTargetType → Bool
  | .named t => t.lookupType.name.isArray
  | _ => false

/-- Transform handlers must both bind to a single INTERNAL argument.
A common search path therefore selects the same function whether each
reference uses an explicit identity or a bare name. -/
def shared : Option RoutineTarget → Option RoutineTarget → Bool
  | some f, some g => f.path == g.path
  | _, _ => false

def castDefect (a b : RoutineTargetType) : CastMethod → Option Defect
  | .inout => if sameType a b then some .selfCast else none
  | .binary =>
    if sameType a b then some .selfCast
    else if arrayTarget a || arrayTarget b then some .arrayBinary
    else none
  | .function f => do
    let n ← arity f
    if n < 1 || n > 3 then return .castArity
    if sameType a b && n < 2 then return .selfCast
    none

def defect : ConversionDDL → Option Defect
  | .createCast a b method _ => castDefect a b method
  | .createTransform _ _ _ fr toFn =>
    if (fr.bind arity).any (· != 1) || (toFn.bind arity).any (· != 1) then some .transformArity
    else if shared fr toFn then some .sharedHandler
    else none
  | _ => none

private theorem distinct {a b : RoutineTargetType} {x y : TypeEntry}
    (ha : resolveType s a = .ok x) (hb : resolveType s b = .ok y) (ne : x.oid ≠ y.oid) :
    sameType a b = false := by
  cases a <;> cases b <;> try rfl
  simp only [sameType, decide_eq_false_iff_not]
  rintro ⟨elem,lookup⟩
  rw [sameNamed s elem lookup,hb] at ha
  cases ha
  exact ne rfl

private theorem scalar (ha : resolveType s a = .ok x) (no : x.isArray = false) :
    arrayTarget a = false := by
  cases a <;> try rfl
  rename_i ref
  unfold arrayTarget
  cases h : ref.lookupType.name.isArray
  · exact h
  · rw [namedArray h ha] at no
    contradiction

private theorem declared (h : resolveFunction s f = .ok p) (n : arity f = some count) :
    p.args.length = count := by
  unfold arity at n
  cases e : f.arguments <;> rw [e] at n
  · contradiction
  · cases n
    exact functionArity h e

private theorem signature_length (sig : castSignature s x y p = .valid) :
    1 ≤ p.args.length ∧ p.args.length ≤ 3 := by
  by_cases zero : p.args.length = 0
  · simp [castSignature,zero] at sig
  by_cases hi : p.args.length > 3
  · simp [castSignature,hi] at sig
  omega

private theorem cast_clean (ha : resolveType s a = .ok x) (hb : resolveType s b = .ok y)
    (ok : MethodValid s x y method code fn) : castDefect a b method = none := by
  cases ok with
  | inout ne => simp [castDefect, distinct ha hb ne]
  | binary _ layout ne =>
    simp only [binaryCompatible, Bool.and_eq_true, Bool.not_eq_true'] at layout
    have left : x.isArray = false := by exact layout.1.1.1.2
    have right : y.isArray = false := by exact layout.1.1.2
    simp [castDefect, distinct ha hb ne, scalar ha left, scalar hb right]
  | @function f p found sig lengthCast =>
    cases count : arity f with
    | none => simp [castDefect, count]
    | some n =>
      have nEq := declared found count
      have limits := signature_length sig
      have lo : n ≠ 0 := by omega
      have hi : ¬ n > 3 := by omega
      rcases lengthCast with ne | length
      · simp [castDefect, count, lo, hi, distinct ha hb ne]
      · have enough : ¬ n < 2 := by omega
        simp [castDefect, count, lo, hi, enough]

private theorem handler (h : transformFn s ret (some ref) result = true) :
    ∃ p, resolveFunction s ref = .ok p ∧ p.args = [2281] ∧ p.result = ret := by
  cases result with
  | none => contradiction
  | some p =>
    cases found : resolveFunction s ref with
    | error e => simp [transformFn, found, Except.toOption] at h
    | ok q =>
      simp [transformFn, found, Except.toOption] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨eq,_⟩,_⟩,args⟩,out⟩,_⟩,_⟩,_⟩
      subst q
      exact ⟨p,rfl,args,out⟩

private theorem one (h : transformFn s ret f p = true) : (f.bind arity).any (· != 1) = false := by
  cases f with
  | none => rfl
  | some ref =>
    obtain ⟨proc,found,args,_⟩ := handler h
    cases count : arity ref with
    | none => simp [count]
    | some n =>
      have eq := declared found count
      rw [args] at eq
      simp [count, ← eq]

private theorem different_results (hf : transformFn s 2281 fr f = true)
    (hg : transformFn s oid toFn g = true) (other : oid ≠ 2281) :
    shared fr toFn = false := by
  cases fr <;> cases toFn <;> try rfl
  simp only [shared, beq_eq_false_iff_ne]
  intro same
  obtain ⟨a,ha,aa,ra⟩ := handler hf
  obtain ⟨b,hb,ab,rb⟩ := handler hg
  have eq := sameFunction ha hb same (aa.trans ab.symm)
  subst b
  exact other (rb.symm.trans ra)

theorem admissible (step : Transition s cmd out) : defect cmd = none := by
  cases step with
  | createCast _ ha hb _ _ _ _ how => exact cast_clean ha hb how
  | createTransform _ _ _ _ kind _ _ hf hg =>
    simp only [Bool.and_eq_true, bne_iff_ne] at kind
    simp [defect,one hf,one hg,different_results hf hg kind.2]
  | _ => rfl

theorem excludes (h : defect cmd = some issue) : ¬ Transition s cmd out := by
  intro step
  rw [admissible step] at h
  contradiction

theorem excludesCertificate (h : defect cmd = some issue) :
    ¬ Nonempty (Certificate inventory cmd) := by
  rintro ⟨cert⟩
  exact excludes h cert.step

end SQLean.ConversionContract.Prerequisites
