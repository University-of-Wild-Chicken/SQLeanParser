import SQLean.PLpgSQL.DomainCalls

/-! Integer CHECKs are constant between consecutive literal boundaries.
Track each intermediate expression as either the varying VALUE, a literal
or SQL NULL. Endpoints and successors suffice for all six comparisons. -/
namespace SQLean.PLpgSQL.DomainRegions
open Advanced DomainChecks

def Agree (cs : List Int) (x y : Int) : Prop :=
  ∀ k ∈ cs, (x < k ↔ y < k) ∧ (x = k ↔ y = k)

theorem Agree.left (h : Agree (cs ++ ds) x y) : Agree cs x y := fun k hk => h k (by simp [hk])
theorem Agree.right (h : Agree (cs ++ ds) x y) : Agree ds x y := fun k hk => h k (by simp [hk])

inductive Rel (cs : List Int) (x y : Int) : Option Int → Option Int → Prop
  | empty : Rel cs x y none none
  | same (member : n ∈ cs) : Rel cs x y (some n) (some n)
  | input : Rel cs x y (some x) (some y)

theorem Rel.widen (h : Rel cs x y a b) (add : ∀ k ∈ cs, k ∈ ds) : Rel ds x y a b := by
  cases h with
  | empty => exact .empty
  | same m => exact .same (add _ m)
  | input => exact .input

theorem Rel.isNull (h : Rel cs x y a b) : a.isNone = b.isNone := by cases h <;> rfl

theorem Rel.compare (h : Rel cs x y a b) (j : Rel cs x y c d) (agree : Agree cs x y)
    (op : ComparisonOp) : compareNullable op a c = compareNullable op b d := by
  cases h <;> cases j <;> first | rfl | skip
  all_goals
    try specialize agree _ (by assumption)
    cases op <;> simp [compareNullable,compareInt] <;> first | omega | apply Bool.eq_iff_iff.mpr; simp [bne]; omega

theorem Rel.distinct (h : Rel cs x y a b) (j : Rel cs x y c d) (agree : Agree cs x y) :
    (a != c) = (b != d) := by
  cases h <;> cases j <;> first | rfl | skip
  all_goals
    try specialize agree _ (by assumption)
    simp [bne] <;> first | omega | apply Bool.eq_iff_iff.mpr; simp; omega

theorem Rel.choose (h : Rel cs x y a b) (j : Rel cs x y c d) (agree : Agree cs x y)
    (m : Choice) : Rel cs x y (m.pick a c) (m.pick b d) := by
  have le := h.compare j agree .le
  cases a <;> cases b <;> cases c <;> cases d <;> first | contradiction | exact h | exact j | skip
  simp [compareNullable,compareInt] at le
  cases m with
  | first => exact h
  | greatest =>
    simp only [Choice.pick,Int.max_def]
    simp only [le]
    split <;> assumption
  | least =>
    simp only [Choice.pick,Int.min_def]
    simp only [le]
    split <;> assumption

def nullIf (a b : Option Int) : Option Int := do
  let n ← a
  guard (b != some n)
  return n

theorem Rel.nullIf (h : Rel cs x y a b) (j : Rel cs x y c d) (agree : Agree cs x y) :
    Rel cs x y (nullIf a c) (nullIf b d) := by
  have same := j.distinct h agree
  cases a <;> cases b <;> first | contradiction | exact Rel.empty | skip
  rename_i x y
  by_cases test : (d != some y) = true <;>
    simp only [DomainRegions.nullIf,Bind.bind,Option.bind,same,guard,test,ite_true,Pure.pure,Alternative.failure] <;>
      first | exact h | exact Rel.empty

abbrev Expr := Number .integer
abbrev Predicate := Test .integer

def literals : Expr → List Int
  | .literal n => [n]
  | .choose _ a b | .nullIf a b => literals a ++ literals b
  | _ => []

theorem number (e : Expr) (h : Agree (literals e) x y) :
    Rel (literals e) x y (e.eval (some x)) (e.eval (some y)) := by
  cases e with
  | literal n => exact .same (by simp [literals])
  | null => exact .empty
  | value => exact .input
  | cell v _ | count v _ | position v _ _ | oneIfNonempty v => cases v
  | choose m a b | nullIf a b =>
    simp only [literals] at h ⊢
    have l := (number a h.left).widen (ds := literals a ++ literals b) (by simp_all)
    have r := (number b h.right).widen (ds := literals a ++ literals b) (by simp_all)
    first | exact l.choose r h m | exact l.nullIf r h

structure Region (t : Predicate) where
  cuts : List Int
  stable : ∀ x y, Agree cuts x y → t.eval (some x) = t.eval (some y)

def region? : (t : Predicate) → Option (Region t)
  | .nullValue | .constant _ => some ⟨[],fun _ _ _ => rfl⟩
  | .nullNumber a => some ⟨literals a,by
      intro x y eq
      simp only [Test.eval]
      exact congrArg some (Rel.isNull (number a eq))⟩
  | .compare op a b | .distinct a b => some ⟨literals a ++ literals b,by
      intro x y eq
      have l := (number a eq.left).widen (ds := literals a ++ literals b) (by simp_all)
      have r := (number b eq.right).widen (ds := literals a ++ literals b) (by simp_all)
      first | exact l.compare r eq op | exact congrArg some (l.distinct r eq)⟩
  | .strict p | .neg p | .truth p _ => do
      let a ← region? p
      return ⟨a.cuts,by intro x y eq; simp [Test.eval,a.stable x y eq] <;> rfl⟩
  | .both p q | .either p q | .fallback p q | .nullIf p q => do
      let a ← region? p
      let b ← region? q
      return ⟨a.cuts ++ b.cuts,by
        intro x y eq
        simp only [Test.eval,a.stable x y eq.left,b.stable x y eq.right]⟩
  | .ifTrue p q r => do
      let a ← region? p
      let b ← region? q
      let c ← region? r
      return ⟨a.cuts ++ b.cuts ++ c.cuts,by
        intro x y eq
        simp only [Test.eval,a.stable x y eq.left.left,b.stable x y eq.left.right,c.stable x y eq.right]⟩
  | _ => none

structure Partition (tests : List Predicate) where
  cuts : List Int
  stable : ∀ x y, Agree cuts x y →
    (tests.any (fun t => t.eval (some x) == some false)) =
      tests.any (fun t => t.eval (some y) == some false)

def partition? : (tests : List Predicate) → Option (Partition tests)
  | [] => some ⟨[],fun _ _ _ => rfl⟩
  | t :: ts => do
    let a ← region? t
    let b ← partition? ts
    return ⟨a.cuts ++ b.cuts,by
      intro x y eq
      simp only [List.any_cons,a.stable x y eq.left,b.stable x y eq.right]⟩

theorem Partition.check (p : Partition tests) (agree : Agree p.cuts x y) (nn : Bool) :
    DomainChecks.check nn tests (some x) = DomainChecks.check nn tests (some y) := by
  simp only [DomainChecks.check,isNull,Option.isNone_some,p.stable x y agree]
  rfl

def lo : Int := -2147483648
def hi : Int := 2147483647

def successors (cs : List Int) := cs.flatMap fun c => [c,c+1]

def pick (x : Int) : List Int → Int
  | [] => lo
  | k :: ks => if k ≤ x then max k (pick x ks) else pick x ks

theorem pick_spec (h : lo ≤ x) (ks : List Int) :
    pick x ks ∈ lo :: ks ∧ pick x ks ≤ x ∧ ∀ k ∈ ks, k ≤ x → k ≤ pick x ks := by
  induction ks with
  | nil => simp [pick,h]
  | cons k ks ih =>
    obtain ⟨inside,le,largest⟩ := ih
    simp only [pick,List.mem_cons] at inside ⊢
    have later (a : Int) (hk : a ∈ ks) (bound : a ≤ x) := largest a hk bound
    split
    · constructor
      · by_cases kSmall : k ≤ pick x ks
        · rw [Int.max_eq_right kSmall]
          exact inside.imp_right Or.inr
        rw [Int.max_eq_left (by omega)]
        simp
      refine ⟨by omega,?_⟩
      rintro a (rfl | hmem) ax
      · omega
      · have := later a hmem ax; omega
    · exact ⟨by exact inside.imp_right Or.inr,le,by rintro a (rfl | hk) ax; omega; exact later a hk ax⟩

/-- The representative for x is the largest listed boundary no greater
than x. The successor of every literal splits equality from strict order. -/
def reps (cs : List Int) := ((lo :: successors cs).filter fun n => lo ≤ n && n ≤ hi).eraseDups

theorem represented (cs : List Int) (lower : lo ≤ x) (upper : x ≤ hi) :
    ∃ y ∈ reps cs, Agree cs x y := by
  have correct := pick_spec lower (successors cs)
  obtain ⟨mem,le,greatest⟩ := correct
  have bound : lo ≤ pick x (successors cs) := by
    induction successors cs with
    | nil => exact Int.le_refl _
    | cons k ks ih => simp only [pick]; split <;> omega
  refine ⟨pick x (successors cs),?_,?_⟩
  · simp [reps,mem,bound,show pick x (successors cs) ≤ hi by omega]
  intro k hit
  have atK := greatest k (List.mem_flatMap.mpr ⟨k,hit,by simp⟩)
  have above := greatest (k+1) (List.mem_flatMap.mpr ⟨k,hit,by simp⟩)
  omega

theorem Agree.shift (h : Agree (cs.map (· + delta)) x y) :
    Agree cs (x - delta) (y - delta) := by
  intro k hk
  have := h (k+delta) (List.mem_map.mpr ⟨k,hk,rfl⟩)
  omega

def withLimits (cs : List Int) := lo :: (hi+1) :: cs

theorem Agree.limits (h : Agree (withLimits cs) x y) :
    (InvocationFlow.OutOfRange x ↔ InvocationFlow.OutOfRange y) ∧ Agree cs x y := by
  have first := h lo (by simp [withLimits])
  have last := h (hi+1) (by simp [withLimits])
  refine ⟨?_,fun k hk => h k (by simp [withLimits,hk])⟩
  unfold lo at first
  unfold hi at last
  unfold InvocationFlow.OutOfRange
  omega

end SQLean.PLpgSQL.DomainRegions
