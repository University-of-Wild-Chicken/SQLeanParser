import SQLean.RoutinePropertyContract.Spec

/-! Edits to pg_proc that can be made without reading the existing row.
A successful plan applies to every legal completion of the visible identities. -/
namespace SQLean.RoutinePropertyContract
open Advanced

private theorem key_origin {k v name} (xs : List (Name × String))
    (h : name ∈ (writeConfig k v xs).map Prod.fst) : name = k ∨ name ∈ xs.map Prod.fst := by
  induction xs with
  | nil => cases v <;> simp_all [writeConfig]
  | cons a xs ih =>
    obtain ⟨n,x⟩ := a
    by_cases eq : n = k
    · subst n
      cases v <;> simp [writeConfig] at h ⊢ <;> grind
    · simp only [writeConfig,beq_iff_eq,eq,ite_false,List.map_cons,List.mem_cons] at h ⊢
      rcases h with h|h
      · exact .inr (.inl h)
      · exact (ih h).imp_right Or.inr

private theorem write_valid {key v} (safe : v.all (stored key) = true)
    {xs : List (Name × String)} (ok : validConfig xs = true) :
    validConfig (writeConfig key v xs) = true := by
  induction xs with
  | nil => cases v <;> simp_all [writeConfig,validConfig]
  | cons pair xs ih =>
    obtain ⟨k,a⟩ := pair
    have tail : validConfig xs = true := by simp_all [validConfig]
    have edited := ih tail
    by_cases eq : k = key
    · subst k
      cases v <;> simp_all [writeConfig,validConfig]
    · have fresh : k ∉ (writeConfig key v xs).map Prod.fst := by
        intro mem
        have old := (key_origin xs mem).resolve_left eq
        simp [validConfig] at ok
        grind
      simp_all [writeConfig,validConfig]

inductive Write where
  | volatility (v : String)
  | strict (v : Bool)
  | security (v : Bool)
  | leakproof (v : Bool)
  | parallelSafety (v : String)
  | cost (v : Estimate)
  | config (change : ConfigChange)
  deriving Repr

def Write.apply (r : Attributes) : Write → Attributes
  | .volatility v => {r with volatility := v}
  | .strict b => {r with strict := b}
  | .security b => {r with securityDefiner := b}
  | .leakproof b => {r with leakproof := b}
  | .parallelSafety p => {r with parallelSafety := p}
  | .cost n => {r with cost := n}
  | .config change => change.apply r

def Write.safe : Write → Bool
  | .volatility v => ["immutable","stable","volatile"].contains v
  | .parallelSafety v => ["safe","restricted","unsafe"].contains v
  | .cost n => n.positive
  | .config (.put k v) => v.all (stored k)
  | _ => true

theorem Write.oid (w : Write) (r : Attributes) : (w.apply r).oid = r.oid := by
  cases w with
  | config change => cases change <;> rfl
  | _ => rfl

theorem Write.preserves {w : Write} (h : w.safe = true)
    (valid : validRow objects s r = true) : validRow objects s (w.apply r) = true := by
  cases w with
  | config change =>
    cases change with
    | clear => simp [Write.apply,ConfigChange.apply,validRow,validConfig] at valid ⊢; grind
    | put k v =>
      have good : validConfig r.config = true := by simp [validRow] at valid; grind
      have saved := write_valid (key := k) (v := v) h good
      simp [Write.apply,ConfigChange.apply,putConfig,validRow,saved] at valid ⊢
      grind
  | _ => simp [Write.apply,Write.safe,validRow] at h valid ⊢ <;> grind

/-- Only the attributes list changes. Membership of a support routine and
its pinning facts are unaffected by writes to the target. -/
theorem updated_legal {objects s out} (before : legal objects s = true)
    (good : validRow objects s out = true) :
    legal objects (updated s out) = true := by
  have ids : (updated s out).attributes.map Attributes.oid = s.attributes.map Attributes.oid := by
    simp only [updated,List.map_map]
    apply List.map_congr_left
    intro row _
    simp only [Function.comp_apply]
    split <;> simp_all
  have rows : (updated s out).attributes.all (validRow objects (updated s out)) = true := by
    have all : s.attributes.all (validRow objects s) = true :=
      (Bool.and_eq_true_iff.mp before).2
    rw [List.all_eq_true] at all ⊢
    intro row mem
    change validRow objects s row = true
    obtain ⟨old,seen,rfl⟩ := List.mem_map.mp mem
    split
    · exact good
    · exact all _ seen
  simp only [legal,Bool.and_eq_true,ids,rows] at before ⊢
  exact ⟨before.1,trivial⟩

structure Instruction (objects : AlterObjectContract.State) (p : RoutineProperty) where
  write : Write
  safe : write.safe = true
  step : ∀ s r, Property objects s r p (write.apply r)

structure Plan (objects : AlterObjectContract.State) (ps : List RoutineProperty) where
  writes : List Write
  safe : writes.all Write.safe = true
  steps : ∀ s r, Properties objects s r ps (writes.foldl Write.apply r)

def Plan.empty : Plan objects [] := ⟨[],rfl,fun _ _ => .nil⟩

def Plan.cons (one : Instruction objects p) (rest : Plan objects ps) : Plan objects (p::ps) :=
  ⟨one.write :: rest.writes,by simp [one.safe,rest.safe],
    fun s r => .cons (one.step s r) (rest.steps s _)⟩

theorem fold_preserves {ws : List Write} (safe : ws.all Write.safe = true)
    (r : Attributes) (valid : validRow objects s r = true) :
    (ws.foldl Write.apply r).oid = r.oid ∧ validRow objects s (ws.foldl Write.apply r) = true := by
  induction ws generalizing r with
  | nil => exact ⟨rfl,valid⟩
  | cons w ws ih =>
    simp only [List.all_cons,Bool.and_eq_true] at safe
    obtain ⟨same,good⟩ := ih safe.2 _ (Write.preserves safe.1 valid)
    exact ⟨same.trans (w.oid r),good⟩

end SQLean.RoutinePropertyContract
