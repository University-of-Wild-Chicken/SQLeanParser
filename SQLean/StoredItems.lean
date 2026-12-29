import SQLean.StoredPredicate
import SQLean.IndexDefinitionContract.Spec
import SQLean.StatisticsContract.Spec

/-! A misplaced DEFAULT in an index or extended-statistics projection
precludes certification regardless of the table and type inventory. -/
namespace SQLean.StoredItems
open Advanced SelectContract

inductive Refuted : List Advanced.SelectItem → Prop where
  | head (bad : StoredPredicate.Misplaced e) : Refuted (.expression e alias :: rest)
  | tail (bad : Refuted rest) : Refuted (item :: rest)

def find : (items : List Advanced.SelectItem) → Option (PLift (Refuted items))
  | [] => none
  | .expression e _ :: xs =>
    match StoredPredicate.refute e with
    | some bad => some ⟨.head bad.down⟩
    | none => (find xs).map fun p => ⟨.tail p.down⟩
  | .all .. :: xs => (find xs).map fun p => ⟨.tail p.down⟩

theorem Refuted.excludesItems (bad : Refuted xs) :
    ¬ ItemsValidCore sub p params env scope xs output uses := by
  intro ok
  induction bad generalizing output uses with
  | head h =>
    cases ok with
    | expression typed _ _ _ _ => exact h.excludesExpression typed
  | tail _ ih =>
    cases ok with
    | expression _ _ _ _ tail => exact ih tail
    | all _ _ tail => exact ih tail

def projection : StatisticsDDL → List Advanced.SelectItem
  | .create _ _ _ fields _ | .createSources _ _ _ fields _ => StatisticsContract.items fields
  | .alter .. => []

open StatisticsContract in
theorem normalized {p cmd base} (ok : normalize p cmd = .ok base) :
    projection cmd = projection base := by
  unfold normalize at ok
  split at ok
  · cases ok; rfl
  · simp only [Bind.bind, Except.bind, pure, Except.pure] at ok
    split at ok <;> cases ok <;> rfl
  · cases ok; rfl
  · cases ok

theorem Refuted.excludesIndex {c : CreateIndexDefinition} (h : Refuted (IndexDefinitionContract.items c)) :
    ¬ Nonempty (IndexDefinitionContract.Certificate profile tables state layout c) := by
  rintro ⟨c⟩
  exact h.excludesItems c.types

open StatisticsContract in
private theorem expressionRefuted {els : List StatisticsElement}
    (bad : Refuted (StatisticsContract.items els)) : Refuted (expressionItems els) := by
  induction els with
  | nil => cases bad
  | cons el rest ih =>
    cases el with
    | expression e =>
      cases bad with
      | head h => exact .head h
      | tail h => exact .tail (ih h)
    | column n =>
      cases bad with
      | head h => cases h
      | tail h => exact ih h

private theorem excludesBase (h : Refuted (projection cmd))
    (step : StatisticsContract.BaseTransition profile tables roles state cmd out) : False := by
  cases step with
    | alterTarget _ => cases h
    | existingName _ _ _ typed _ => exact (expressionRefuted h).excludesItems typed
    | createObject _ _ _ typed _ => exact h.excludesItems typed

theorem Refuted.excludesStatistics (h : Refuted (projection cmd)) :
    ¬ Nonempty (StatisticsContract.Certificate profile tables roles state cmd) := by
  rintro ⟨cert⟩
  cases cert.step with
  | analyzed _ range step =>
    rw [normalized range] at h
    exact excludesBase h step

def fields : Advanced.Statement → List Advanced.SelectItem
  | .statistics c => projection c
  | .indexDefinition c => IndexDefinitionContract.items c
  | _ => []

def source : Advanced.Statement → Option (Option Name × Option Name × Name)
  | .statistics (.create _ _ _ _ (.table t _ _ sc)) => some (none,sc,t)
  | .statistics (.createSources _ _ _ _ [.relation t _ _ none])
  | .indexDefinition {target := t, ..} => some (t.database,t.schema,t.name)
  | _ => none

def relevant : Advanced.Statement → Bool
  | .statistics .. | .indexDefinition .. => true
  | _ => false

structure Absent (s : TableNamespace.State) (cmd : Advanced.Statement) where
  name : Name
  target : source cmd = some (none,none,name)
  missing : StoredPredicate.absent s none name = true

def absent? (s : TableNamespace.State) (cmd : Advanced.Statement) : Option (Absent s cmd) := do
  match h : source cmd with
  | some (none,none,name) =>
    if absent : StoredPredicate.absent s none name then return ⟨name,h,absent⟩
    none
  | _ => none

theorem Absent.notVisible (h : Absent s cmd) (sc : Name) :
    TableNamespace.visible s sc h.name = false :=
  StoredPredicate.absent_excludes_visible h.missing sc

namespace StaticShape
open IndexDefinitionContract

private theorem each_success {xs : List α} {f : α → Except ε β} {ys : List β}
    (h : xs.mapM f = .ok ys) {x : α} (mem : x ∈ xs) :
    ∃ y, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases mem
  | cons head tail ih =>
    simp only [List.mapM_cons, Bind.bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rcases List.mem_cons.mp mem with rfl | inside
    · exact ⟨_,by assumption⟩
    · exact ih (by assumption) inside

private theorem throw_error (e : ε) : (throw e : Except ε α) = .error e := rfl

def nonImmutable (k : WrittenIndexKey) := k.term matches .expression (.contextValue _)

theorem no_context_keys (cert : IndexDefinitionContract.Certificate p tabs state layout c) :
    !c.keys.any nonImmutable := by
  have h := cert.volatility
  unfold immutableAll at h
  simp only [Bind.bind, Except.bind] at h
  have hk : ∃ xs, c.keys.mapM (immutableKey cert.table cert.fuel) = .ok xs := by
    repeat' first | contradiction | split at h
    all_goals exact ⟨_,by assumption⟩
  obtain ⟨xs,keys⟩ := hk
  simp only [Bool.not_eq_true', List.any_eq_false]
  intro k mem
  obtain ⟨val,ok⟩ := each_success keys mem
  simp only [nonImmutable]
  split <;> try decide
  rename_i v eq
  unfold immutableKey at ok
  rw [eq] at ok
  have hg : immutable cert.table cert.fuel (.contextValue v) = .ok val := ok
  cases hf : cert.fuel <;> simp [immutable,hf,throw_error] at hg

theorem compile_facts (cert : IndexDefinitionContract.Certificate p tabs state layout c) :
    (∃ vals, storage (c.method.getD "btree") c.storage = .ok vals) ∧
    (∃ vals, c.includes.mapM (includeAttr cert.table) = .ok vals) := by
  have h := cert.descriptor
  unfold compile at h
  simp only [Bind.bind, Except.bind, throw_error] at h
  repeat' first | contradiction | split at h
  all_goals exact ⟨⟨_,by assumption⟩,⟨_,by assumption⟩⟩

open StatisticsContract

theorem create_facts (h : create p s t ns false kinds els out = .ok s') :
    ∃ slots, els.mapM keyName = .ok slots ∧ dimensions kinds els slots = .ok () := by
  cases he : els.mapM keyName with
  | error e =>
    unfold create at h
    simp only [Bind.bind, Except.bind, throw_error, Bool.false_eq_true, ↓reduceIte, he] at h
    repeat' first | contradiction | split at h
  | ok slots =>
    cases hd : dimensions kinds els slots with
    | ok _ => exact ⟨slots,rfl,hd⟩
    | error e =>
      unfold create at h
      simp only [Bind.bind, Except.bind, throw_error, Bool.false_eq_true, ↓reduceIte, he, hd] at h
      repeat' first | contradiction | split at h


inductive Defect where
  | contextKey | includeExpression | storageOption | dimensions
  deriving BEq, Repr

def includeExpression (k : WrittenIndexKey) := k.term matches .expression _

def indexDefect (c : CreateIndexDefinition) : Option Defect :=
  if c.keys.any nonImmutable then some .contextKey
  else if c.includes.any includeExpression then some .includeExpression
  else if c.method.getD "btree" == "btree" then
    match storage (c.method.getD "btree") c.storage with
    | .error (.sql _) => some .storageOption
    | _ => none
  else none

theorem excludesIndex (h : indexDefect c = some d) :
    ¬ Nonempty (IndexDefinitionContract.Certificate p tabs state layout c) := by
  rintro ⟨cert⟩
  have ⟨⟨_,opts⟩,⟨_,includes⟩⟩ := compile_facts cert
  have hi : c.includes.any includeExpression = false := by
    simp only [List.any_eq_false]
    intro k mem
    obtain ⟨val,ok⟩ := each_success includes mem
    simp only [includeExpression]
    split <;> try decide
    rename_i _ eq
    simp [includeAttr,eq,throw_error] at ok
  have key := no_context_keys cert
  simp only [Bool.not_eq_true'] at key
  simp [indexDefect,key,hi,opts] at h

/-- A name collision can bypass dimensions under IF NOT EXISTS. -/
def statisticsDefect : StatisticsDDL → Option Defect
  | .create _ cond kinds els _ | .createSources _ cond kinds els _ =>
    if !cond && bare els then
      match els.mapM keyName with
      | .ok slots => if (dimensions kinds els slots).isOk then none else some .dimensions
      | _ => none
    else none
  | _ => none

private theorem defect_normalized {p cmd base} (ok : normalize p cmd = .ok base) :
    statisticsDefect cmd = statisticsDefect base := by
  unfold normalize at ok
  split at ok
  · cases ok; rfl
  · simp only [Bind.bind, Except.bind, pure, Except.pure] at ok
    split at ok <;> cases ok <;> rfl
  · cases ok; rfl
  · cases ok

private theorem created_no_defect (success : create p s obj ns conditional kinds els output = .ok s') :
    statisticsDefect (.create ns conditional kinds els src) = none := by
  cases conditional
  · obtain ⟨slots,shape,ok⟩ := create_facts success
    simp [statisticsDefect,shape,ok,Except.isOk,Except.toBool]
  · rfl

private theorem base_no_defect (step : BaseTransition p tabs roles s cmd finalState) :
    statisticsDefect cmd = none := by
  cases step with
  | alterTarget _ | existingName _ _ _ _ _ => rfl
  | createObject _ _ _ _ success => exact created_no_defect success

theorem excludesStatistics (h : statisticsDefect cmd = some d) :
    ¬ Nonempty (StatisticsContract.Certificate p tabs roles s cmd) := by
  rintro ⟨cert⟩
  cases cert.step with
  | analyzed _ range step =>
    rw [defect_normalized range,base_no_defect step] at h
    contradiction

def defect : Advanced.Statement → Option Defect
  | .statistics c => statisticsDefect c
  | .indexDefinition c => indexDefect c
  | _ => none

end StaticShape

end SQLean.StoredItems
