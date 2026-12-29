import SQLean.IndexDefinitionContract.Spec
import SQLean.StatisticsContract.Spec

/-! CREATE INDEX and CREATE STATISTICS must bind their source even on a
guarded skip. The projection below holds the supplied table list fixed
while quantifying over the remaining definition and ownership inventories. -/
namespace SQLean.StoredTarget
open Advanced SelectContract IndexContract

inductive Issue where
  | table
  | key (name : Name)
  | includeColumn (name : Name)
  deriving BEq, DecidableEq, Repr

def hasColumn (t : CatalogTable) (n : Name) := t.columns.any (·.name == n)

def columnIssue (t : CatalogTable) (keys includes : List Name) : Option Issue :=
  match keys.find? (fun n => !hasColumn t n) with
  | some n => some (.key n)
  | none => (includes.find? (fun n => !hasColumn t n)).map Issue.includeColumn

def plainIssue (ts : Catalog) (cmd : CreateIndex) : Option Issue :=
  match ts.filter (matchesTarget cmd) with
  | [] => some .table
  | [t] => columnIssue t (cmd.keys.map IndexColumn.name) cmd.includes
  | _ => none

private theorem keys_present {p t out} {ks : List IndexColumn}
    (valid : ks.mapM (resolveKey p t) = some out) :
    ∀ k ∈ ks, hasColumn t k.name = true := by
  induction ks generalizing out with
  | nil => simp
  | cons a rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at valid
    obtain ⟨_,first,_,tail,_⟩ := valid
    intro k member
    rcases List.mem_cons.mp member with rfl | later
    · unfold resolveKey at first
      cases h : t.columns.find? (fun c => c.name == k.name) with
      | none => simp [h] at first
      | some col =>
        have matched := List.find?_some h
        exact List.any_eq_true.mpr ⟨col,List.mem_of_find?_eq_some h,matched⟩
    · exact ih tail k later

private theorem present_find {ns : List Name} {t : CatalogTable}
    (all : ∀ n ∈ ns, hasColumn t n = true) :
    ns.find? (fun n => !hasColumn t n) = none := by
  apply List.find?_eq_none.mpr
  intro n mem
  simp [all n mem]

theorem definition_clear (valid : DefinitionValid p ts st cmd t e) : plainIssue ts cmd = none := by
  have keys : ∀ n ∈ cmd.keys.map IndexColumn.name, hasColumn t n = true := by
    intro n mem
    obtain ⟨k,h,rfl⟩ := List.mem_map.mp mem
    exact keys_present valid.keys k h
  have payload : ∀ n ∈ cmd.includes, hasColumn t n = true := List.all_eq_true.mp valid.payload
  simp [plainIssue,valid.target,columnIssue,present_find keys,present_find payload]

theorem plain_exclusion (bad : plainIssue ts cmd = some why) (p st) :
    ¬ Nonempty (IndexContract.Certificate p ts st cmd) := by
  rintro ⟨cert⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,transition⟩ := cert
  cases transition with
  | create defn _ | skip defn _ _ => rw [definition_clear defn] at bad; contradiction

def expressionMissing (ts : Catalog) (cmd : CreateIndexDefinition) : Bool :=
  (ts.filter (matchesTarget (IndexDefinitionContract.intent cmd))).isEmpty

theorem expression_exclusion (bad : expressionMissing ts cmd = true) (p st layout) :
    ¬ Nonempty (IndexDefinitionContract.Certificate p ts st layout cmd) := by
  rintro ⟨cert⟩
  simp [expressionMissing,cert.target] at bad

open StatisticsContract

def statisticsMissing (ts : Catalog) : StatisticsDDL → Bool
  | .create _ _ _ _ src => (resolvedColumns ts src).isEmpty
  | .createSources _ _ _ _ [.relation t _ _ none] =>
    (resolvedColumns ts (.table t.name none [] t.schema)).isEmpty
  | _ => false

private theorem normalized {cmd base auth}
    (ok : normalize auth cmd = .ok base) :
    statisticsMissing ts cmd = statisticsMissing ts base := by
  unfold normalize at ok
  split at ok
  · cases ok; rfl
  · simp only [Bind.bind, Except.bind, pure, Except.pure] at ok
    split at ok <;> cases ok <;> rfl
  · cases ok; rfl
  · cases ok

theorem statistics_exclusion (bad : statisticsMissing ts cmd = true) (p auth st) :
    ¬ Nonempty (StatisticsContract.Certificate p ts auth st cmd) := by
  rintro ⟨cert⟩
  obtain ⟨_,_,_,_,_,_,transition,_⟩ := cert
  cases transition with
  | analyzed _ range step =>
    rw [normalized range] at bad
    cases step with
    | alterTarget _ => contradiction
    | existingName _ identity _ _ _ | createObject _ identity _ _ _ =>
      simp [statisticsMissing,identity] at bad

inductive Obstruction (ts : Catalog) : Advanced.Statement → Issue → Prop where
  | plain (blocked : plainIssue ts cmd = some why) : Obstruction ts (.createIndex cmd) why
  | expression (blocked : expressionMissing ts cmd = true) : Obstruction ts (.indexDefinition cmd) .table
  | statistics (blocked : statisticsMissing ts cmd = true) : Obstruction ts (.statistics cmd) .table

end SQLean.StoredTarget
