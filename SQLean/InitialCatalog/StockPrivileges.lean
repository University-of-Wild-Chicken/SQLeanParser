import SQLean.InitialCatalog.RoutineAcl
import SQLean.InitialCatalog.RelationAcl

/-! The projected before and after rows are indexed by the same parsed
command. A failure, including an open inventory, cannot certify an edit. -/
namespace SQLean.InitialCatalog.StockPrivileges
open Advanced

abbrev Rows := List Access.Row

inductive Step : Statement → Rows → Rows → Prop where
  | relation {cmd} (t : RelationAcl.Transition cmd)
      (checked : RelationAcl.evaluate cmd = .ok t) :
      Step (.objectPrivileges cmd) (RelationAcl.rows t.state) (RelationAcl.rows t.checked.after)
  | routine {cmd before after} (checked : RoutineAcl.evaluate cmd = .ok (before,after)) :
      Step (.extendedPrivileges cmd) before after

theorem Step.unique (a : Step stmt left right) (b : Step stmt pre post) :
    left = pre ∧ right = post := by
  cases a <;> cases b <;> simp_all
  subst_vars
  rfl

inductive Decision (stmt : Statement) where
  | accept (before after : Rows) (step : Step stmt before after)
  | reject (code : String) (excluded : ∀ a b, ¬ Step stmt a b)
      (reason : match stmt with
        | .objectPrivileges c => RelationAcl.evaluate c = .error (.sql code)
        | .extendedPrivileges c => RoutineAcl.evaluate c = .error (.sql code)
        | _ => False)

def decide? : (stmt : Statement) → Option (Decision stmt)
  | .objectPrivileges cmd =>
    match h : RelationAcl.evaluate cmd with
    | .ok t => some (.accept _ _ (.relation t h))
    | .error (.sql code) => some (.reject code (by intro a b s; cases s; simp_all) h)
    | .error .outside => none
  | .extendedPrivileges cmd =>
    match h : RoutineAcl.evaluate cmd with
    | .ok (before,after) => some (.accept before after (.routine h))
    | .error (.sql code) => some (.reject code (by intro a b s; cases s; simp_all) h)
    | .error .outside => none
  | _ => none

def conditions := Access.conditions ++ [
  "Only direct owner grants on the selected pg_catalog objects are projected. Table revocation includes column grants. No event triggers, concurrent changes, lock or resource failures.",
  "The relation descriptors, routine signatures, default and explicit grants are those installed by PostgreSQL 16.15. The unchanged flag compares the projected ACL entries."]

end SQLean.InitialCatalog.StockPrivileges
