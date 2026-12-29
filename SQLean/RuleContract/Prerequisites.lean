import SQLean.RuleContract.Spec
import SQLean.ObjectPrerequisites

namespace SQLean.RuleContract
open Advanced SelectContract
open Lean (Json toJson)

/-- ON SELECT is reserved for a view's single unconditional INSTEAD
query. All other events must avoid the view's return-rule name. -/
def admissible (cmd : Definition) : Bool :=
  if cmd.event == .select then
    cmd.instead && (cmd.actions.length == 1 && cmd.actions.all queryAction) &&
      cmd.predicate.isNone && cmd.name == "_RETURN"
  else cmd.name != "_RETURN"

private theorem unless_ok {q : Prop} [Decidable q] {x : Except Error (List Entry)}
    (h : (if q then x else .error e) = .ok y) : q ∧ x = .ok y := by
  split at h <;> simp_all

private theorem if_ok {q : Prop} [Decidable q] {x : Except Error (List Entry)}
    (h : (if q then .error e else x) = .ok y) : ¬ q ∧ x = .ok y := by
  split at h <;> simp_all

theorem installed (h : install s t cmd cols outputs = .ok after) :
    admissible cmd = true := by
  simp only [install, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
    pure, Except.pure] at h
  have start := (unless_ok (unless_ok (if_ok h).2).2).2
  unfold admissible
  split
  · rename_i hs
    rw [ite_eq_left hs] at start
    obtain ⟨shape,body⟩ := unless_ok (unless_ok start).2
    rw [Bool.and_eq_true]
    refine ⟨shape,?_⟩
    have rest := (if_ok body).2
    match outputs with
    | [] | _ :: _ :: _ => contradiction
    | [_] => exact (unless_ok (if_ok (unless_ok rest).2).2).1
  · rename_i hs
    rw [ite_eq_right hs] at start
    have name := (if_ok (if_ok (if_ok start).2).2).1
    simpa using name

theorem excludes (bad : admissible cmd = false) : ¬ Nonempty (Certificate p ts state cmd) := by
  rintro ⟨c⟩
  have ok := installed c.transition
  rw [bad] at ok
  contradiction

structure Inspection (source : String) (cmd : Definition) where
  context : ObjectPrerequisites.Compact source
  possible : Bool
  checked : admissible cmd = possible

def inspect? (source : String) (cmd : Definition) : Option (Inspection source cmd) := do
  return ⟨← ObjectPrerequisites.compact? source,_,rfl⟩

theorem Inspection.refutes (r : Inspection source cmd) (h : r.possible = false) :
    ¬ Nonempty (Certificate p ts state cmd) :=
  excludes (r.checked.trans h)

def Inspection.json (r : Inspection source cmd) : Json :=
  let t := cmd.relation
  Json.mkObj [("kind",toJson "rule-prerequisites"), ("stage",toJson "catalog-check"),
    ("status",toJson (if r.possible then "unsupported" else "invalid")),
    ("resolution",toJson (if r.possible then "lookup" else "return-rule")),
    ("target",toJson (t.database.toList ++ t.schema.toList ++ [t.name])), ("name",toJson cmd.name),
    ("event",toJson cmd.event.sql), ("instead",toJson cmd.instead),
    ("replace",toJson cmd.replace), ("actions",toJson cmd.actions.length),
    ("qualified",toJson cmd.predicate.isSome), ("obligations",Lean.Json.arr #[Json.mkObj [
      ("field",toJson "ruleState"), ("type",toJson "RuleContract.State")]])]

end SQLean.RuleContract
