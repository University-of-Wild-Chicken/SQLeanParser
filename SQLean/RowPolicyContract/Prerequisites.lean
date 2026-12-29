import SQLean.RowPolicyContract.Spec
import SQLean.ObjectPrerequisites

namespace SQLean.RowPolicyContract
open Advanced SelectContract
open Lean (Json toJson)

private def possiblePredicate : Option Advanced.Expr → Bool
  | some (.decimal _) => false
  | _ => true

private theorem possible (h : CompositeContract.Predicate p tables scope composites pred) :
    possiblePredicate pred = true := by
  match pred with
  | none => rfl
  | some e =>
    cases e <;> try rfl
    cases h with
    | ordinary valid =>
      cases valid with
      | booleanInput _ _ literal _ => cases literal
      | present typed _ _ =>
        cases typed with
        | decimal _ => contradiction
        | foldedInteger folded => simp [rawIntegerValue] at folded

def typedPredicates (cmd : PolicyDDL) : Bool :=
  possiblePredicate cmd.usingExpr && possiblePredicate cmd.checkExpr

theorem requiresBoolean (cert : Certificate p tables state policies cmd composites) :
    typedPredicates cmd = true := by
  simp [typedPredicates,possible cert.usingValid,possible cert.checkValid]

structure Inspection (source : String) (cmd : PolicyDDL) where
  context : ObjectPrerequisites.Compact source
  admissible : Bool
  checked : typedPredicates cmd = admissible

def inspect? (source : String) (cmd : PolicyDDL) : Option (Inspection source cmd) := do
  return ⟨← ObjectPrerequisites.compact? source,_,rfl⟩

theorem Inspection.refutes (r : Inspection source cmd) (h : r.admissible = false) :
    ¬ Nonempty (Certificate p tables state policies cmd composites) := by
  rintro ⟨c⟩
  have ok := requiresBoolean c
  rw [r.checked,h] at ok
  contradiction

def Inspection.json (r : Inspection source cmd) : Json :=
  Json.mkObj [("kind",toJson "policy-prerequisites"), ("stage",toJson "catalog-check"),
    ("status",toJson (if r.admissible then "unsupported" else "invalid")),
    ("resolution",toJson (if r.admissible then "lookup" else "predicate")),
    ("target",toJson (cmd.schema.toList ++ [cmd.table])), ("name",toJson cmd.name),
    ("create",toJson cmd.definition.isSome), ("roles",toJson (cmd.roles.map List.length)),
    ("using",toJson cmd.usingExpr.isSome), ("check",toJson cmd.checkExpr.isSome),
    ("obligations",Lean.Json.arr #[
      Json.mkObj [("field",toJson "privilegeState"), ("type",toJson "PrivilegeContract.State")],
      Json.mkObj [("field",toJson "policyState"), ("type",toJson "RowPolicyContract.Registry")]])]

end SQLean.RowPolicyContract
