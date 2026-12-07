import SQLean.RelationAlterContract.Spec
namespace SQLean.RelationAlterContract
open Advanced

def check (s : State) (cmd : RelationAlteration) : Eval (Certificate s cmd) := do
  if h₀ : legal s = true then
    match h : evaluate s cmd with
    | .error issue => throw issue
    | .ok after =>
      if h₁ : legal after = true then return ⟨after,h₀,h,h₁⟩ else .error (.uncovered "consistent successor")
  else .error (.uncovered "consistent catalog")

def Registered (cmd : RelationAlteration) : Option State → Type
  | none => Empty
  | some s => Certificate s cmd

def checkRegistered (cmd : RelationAlteration) (fuel : Nat) : (s : Option State) → Except SelectContract.Failure (Registered cmd s)
  | none => .error (.unsupported ⟨"relation_alter.catalog","Supply the relation, schema and tablespace inventory"⟩)
  | some s => do
    if fuel == 0 then throw (.inconclusive ⟨"relation_alter.budget","Transition budget exhausted"⟩)
    match check s cmd with
    | .ok c => return c
    | .error (.rejected code) => throw (.invalid ⟨"postgresql." ++ code,"PostgreSQL rejects this relation alteration in the supplied catalog"⟩)
    | .error (.uncovered detail) => throw (.unsupported ⟨"relation_alter.coverage",detail⟩)

def refute? (s : State) (cmd : RelationAlteration) (code : String) :
    Option (PLift (evaluate s cmd = .error (.rejected code) ∧ ¬ ∃ r, Transition s cmd r)) := do
  match h : evaluate s cmd with
  | .error (.rejected actual) =>
    if same : actual = code then return ⟨same ▸ h,noSuccessor (same ▸ h)⟩ else none
  | _ => none

end SQLean.RelationAlterContract
