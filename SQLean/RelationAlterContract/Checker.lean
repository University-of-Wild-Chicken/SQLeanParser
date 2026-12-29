import SQLean.RelationAlterContract.Prerequisites
namespace SQLean.RelationAlterContract
open Advanced

/-- Every decisive result carries either a successor or the precise
evaluation failure together with the impossibility of any successor. -/
inductive Decision (s : State) (cmd : RelationAlteration) where
  | accepted (cert : Certificate s cmd)
  | rejected (code : String) (consistent : legal s = true)
      (first : evaluate s cmd = .error (.rejected code))
      (impossible : ¬ ∃ after, Transition s cmd after)
  | uncovered (obligation : String)

def decideRelation (s : State) (cmd : RelationAlteration) : Decision s cmd :=
  if h₀ : legal s = true then
    match h : evaluate s cmd with
    | .error (.rejected code) => .rejected code h₀ h (noSuccessor h)
    | .error (.uncovered why) => .uncovered why
    | .ok after =>
      if h₁ : legal after = true then
        match Prerequisites.evidence cmd with
        | some ⟨required⟩ => .accepted ⟨after,h₀,h,h₁,required⟩
        | none => .uncovered "relation action prerequisites"
      else .uncovered "consistent successor"
  else .uncovered "consistent catalog"

def check (s : State) (cmd : RelationAlteration) : Eval (Certificate s cmd) :=
  match decideRelation s cmd with
  | .accepted cert => .ok cert
  | .rejected code _ _ _ => .error (.rejected code)
  | .uncovered why => .error (.uncovered why)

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
