import SQLean.WrittenDomainContract.Spec
namespace SQLean.WrittenDomainContract
open Advanced

/-- Both positive and negative results refer to the same ordered evaluation.
Unknown input facts cannot produce a rejection certificate. -/
inductive Decision (s : State) (cmd : WrittenDomain) where
  | accepted (cert : Certificate s cmd)
  | rejected (code : String) (consistent : legal s = true)
      (first : evaluate s cmd = .error (.rejected code))
      (impossible : ¬ ∃ after, Transition s cmd after)
  | uncovered (obligation : String)

def decideDomain (s : State) (cmd : WrittenDomain) : Decision s cmd :=
  if h₀ : legal s = true then
    match h : evaluate s cmd with
    | .error (.rejected code) => .rejected code h₀ h (noSuccessor h)
    | .error (.uncovered why) => .uncovered why
    | .ok after =>
      if h₁ : legal after = true then .accepted ⟨after,h₀,h,h₁⟩ else .uncovered "consistent successor"
  else .uncovered "consistent catalog"

def check (s : State) (cmd : WrittenDomain) : Evaluation (Certificate s cmd) :=
  match decideDomain s cmd with
  | .accepted cert => .ok cert
  | .rejected code _ _ _ => .error (.rejected code)
  | .uncovered why => .error (.uncovered why)

def Registered (cmd : WrittenDomain) : Option State → Type
  | none => Empty
  | some s => Certificate s cmd

def checkRegistered (cmd : WrittenDomain) (fuel : Nat) : (s : Option State) → Except SelectContract.Failure (Registered cmd s)
  | none => .error (.unsupported ⟨"domain.catalog","Supply the domain type, schema, collation and value inventory"⟩)
  | some s => do
    if fuel == 0 then throw (.inconclusive ⟨"domain.budget","Transition budget exhausted"⟩)
    match check s cmd with
    | .ok c => return c
    | .error (.rejected code) => throw (.invalid ⟨"postgresql." ++ code,"PostgreSQL rejects this domain definition in the supplied catalog"⟩)
    | .error (.uncovered detail) => throw (.unsupported ⟨"domain.coverage",detail⟩)

def refute? (s : State) (cmd : WrittenDomain) (code : String) :
    Option (PLift (evaluate s cmd = .error (.rejected code) ∧ ¬ ∃ r, Transition s cmd r)) := do
  match h : evaluate s cmd with
  | .error (.rejected actual) =>
    if same : actual = code then return ⟨same ▸ h,noSuccessor (same ▸ h)⟩ else none
  | _ => none

end SQLean.WrittenDomainContract
