import SQLean.ExtensionContract.Spec

namespace SQLean.ExtensionContract.Prerequisites
open Advanced

/-- IF NOT EXISTS can bypass option interpretation when the package is installed. -/
def conflict (cmd : ExtensionDDL) : Bool :=
  match cmd.edit with
  | .create guarded options => !guarded && !uniqueOptions options
  | .update vs => decide (1 < vs.length)
  | _ => false

theorem excludes (bad : conflict cmd = true) (cert : Certificate s cmd) : False := by
  have step := cert.step
  generalize cert.after = out at step
  cases step with
  | create _ _ ok _ _ _ _ _ _ =>
    simp [conflict,ok] at bad
  | current _ _ _ _ ok _ | update _ _ _ _ ok _ _ =>
    exact Nat.not_lt_of_ge ok (of_decide_eq_true bad)
  | _ => contradiction

def Required (s : State) (cmd : ExtensionDDL) (after : State) : Prop :=
  let installed := fun e : Installed => e ∈ s.installed ∧ e.name = cmd.name
  let owned := fun e => installed e ∧ owns s e.owner = true
  let package := fun p : Package => p ∈ s.packages ∧ p.name = cmd.name
  match cmd.edit with
  | .create guarded os =>
    (guarded = true ∧ after = s ∧ ∃ e, installed e) ∨
    (s.installed.any (·.name == cmd.name) = false ∧ uniqueOptions os = true ∧
      (schemas os).all s.schemas.contains = true ∧ ∃ p v ns, package p ∧
      requested p (versions os) = some v.version ∧
      (v.namespaceName <|> (schemas os).head? <|> s.creationSchema) = some ns ∧
      ns ∈ s.schemas ∧ ScriptStep s p none v)
  | .update vs =>
    vs.length ≤ 1 ∧ ∃ e p, owned e ∧ package p ∧
      ((requested p vs = some e.version ∧ after = s) ∨
        ∃ v, requested p vs = some v.version ∧ ScriptStep s p (some e.version) v)
  | .member add kind ref =>
    supportedKind kind = true ∧ ref.name ∈ s.closedObjects ∧
    ∃ e m, owned e ∧ resolve s kind ref = some m ∧
      CommentContract.correctKind kind m.object = true ∧ m.object.owner.any (owns s) = true ∧
      m.extension = (if add then none else some e.name) ∧
      (!(add && kind == .schema && ref.name == e.schema)) = true

theorem required (cert : Certificate s cmd) : Required s cmd cert.after := by
  have step := cert.step
  generalize cert.after = out at step ⊢
  cases step with
  | existing e h => exact .inl ⟨rfl,rfl,e,h,rfl⟩
  | create p fresh ok v schemas _ chosen known script =>
    exact .inr ⟨fresh,ok,schemas,_,_,_,⟨p,rfl⟩,v,chosen,known,script⟩
  | current e auth p same opts version =>
    exact ⟨opts,_,_,⟨⟨e,rfl⟩,auth⟩,⟨p,same⟩,.inl ⟨version,rfl⟩⟩
  | update e auth p same opts version script =>
    exact ⟨opts,_,_,⟨⟨e,rfl⟩,auth⟩,⟨p,same⟩,.inr ⟨_,version,script⟩⟩
  | member e auth kind _ _ _ closed bound correct _ owner prior acyclic =>
    exact ⟨kind,closed,_,_,⟨⟨e,rfl⟩,auth⟩,bound,correct,owner,prior,acyclic⟩

end SQLean.ExtensionContract.Prerequisites
