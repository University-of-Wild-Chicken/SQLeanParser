import SQLean.CommentContract.Spec

namespace SQLean.CommentContract.Prerequisites
open Advanced

/-- Only an absent database can succeed without a comment address. For a
write, the physical attribute number and authorization belong to the same
resolved object. -/
def Required (s : State) (ctx : RoleContract.State) (actor : RoleContract.Entry)
    (cmd : CommentOn) (ref : Ref) (address : Option Address) (after : State) : Prop :=
  ref.name ∈ s.closedNames ∧
    match address with
    | none => cmd.kind = .database ∧ resolved s cmd.kind ref = none ∧ after = s
    | some addr =>
      ref.database.all (· == s.database) = true ∧ ref.schema.all s.usableSchemas.contains = true ∧
      ∃ target, resolved s cmd.kind ref = some target ∧ correctKind cmd.kind target = true ∧
        position target ref.column = some addr ∧ authorized ctx actor target = some true ∧
        after = replace s addr cmd.text

theorem required (parsed : split cmd = some ref) (c : Certificate schema roles state cmd) :
    Required c.before c.ctx c.actor cmd ref c.address c.after := by
  have step := c.transition
  generalize c.address = address at step ⊢
  generalize c.after = after at step ⊢
  cases step with
  | write splitRef closed db access found kind bound auth _ =>
    cases Option.some.inj (parsed.symm.trans splitRef)
    exact ⟨closed,db,access,_,found,kind,bound,auth,rfl⟩
  | missingDatabase kind splitRef closed absent =>
    cases Option.some.inj (parsed.symm.trans splitRef)
    exact ⟨closed,kind,absent,rfl⟩

end SQLean.CommentContract.Prerequisites
