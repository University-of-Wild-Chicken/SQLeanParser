import SQLean.PrivilegeContract.OwnerEdits
import SQLean.PrivilegeContract.Json

/-! When an owner revokes its own rights, the implicit grant options
derived from ownership persist. PUBLIC never holds grant options. A
relation-level revocation for these recipients can be checked without
enumerating column grants. Keep the column action as part of the
successor instead of interpreting omitted column ACLs as empty. -/
namespace SQLean.PrivilegeContract.OwnerEdits
open Advanced

/-- Apply these requests to each ACL row for a live column. A request
refers to the physical relation. A missing column name means all columns. -/
structure ColumnEffect where
  optionOnly : Bool
  cascade : Bool
  requests : List Entry
  deriving Repr, BEq, Lean.ToJson

def ColumnEffect.apply (e : ColumnEffect) (rows : List Entry) :=
  e.requests.foldl (applyOne (.revoke e.optionOnly e.cascade)) rows

def Transition.columnEffect? (t : Transition source cmd) : Option ColumnEffect := do
  let .revoke options cascade := cmd.edit | none
  guard (t.input.relations.isNone && t.selected.any fun s =>
    s.row.catalog == "pg_class" && touchesColumns s.id.kind cmd)
  return ⟨options,cascade,← edits (projection t.input t.selected) cmd⟩

def columnConditions := conditions ++ [
  "The selected relations have direct owner ACLs. No attribute inventory was supplied. Apply columnRevocation to the expanded grants on each live column. objectOwnersUnchanged compares only the object list. Implicit grant options from ownership remain in force."]

/-- Split an expanded ACL into relation grants and column grants. -/
def part (columns : Bool) (acl : List Entry) :=
  acl.filter fun e => e.column.isSome == columns

private theorem split_one (options cascade columns : Bool) (request : Entry) (acl : List Entry) :
    part columns (applyOne (.revoke options cascade) acl request) =
    applyOne (.revoke options cascade) (part columns acl) request := by
  induction acl with
  | nil => cases options <;> rfl
  | cons a tail ih =>
    cases options <;> cases h : affected request a <;> cases k : a.column.isSome == columns <;>
      simp [applyOne,part,h,k] at ih ⊢ <;> exact ih

theorem ColumnEffect.split (e : ColumnEffect) (columns : Bool) (acl : List Entry) :
    part columns (e.apply acl) = e.apply (part columns acl) := by
  unfold apply
  induction e.requests generalizing acl with
  | nil => rfl
  | cons a tail ih => rw [List.foldl_cons,List.foldl_cons,ih,split_one]

theorem ColumnEffect.perm (e : ColumnEffect) (h : a.Perm b) : (e.apply a).Perm (e.apply b) := by
  unfold apply
  induction e.requests generalizing a b with
  | nil => exact h
  | cons r tail ih =>
    simp only [List.foldl_cons]
    apply ih
    cases e.optionOnly <;> simp only [applyOne]
    · exact h.filter _
    · exact h.map _

private theorem wellFormed_revoke (s : State) (options cascade : Bool) (r : Entry)
    (wf : wellFormed s = true) :
    wellFormed {s with acl := applyOne (.revoke options cascade) s.acl r} = true := by
  simp only [wellFormed,Bool.and_eq_true,decide_eq_true_eq] at wf ⊢
  obtain ⟨⟨rest,attrs⟩,slots⟩ := wf
  cases options
  · refine ⟨⟨rest,?_⟩,?_⟩
    · exact List.all_eq_true.mpr fun e h =>
        List.all_eq_true.mp attrs e (List.mem_filter.mp h).1
    · exact (List.filter_sublist.map _).nodup slots
  · refine ⟨⟨rest,?_⟩,?_⟩
    · simp only [applyOne,List.all_eq_true,List.mem_map] at attrs ⊢
      rintro _ ⟨e,prior,rfl⟩
      have ok := attrs e prior
      split
      · simp only [Bool.and_eq_true] at ok
        simp only [Bool.and_eq_true]
        exact ⟨⟨ok.1.1,rfl⟩,ok.2⟩
      · exact ok
    · simp only [applyOne,List.map_map]
      refine Eq.mpr (congrArg List.Nodup ?_) slots
      apply congrArg (List.map · s.acl)
      funext a
      simp only [Function.comp_apply]
      split <;> rfl

theorem ColumnEffect.wellFormed (e : ColumnEffect) (s : State)
    (wf : PrivilegeContract.wellFormed s = true) :
    PrivilegeContract.wellFormed {s with acl := e.apply s.acl} = true := by
  unfold apply
  induction e.requests generalizing s with
  | nil => exact wf
  | cons request tail ih =>
    exact ih _ (wellFormed_revoke s e.optionOnly e.cascade request wf)

/-- A full description can contain additional column ACLs in any order.
The target expansion, issuer and recipients must agree, and all grants
on selected objects must come directly from their owner. No post-state
condition is assumed. -/
structure Completion (base full : State) (cmd : ObjectPrivileges) : Prop where
  input : wellFormed full = true
  objectAcl : (part false full.acl).Perm base.acl
  expansion : edits full cmd = edits base cmd
  issuer : cmd.grantor.all (fun g => grantee full g == some (some full.currentUser)) = true
  direct : ∃ objs, targets full cmd.targets = some objs ∧ objs.all (fun o =>
    o.owner == full.currentUser && full.acl.all (fun e =>
      e.object != o.id || e.grantor == o.owner)) = true

/-- Every agreeing completion admits the full transition. Its object
ACL agrees with the computed successor and the omitted columns follow
the emitted action, even when the object ACL does not change. -/
theorem Transition.complete_revoke (t : Transition source cmd) {e : ColumnEffect}
    (symbolic : t.columnEffect? = some e)
    (given : Completion (projection t.input t.selected) full cmd) :
    ∃ out, Valid full cmd out ∧ (part false out.acl).Perm t.next.acl ∧
      part true out.acl = e.apply (part true full.acl) := by
  obtain ⟨_,requests,_,writes,_,_,allowed,after⟩ := t.valid.transition
  obtain ⟨objs,found,owner⟩ := given.direct
  cases kind : cmd.edit with
  | grant option => simp [columnEffect?,kind] at symbolic
  | revoke options cascade =>
    simp only [columnEffect?,kind,writes,guard] at symbolic
    split at symbolic
    case isFalse => contradiction
    simp at symbolic
    subst e
    let effect : ColumnEffect := ⟨options,cascade,requests⟩
    refine ⟨{full with acl := effect.apply full.acl},
      ⟨given.input,t.valid.maskOK,⟨objs,requests,found,given.expansion.trans writes,
        given.issuer,owner,allowed,by rw [kind]; rfl⟩,effect.wellFormed full given.input⟩,?_,
      effect.split true full.acl⟩
    rw [after,kind]
    change (part false (effect.apply full.acl)).Perm (effect.apply _)
    rw [effect.split]
    exact effect.perm given.objectAcl

end SQLean.PrivilegeContract.OwnerEdits
