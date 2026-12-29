import SQLean.CatalogObjectContract.Lookup
import SQLean.RoleContract.Session
import SQLean.ObjectOwnerContract.Checker

/-! Existing ownership data may already answer role prerequisites.
Only a closed pg_authid key can turn a missing row into negative evidence. -/
namespace SQLean.RoleContract.Owners
open Advanced Prerequisites
abbrev Inventory := ObjectOwnerContract.State

def facts (o : Inventory) : Session.Facts :=
  ⟨o.actor,o.sessionUser,o.roles.map (fun r => (r.name,r.superuser)),false⟩

/-- Attribute rows in the ownership projection need not cover the role
graph. An unlisted role may be supplied by a later completion. -/
structure Agrees (o : Inventory) (s : State) (actor : Entry) : Prop extends
    Session.Agrees (facts o) s actor where
  absent : ∀ n, ObjectOwnerContract.closed o "pg_authid" n = true →
    (facts o).superuser.lookup n = none → n ∉ s.schema.roles

def observe (o : Inventory) : Fact → Option Bool
  | .existsRole (.named n) =>
    if ((facts o).superuser.lookup n).isSome then some true
    else if ObjectOwnerContract.closed o "pg_authid" n then some false else none
  | .existsRole .publicRole => some false
  | .existsRole _ => some true
  | .self ref => ((facts o).target ref).map (· == o.actor)
  | .superuser ref => ((facts o).target ref).bind (fun n => (facts o).superuser.lookup n)
  | .canDrop => none

def input (s : State) : Input := ⟨s.schema,s.roles⟩

theorem Agrees.role (h : Agrees o s actor) (ref : SchemaRole) :
    (input s).role ref = (facts o).target ref := by
  cases ref <;> simp [Input.role,input,Session.Facts.target,h.current,h.session]

theorem Agrees.sound (h : Agrees o s actor) (q : Fact) (seen : observe o q = some b) :
    q.read (input s) = some b := by
  cases q with
  | canDrop => contradiction
  | existsRole ref =>
    cases ref with
    | named n =>
      cases found : (facts o).superuser.lookup n with
      | some v =>
        have present := (h.known n v found).1
        simp [observe,found] at seen
        simp [Fact.read,input,present,seen]
      | none =>
        by_cases closed : ObjectOwnerContract.closed o "pg_authid" n = true
        · have missing := h.absent n closed found
          simp [observe,found,closed] at seen
          simp [Fact.read,input,missing,seen]
        · simp [observe,found,closed] at seen
    | _ => exact seen
  | self ref =>
    cases ref <;> simp [observe,Fact.read,Session.Facts.target,input,Input.role,h.current,h.session,
      facts] at seen ⊢ <;> exact seen
  | superuser ref =>
    cases target : (facts o).target ref with
    | none => simp [observe,target] at seen
    | some n =>
      simp [observe,target] at seen
      obtain ⟨_,e,lookup,flag⟩ := h.known n b seen
      have role := (h.role ref).trans target
      simp [Fact.read,Input.entry,role]
      change (s.lookup n).map (fun a => a.flags.contains .superuser) = some b
      simp [lookup,flag]

/-- A resolved leaf is the same leaf obtained by specializing at any
agreeing full role state. In particular, an unknown grantor cannot be
bypassed to return a later error in the target list. -/
abbrev Leaf (o : Inventory) (p : Plan) :=
  {r : Plan // ∀ s actor, Agrees o s actor → Specializes (input s) p r}

def terminal? (o : Inventory) : (p : Plan) → Option (Leaf o p)
  | .unchanged => some ⟨_,fun _ _ _ => .unchanged⟩
  | .reject _ => some ⟨_,fun _ _ _ => .reject⟩
  | .remaining _ => none
  | .branch q yes no => do
    match seen : observe o q with
    | none => none
    | some true =>
      let r ← terminal? o yes
      return ⟨r.val,fun s a h => .yes (h.sound q seen) (r.property s a h)⟩
    | some false =>
      let r ← terminal? o no
      return ⟨r.val,fun s a h => .no (h.sound q seen) (r.property s a h)⟩

theorem full_answer (r : Leaf o p) (h : Agrees o s actor) :
    (specialize (input s) p).val = r.val :=
  deterministic (specialize _ _).property (r.property s actor h)

/-- The no-option ALTER can only preserve the state. Tie a permission
success directly to the full transition, including when the target is
the current user. -/
theorem unchanged (h : Agrees o s actor) (raw : roleAction ⟨alias,.declaration false ref []⟩ = none)
    (allowed : Session.permits? (facts o) ref = some true) :
    Transition s actor ⟨alias,.declaration false ref []⟩ after ↔ after = s := by
  simpa using Session.transition_iff h.toAgrees alias ref raw allowed after

/-- A catalogObjects or renameState registration also contains a role
projection. Require the enclosing inventory to be legal, with no other
registrations competing for current or session user. -/
def inventory? (source : String) : Option Inventory := do
  let fields ← ((Lean.Json.parse source).bind Lean.Json.getObj?).toOption
  if !fields.contains "objectOwners" then
    return ← CatalogObjectContract.Lookup.projectedOwner? source
  guard (fields.contains "tables" && fields.toList.all (fun (k,v) =>
    k == "tables" || k == "objectOwners" || (k == "rawModeVariables" && v == Lean.Json.arr #[])))
  let some o ← (ObjectOwnerContract.decode source).toOption | none
  return o

def lookup? (source : String) (cmd : RoleDDL) : Option Plan := do
  let o ← inventory? source
  guard (ObjectOwnerContract.legal o && o.roles.all (fun r => SchemaContract.ordinaryRole r.name))
  let _ ← Prerequisites.check? ⟨none,none⟩ cmd
  let leaf ← terminal? o (plan cmd)
  match leaf.val with
  | .unchanged =>
    let .declaration false ref [] := cmd.edit | none
    guard (Session.permits? (facts o) ref == some true)
    return .unchanged
  | .reject code => return .reject code
  | _ => none

end SQLean.RoleContract.Owners

