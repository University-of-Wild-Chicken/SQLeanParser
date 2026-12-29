import SQLean.RelationLookup

/-! Identity checks from the dependency projection of relationSettings.
An internally owned sequence identifies one physical attribute. Auto
dependencies (including serial defaults) do not confer identity. -/
namespace SQLean.RelationIdentityLookup
open Advanced RelationAlterContract.IdentityGuard
open Lean (Json toJson)
open RelationSettingsContract

def internalAt (r : Relation) (a : RelationSettingsContract.Column) (l : SequenceLink) :=
  l.schema == r.schema && l.table == r.name && l.column == a.ordinal && l.dependency == "i"

/-- A closed negative table flag can stand alone. A positive flag
requires a complete dependency inventory for this column. -/
def identity? (r : Relation) (a : RelationSettingsContract.Column) (links : Option (List SequenceLink)) : Option Bool := do
  if !r.hasOwnedSequences then return false
  let rows ← links
  match rows.filter (internalAt r a) with
  | [] => return false
  | [_] => return true
  | _ => none

/-- The negative conclusion holds for *every* consistent completion,
including when the list of ownership edges was omitted. -/
theorem identity_iff (h : identity? r a links = some b)
    (full : List SequenceLink) (given : ∀ ls, links = some ls → full = ls)
    (closed : r.hasOwnedSequences = false → ∀ l ∈ full, internalAt r a l = false) :
    b = true ↔ ∃ l ∈ full, internalAt r a l = true := by
  cases own : r.hasOwnedSequences with
  | false =>
    simp [identity?,own] at h
    exact ⟨fun yes => by simp [yes] at h, fun ⟨l,mem,e⟩ => by simp [closed own l mem] at e⟩
  | true =>
    cases links with
    | none => simp [identity?,own] at h
    | some ls =>
      have same := given ls rfl
      subst full
      simp [identity?,own] at h
      cases hit : ls.filter (internalAt r a) with
      | nil =>
        simp [hit] at h
        exact ⟨fun yes => by simp [yes] at h, fun ⟨l,mem,e⟩ => by
          have incl := List.mem_filter.mpr ⟨mem,e⟩
          rw [hit] at incl
          contradiction⟩
      | cons l tail =>
        have mem : l ∈ ls.filter (internalAt r a) := by simp [hit]
        obtain ⟨inList,yes⟩ := List.mem_filter.mp mem
        cases tail <;> simp [hit] at h
        exact ⟨fun _ => ⟨l,inList,yes⟩,fun _ => h⟩

private def split? : List RelationAlterStep → Option (Bool × RelationAlterStep)
  | [a] => some (false,a)
  | [.logged true,a] => some (true,a)
  | _ => none

/-- The parser can represent duplicate generation mode edits. PostgreSQL
checks these before inspecting the identity bit. -/
private def read? : RelationAlterStep → Option (Name × Test)
  | .changeIdentity n xs => do
    guard (!xs.isEmpty && (xs.filter (· matches .generated _)).length ≤ 1)
    return (n,.edit xs)
  | .dropIdentity n guarded => some (n,.dropIdentity guarded)
  | .dropExpression n guarded => some (n,.dropExpression guarded)
  | _ => none

private def observation? (src : String) : Option State := do
  guard (RelationLookup.isolated src "relationSettings")
  let some s ← (decode src).toOption | none
  guard (legal s)
  return s

structure Plan where
  table : Relation
  column : RelationSettingsContract.Column
  preLog : Bool
  test : Test

def plan? (s : State) (cmd : RelationAlteration) : Option Plan := do
  guard (cmd.kind == .table)
  let .relation _ _ name actions := cmd.target | none
  let (preLog,step) ← split? actions
  let (n,test) ← read? step
  guard (DDLContract.userColumn n)
  let some r ← RelationLookup.Alter.relation? s name | none
  guard (r.owned && r.kind == "r" && !r.hasChildren)
  guard (!preLog || r.persistence == "p")
  let a ← r.columns.find? (·.name == n)
  return ⟨r,a,preLog,test⟩

structure Checked (source : String) (cmd : RelationAlteration) where
  snapshot : State
  supplied : observation? source = some snapshot
  plan : Plan
  selected : plan? snapshot cmd = some plan
  observed : identity? plan.table plan.column snapshot.sequenceLinks = some plan.test.identityBit
  raw : ConstraintActions.relation cmd = none
  admissible : RelationAlterContract.Prerequisites.Admissible cmd

def inspect? (source : String) (cmd : RelationAlteration) : Option (Checked source cmd) := do
  let ⟨s,fromSource⟩ ← (observation? source).attach
  let ⟨p,selected⟩ ← (plan? s cmd).attach
  if h : identity? p.table p.column s.sequenceLinks = some p.test.identityBit then
    if raw : ConstraintActions.relation cmd = none then
      let ⟨ok⟩ ← RelationAlterContract.Prerequisites.evidence cmd
      return ⟨s,fromSource,p,selected,h,raw,ok⟩
  none

theorem Checked.internal_iff (c : Checked src cmd)
    (rows : List SequenceLink)
    (given : ∀ ls, c.snapshot.sequenceLinks = some ls → rows = ls)
    (closed : c.plan.table.hasOwnedSequences = false →
      ∀ l ∈ rows, internalAt c.plan.table c.plan.column l = false) :
    c.plan.test.identityBit = true ↔ ∃ l ∈ rows, internalAt c.plan.table c.plan.column l = true :=
  identity_iff c.observed rows given closed

abbrev Checked.Completes (c : Checked src cmd) (s : RelationAlterContract.State) :=
  Completion s cmd c.plan.column.name c.plan.column.ordinal
    ⟨c.plan.table.schema,c.plan.table.name⟩ c.plan.preLog c.plan.test

theorem Checked.exact (c : Checked src cmd) (full : c.Completes s) :
    (∃ next, RelationAlterContract.Transition s cmd next) ↔ c.plan.test.unchanged = true := by
  constructor
  · intro outcome
    cases h : c.plan.test.unchanged with
    | false => exact (full.refutes c.raw h outcome).elim
    | true => rfl
  · intro ok
    exact ⟨s,full.preserved c.raw ok c.admissible⟩

def Checked.json (c : Checked src cmd) : Json :=
  Json.mkObj [("schema",toJson c.plan.table.schema),("name",toJson c.plan.table.name),
    ("column",toJson c.plan.column.name),("ordinal",toJson c.plan.column.ordinal),
    ("identity",toJson c.plan.test.identityBit),("loggedPrefix",toJson c.plan.preLog),
    ("evidence",toJson (if c.plan.table.hasOwnedSequences then "sequenceLinks" else "hasOwnedSequences"))]

def conditions := RelationLookup.conditions ++ [
  "The stock identity to internal sequence dependency is intact. Sequence links, if present, are complete and use physical attribute numbers.",
  "The target is an ordinary owned leaf heap. A leading SET LOGGED is inert on a permanent standalone table without transition triggers."]

private theorem read_step {a : RelationAlterStep} (h : read? a = some (n,t)) :
    t.step n = a := by
  cases a <;> simp [read?,Option.bind_eq_some_iff] at h
  all_goals
    first
    | obtain ⟨rfl,rfl⟩ := h; rfl
    | obtain ⟨_,rfl,rfl⟩ := h; rfl

private theorem split_steps {xs} {t : Test} (h : split? xs = some (b,a)) (same : t.step n = a) :
    t.steps n b = xs := by
  unfold split? at h
  split at h <;> simp at h
  all_goals obtain ⟨rfl,rfl⟩ := h; simp [Test.steps,same]

/-- The reported physical column and the inferred action recover the
actual input action list, including an optional persistence prefix. -/
theorem Checked.actions (c : Checked src cmd) :
    ∃ g inh name, cmd.target = .relation g inh name
      (c.plan.test.steps c.plan.column.name c.plan.preLog) := by
  have h := c.selected
  cases ht : cmd.target with
  | allInTablespace => simp [plan?,ht] at h
  | relation g inh name actions =>
    simp only [plan?,ht,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,⟨preLog,a⟩,parts,⟨n,t⟩,reading,_,_,row,_,done⟩ := h
    cases row with
    | none => contradiction
    | some r =>
      simp only [Option.bind_eq_some_iff] at done
      obtain ⟨_,_,_,_,col,found,output⟩ := done
      have selected : Plan.mk r col preLog t = c.plan := Option.some.inj output
      have same := List.find?_some found
      have eq : col.name = n := eq_of_beq same
      refine ⟨g,inh,name,?_⟩
      rw [← selected]
      change RelationAlterTarget.relation g inh name actions =
        RelationAlterTarget.relation g inh name (t.steps col.name preLog)
      rw [eq,split_steps parts (read_step reading)]

end SQLean.RelationIdentityLookup
