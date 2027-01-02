import SQLean.RelationLookup
import SQLean.RenameContract.Checker

/-! Carry the output of an ALTER TABLE through a constraint rename.
The relation projection has physical keys and local ownership evidence,
but no OIDs. Only an explicit UNIQUE dependency can identify an index
with its owning constraint. A CHECK occupies just a table-local slot. -/
namespace SQLean.RelationAlterContract.ConstraintRename
open Advanced

structure Change where
  table : TypeId
  old : Name
  fresh : Name
  indexed : Bool

namespace Change

def destination (p : Change) : TypeId := ⟨p.table.schema,p.fresh⟩

def move (p : Change) (id : TypeId) : TypeId :=
  if p.indexed = true ∧ id = ⟨p.table.schema,p.old⟩ then p.destination else id

def member (p : Change) (c : Check) : Check :=
  if c.name == p.old then {c with name := p.fresh} else c

def relation (p : Change) (r : Relation) : Relation :=
  if r.id = p.table then {r with constraints := r.constraints.map p.member}
  else {r with id := p.move r.id}

def key (p : Change) (j : UniqueIndex) : UniqueIndex :=
  if j.table = p.table ∧ j.constraintName = p.old then
    {j with constraintName := p.fresh, index := p.destination}
  else j

def checkLink (p : Change) (d : Int4Check) : Int4Check :=
  if d.table = p.table ∧ d.constraintName = p.old then {d with constraintName := p.fresh} else d

theorem checkLink_preserves (p : Change) (d : Int4Check) :
    (p.checkLink d).comparison? = d.comparison? ∧
    (p.checkLink d).attnum = d.attnum ∧ (p.checkLink d).table = d.table := by
  unfold checkLink
  split <;> exact ⟨rfl,rfl,rfl⟩

def links (p : Change) (l : Relationships) : Relationships :=
  if p.indexed then
    {l with indexes := l.indexes.map fun i => {i with id := p.move i.id},
            uniqueIndexes := l.uniqueIndexes.map (·.map p.key)}
  else {l with int4Checks := l.int4Checks.map (·.map p.checkLink)}

def apply (p : Change) (s : State) : State :=
  {s with relations := s.relations.map p.relation, relationships := s.relationships.map p.links}

/-- The backing relation, its link to the heap and the internally owned
constraint move to the same name. Each record retains its other fields,
including the physical attribute number and NULL policy. -/
theorem linked (p : Change) (j : UniqueIndex) (i : Relation) (c : Check)
    (backed : p.indexed = true) (heap : j.table = p.table)
    (old : j.constraintName = p.old) (same : c.name = p.old)
    (index : j.index = ⟨p.table.schema,p.old⟩) (physical : i.id = j.index)
    (distinct : i.id ≠ p.table) :
    p.member c = {c with name := p.fresh} ∧
    p.relation i = {i with id := p.destination} ∧
    p.move j.index = p.destination ∧
    p.key j = {j with constraintName := p.fresh, index := p.destination} := by
  simp [member,relation,key,move,physical,index,same,backed,heap,old,
    show (⟨p.table.schema,p.old⟩ : TypeId) ≠ p.table by rwa [physical,index] at distinct]

theorem preserved (p : Change) (s : State) :
    ((p.apply s).relations.map fun r => (r.columns,r.physicalSlots,r.empty)) =
      (s.relations.map fun r => (r.columns,r.physicalSlots,r.empty)) ∧
    ((p.apply s).relationships.bind (·.int4Values)) = s.relationships.bind (·.int4Values) := by
  constructor
  · simp only [apply,List.map_map]
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply,relation]
    split <;> rfl
  · cases h : s.relationships with
    | none => simp [apply,h]
    | some l => cases hi : p.indexed <;> simp [apply,links,h,hi]

end Change

private def gap {α} : Eval α := .error (.uncovered "local constraint and owned index")

private def lookup (s : State) (ref : TruncateTarget) (guarded : Bool) : Eval (Option Relation) := do
  let path := (ref.schema.map List.singleton).getD s.searchPath
  unless ref.database.isNone && DDLContract.exactName ref.name &&
      !path.isEmpty && path.all (fun n => s.usableSchemas.contains n &&
        n != "pg_temp" && !n.startsWith "pg_temp_") do gap
  findRelation s ⟨ref.schema.toList ++ [ref.name],[]⟩ guarded

private def resolve (s : State) (l : Relationships) (cmd : RenameCommand) :
    Eval (Option (Relation × Name × Name)) := do
  match cmd with
  | .rename (.relation .table guarded ref (.constraint old)) fresh =>
    let some r ← lookup s ref guarded | return none
    return some (r,old,fresh)
  | .rename (.relation .index guarded ref .relation) fresh =>
    let some i ← lookup s ref guarded | return none
    unless i.kind == "i" && i.owned && !i.systemProtected do gap
    let some j := l.uniqueIndexes.bind fun xs => xs.find? (·.index == i.id) | gap
    let some r := s.relations.find? (·.id == j.table) | gap
    return some (r,j.constraintName,fresh)
  | _ => gap

/-- Resolve the source before checking the destination. PostgreSQL
renames a UNIQUE constraint via its index, so a pg_class conflict takes
precedence over a second constraint of the requested name. -/
def plan (s : State) (cmd : RenameCommand) : Eval (Option Change) := do
  let some l := s.relationships | gap
  unless s.superuser && l.environment.isSome do gap
  -- IF EXISTS guards the relation lookup, never the member lookup below.
  let some (r,old,fresh) ← resolve s l cmd | return none
  let some t := l.tables.find? (·.id == r.id) | gap
  unless DDLContract.exactName old && DDLContract.exactName fresh && old != fresh &&
      r.kind == "r" && r.owned && !r.systemProtected && localHeap r t do gap
  let _ ← heapOwner s r
  let some c := r.constraints.find? (·.name == old) | throw (.rejected "42704")
  unless c.independent do gap
  let p : Change := ⟨r.id,old,fresh,c.kind == "u"⟩
  if p.indexed then
    unless s.closedNames.contains fresh && l.uniqueIndexes.any (fun xs =>
        xs.any fun j => j.table == r.id && j.constraintName == old && !j.referenced) do gap
    if s.relations.any (·.id == p.destination) then throw (.rejected "42P07")
  else unless c.kind == "c" do gap
  if r.constraints.any (·.name == fresh) then throw (.rejected "42710")
  return some p

def successor (s : State) : Option Change → State
  | none => s
  | some p => p.apply s

def Transition (s : State) (cmd : RenameCommand) (after : State) : Prop :=
  legal s = true ∧ legal after = true ∧ ∃ p, plan s cmd = .ok p ∧ successor s p = after

theorem noSuccessor (first : plan s cmd = .error (.rejected code)) :
    ¬ ∃ after, Transition s cmd after := by
  rintro ⟨_,_,_,_,found,_⟩
  rw [first] at found
  contradiction

theorem preserved (step : Transition s cmd after) :
    (after.relations.map fun r => (r.columns,r.physicalSlots,r.empty)) =
      (s.relations.map fun r => (r.columns,r.physicalSlots,r.empty)) ∧
    after.relationships.bind (·.int4Values) = s.relationships.bind (·.int4Values) := by
  obtain ⟨_,_,p,_,rfl⟩ := step
  cases p with
  | none => exact ⟨rfl,rfl⟩
  | some p => exact p.preserved s

structure Certificate (s : State) (cmd : RenameCommand) where
  after : State
  step : Transition s cmd after
  slots : ∀ slot, RenameContract.slot? cmd = some slot → RenameContract.Allocation slot

inductive Decision (s : State) (cmd : RenameCommand) where
  | accepted (cert : Certificate s cmd)
  | rejected (code : String) (consistent : legal s = true)
      (first : plan s cmd = .error (.rejected code)) (impossible : ¬ ∃ after, Transition s cmd after)

def decide? (s : State) (cmd : RenameCommand) : Option (Decision s cmd) := do
  if valid : legal s then
    if free : RenameContract.collision cmd = false then
      match first : plan s cmd with
      | .ok p =>
        if ok : legal (successor s p) then
          return .accepted ⟨successor s p,⟨valid,ok,p,first,rfl⟩,RenameContract.slots_of_no_collision free⟩
        none
      | .error (.rejected code) =>
        return .rejected code valid first (noSuccessor first)
      | .error (.uncovered _) => none
  none

structure Checked (source : String) (cmd : RenameCommand) where
  before : State
  isolated : RelationLookup.isolated source "relationAlterState" = true
  supplied : decode source = .ok (some before)
  decision : Decision before cmd

def inspect? (source : String) (cmd : RenameCommand) : Option (Checked source cmd) := do
  if alone : RelationLookup.isolated source "relationAlterState" then
    match h : decode source with
    | .ok (some s) => return ⟨s,alone,h,← decide? s cmd⟩
    | _ => none
  none

/-- An explicit OID inventory always has priority. Without one, the
relation projection can carry a checked successor to the next ALTER. -/
def Registered (cmd : RenameCommand) : Option RenameContract.State → Option State → Type
  | some s,_ => RenameContract.Certificate (some s) cmd
  | none,none => RenameContract.Certificate none cmd
  | none,some s => Certificate s cmd

def rejection (code : String) : SelectContract.Diagnostic :=
  ⟨"postgresql." ++ code,"PostgreSQL rejects the constraint rename in this catalog"⟩

def check (cmd : RenameCommand) (fuel : Nat) (catalogEmpty : Bool) :
    (r : Option RenameContract.State) → (s : Option State) →
    Except SelectContract.Failure (Registered cmd r s)
  | some r,_ => RenameContract.check (some r) cmd fuel
  | none,none => RenameContract.check none cmd fuel
  | none,some s =>
    match RenameContract.check none cmd fuel with
    | .error (.unsupported d) =>
      match if catalogEmpty then decide? s cmd else none with
      | some (.accepted cert) => .ok cert
      | some (.rejected code _ _ _) => .error (.invalid (rejection code))
      | none => .error (.unsupported d)
    | .error e => .error e
    | .ok cert => nomatch cert.supplied

def conditions := [
  "The superuser acts on an independent permanent heap with local constraints. Closed relation names cover the effective search path and the index schema. No concurrent DDL or event triggers intervene.",
  "UNIQUE links identify the internally owned index. The successor projects names and physical attributes. PostgreSQL object addresses are external."]

end SQLean.RelationAlterContract.ConstraintRename
