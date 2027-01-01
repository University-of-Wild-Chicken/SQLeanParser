import SQLean.RelationLookup
import SQLean.ObjectDropContract.Spec

/-! A relation alteration records the exact UNIQUE key but no system
OIDs. Resolve the index by name first, then use the internal dependency
to exclude deletion in every matching object graph. -/
namespace SQLean.RelationAlterContract.OwnedIndex
open Advanced

def resolve? (s : State) (cmd : ObjectRemoval) : Option UniqueIndex := do
  let .relations .index false [path] := cmd.targets | none
  let schemas ← match path with
    | [_] => some s.searchPath
    | [ns,_] => some [ns]
    | _ => none
  guard (s.superuser && path.all DDLContract.exactName && !schemas.isEmpty &&
    schemas.all fun ns => s.usableSchemas.contains ns && ns != "pg_temp" && !ns.startsWith "pg_temp_")
  let .ok (some index) := findRelation s ⟨path,[]⟩ cmd.ifExists | none
  guard (index.kind == "i" && index.owned && !index.systemProtected)
  let l ← s.relationships
  let key ← l.uniqueIndexes.bind fun xs => xs.find? (·.index == index.id)
  let heap ← s.relations.find? (·.id == key.table)
  let table ← l.tables.find? (·.id == key.table)
  guard (heap.kind == "r" && heap.owned && !heap.systemProtected && localHeap heap table)
  let _ ← (heapOwner s heap).toOption
  return key

structure Refutation (s : State) (cmd : ObjectRemoval) where
  key : UniqueIndex
  consistent : legal s = true
  ordinary : ObjectDropContract.concurrent? cmd = none
  resolved : resolve? s cmd = some key

/-- The OIDs come from the completing catalog. Even IF EXISTS and
CASCADE cannot remove the hit as a single independent index. -/
theorem Refutation.excludes {s : State} {cmd : ObjectRemoval} (r : Refutation s cmd)
    (full : ObjectDropContract.State) (relation : TypeId → Nat) (constraint : TypeId → Name → Nat)
    (resolved : ObjectDropContract.lookupTargets (ObjectDropContract.nameSlice full cmd) cmd =
      .ok [some ⟨"pg_class",relation r.key.index,0⟩])
    (closed : full.graph.closed.contains ⟨"pg_class",relation r.key.index,0⟩ = true)
    (linked : ⟨⟨"pg_class",relation r.key.index,0⟩,
      ⟨"pg_constraint",constraint r.key.table r.key.constraintName,0⟩,"i"⟩ ∈ full.graph.dependencies) :
    ¬ Nonempty (ObjectDropContract.Certificate (some full) cmd) := by
  have mode : ObjectDropContract.checkMode full cmd = .ok () := by
    simp [ObjectDropContract.checkMode,r.ordinary,pure,Except.pure]
  exact ObjectDropContract.noCertificate
    (ObjectDropContract.ownedIndexRefusal full cmd _ _ mode resolved closed linked)

def refute? (s : State) (cmd : ObjectRemoval) : Option (Refutation s cmd) := do
  if ordinary : ObjectDropContract.concurrent? cmd = none then
    match resolved : resolve? s cmd with
    | some j =>
      if valid : legal s then return ⟨j,valid,ordinary,resolved⟩
      none
    | none => none
  none

structure Checked (source : String) (cmd : ObjectRemoval) where
  before : State
  isolated : RelationLookup.isolated source "relationAlterState" = true
  supplied : decode source = .ok (some before)
  refusal : Refutation before cmd

def inspect? (source : String) (cmd : ObjectRemoval) : Option (Checked source cmd) := do
  let .relations .index false [_] := cmd.targets | none
  if alone : RelationLookup.isolated source "relationAlterState" then
    match h : decode source with
    | .ok (some s) => return ⟨s,alone,h,← refute? s cmd⟩
    | _ => none
  none

def diagnostic : SelectContract.Diagnostic :=
  ⟨"postgresql.2BP01","The UNIQUE constraint requires this index"⟩

def conditions := [
  "The superuser acts on a permanent independent heap in a writable session with stable lookup, no concurrent DDL and no event triggers.",
  "The UNIQUE link records the internal dependency of the resolved index on its owning constraint. PostgreSQL object addresses are external."]

end SQLean.RelationAlterContract.OwnedIndex
