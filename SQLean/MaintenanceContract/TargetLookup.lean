import SQLean.MaintenanceContract.Targets
import SQLean.MaintenanceContract.Prerequisites
import SQLean.ClosedAlter.Checker
import SQLean.PrivilegeTarget.Spec

/-! A closed projection of pg_class names can rule out a required lookup
without choosing a maintenance plan, owner, or physical index layout. -/
namespace SQLean.MaintenanceContract.TargetLookup
open Advanced SelectContract
open Lean (Json toJson)

private abbrev path := PrivilegeTarget.path

def Covers (tables : Catalog) (s : PrivilegeContract.State) (ref : ConstraintRef) :=
  PrivilegeTarget.Covers tables InitialCatalog.relationNames s ref

def CoversIndexes (tables : Catalog) (s : PrivilegeContract.State) (reg : Indexes.Registry)
    (ref : ConstraintRef) :=
  ClosedAlter.Covers tables InitialCatalog.relationNames reg.indexes Indexes.Entry.schema
    Indexes.Entry.name (path s ref)

private theorem noIndexTarget {ts s reg ref}
    (a : ClosedAlter.Absent ts InitialCatalog.relationNames ref.name)
    (complete : Covers ts s ref) (indices : CoversIndexes ts s reg ref) :
    Indexes.lookup s reg ref = none := by
  let ids := (s.objects.filter (fun o =>
    [PrivilegeObjectKind.table,.sequence].contains o.id.kind && o.id.name == ref.name)).map
    (fun o => (o.id.schema,Indexes.Class.relation o.id))
  let indexes := (reg.indexes.filter (·.name == ref.name)).map (fun i => (some i.schema,Indexes.Class.index i))
  have miss : (path s ref).find? (fun n => (ids ++ indexes).any (fun row => row.1 == some n)) = none := by
    apply List.find?_eq_none.mpr
    intro ns mem hit
    obtain ⟨row,found,eq⟩ := List.any_eq_true.mp hit
    rcases List.mem_append.mp found with obj | idx
    · obtain ⟨o,hit,rfl⟩ := List.mem_map.mp obj
      obtain ⟨inState,matched⟩ := List.mem_filter.mp hit
      obtain ⟨kind,named⟩ := Bool.and_eq_true_iff.mp matched
      exact a.excludes ((eq_of_beq named) ▸ complete o inState kind
        (List.mem_map.mpr ⟨ns,mem,(eq_of_beq eq).symm⟩))
    · obtain ⟨i,hit,rfl⟩ := List.mem_map.mp idx
      obtain ⟨inReg,named⟩ := List.mem_filter.mp hit
      have same : i.schema = ns := Option.some.inj (eq_of_beq eq)
      exact a.excludes ((eq_of_beq named) ▸ indices i inReg (same.symm ▸ mem))
  unfold path PrivilegeTarget.path ClosedAlter.path List.singleton ids indexes at miss
  simp only [Indexes.lookup,guard,miss]
  repeat' first | rfl | split

private theorem noPlan {s phase cmd t} (need : t ∈ cmd.targets)
    (miss : PrivilegeContract.resolve s .table t.relation = none) :
    ¬ Nonempty (Certificate (some s) phase cmd) := by
  rintro ⟨cert⟩
  have selection := cert.selected
  generalize cert.work = w at selection
  cases selection with
  | entire empty => simp [empty] at need
  | listed _ _ found =>
    have all : ∀ (xs : List MaintenanceTarget) ys, xs.mapM (resolve s) = some ys →
        ∀ x ∈ xs, (resolve s x).isSome = true := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        intro ys h
        cases e : resolve s x <;> simp [List.mapM_cons,e] at h
        cases tail : xs.mapM (resolve s) <;> simp [tail] at h
        intro z mem
        rcases List.mem_cons.mp mem with rfl | rest
        · simp [e]
        exact ih _ tail z rest
    have ok := all _ _ found t need
    simp [resolve,miss] at ok

structure Missing (source : String) (cmd : Maintenance) where
  target : MaintenanceTarget
  member : target ∈ cmd.targets
  lookup : ClosedAlter.Lookup source target.relation.name
  impossible : ∀ s phase, Covers lookup.tables s target.relation →
    ∀ other, target ∈ other.targets → ¬ Nonempty (Certificate (some s) phase other)
  noSkip : ∀ s a phase, Covers lookup.tables s target.relation →
    ∀ other, target ∈ other.targets → ¬ Nonempty (Targets.Certificate s a phase other)

structure IndexMissing (source : String) (cmd : IndexMaintenance) where
  relation : ConstraintRef
  required : Indexes.requiredRelation? cmd = some relation
  lookup : ClosedAlter.Lookup source relation.name
  impossible : ∀ s reg phase, Covers lookup.tables s relation → CoversIndexes lookup.tables s reg relation →
    ∀ other, Indexes.requiredRelation? other = some relation →
      ¬ Nonempty (Indexes.Certificate (some s) (some reg) phase other)

def absent? (source : String) (cmd : Maintenance) : Option (Missing source cmd) := do
  cmd.targets.attach.findSome? fun ⟨t,mem⟩ => do
    guard t.relation.database.isNone
    let hit ← ClosedAlter.lookup? source t.relation.schema t.relation.name
    return ⟨t,mem,hit,fun _ _ complete _ need => noPlan need (PrivilegeTarget.noRelation (.inl rfl) hit.absent complete),by
      rintro s a phase complete other need ⟨c⟩
      exact Targets.lookupRequired c t need (PrivilegeTarget.noRelation (.inl rfl) hit.absent complete)⟩

def indexAbsent? (source : String) (cmd : IndexMaintenance) : Option (IndexMissing source cmd) := do
  let ⟨ref,e⟩ ← (Indexes.requiredRelation? cmd).attach
  guard ref.database.isNone
  let hit ← ClosedAlter.lookup? source ref.schema ref.name
  return ⟨ref,e,hit,by
    rintro s reg phase complete indices other required ⟨c⟩
    exact Indexes.lookupRequired c required (noIndexTarget hit.absent complete indices)⟩

/-- Placement policy may change the first error. Even with arbitrary
options, a rebuild still needs the relation. Keep structural exclusions
and malformed option checks ahead of this lookup. -/
def indexFailure? (source : String) (cmd : IndexMaintenance) : Option (IndexMissing source cmd × Json) := do
  guard (Indexes.conflict cmd).isNone
  let miss ← indexAbsent? source cmd
  if let some request := Indexes.Prerequisites.report? cmd then
    return (miss, request)
  let .reindex opts target := cmd | none
  let rest := opts.filter (·.name != "tablespace")
  guard (rest.length < opts.length)
  let request ← Indexes.Prerequisites.report? (.reindex rest target)
  return (miss, request.setObjVal! "command" (toJson cmd))

def conditions := [
  "The supplied standalone tables, named key indexes and PostgreSQL 16.15 stock relations cover every relation spelling in the requested schema or effective search path. This includes temporary names, inherited relations and all pg_class kinds.",
  "Names remain stable during lookup. A warning about ownership can skip work on a resolved target. An absent target cannot be skipped in this way. Options, access rights and earlier targets can change the first error."]

def report (ref : ConstraintRef) (request : Json) (code : String) : Json :=
  let fields : List (String × Json) := [
    ("resolution",toJson "closed-relations"),("status",toJson "invalid"),("stage",toJson "catalog-check"),
    ("obstruction",toJson code),("obligations",Json.arr #[]),("conditions",toJson conditions),
    ("missingRelation",toJson (ref.schema.toList ++ [ref.name]))]
  fields.foldl (fun obj p => obj.setObjVal! p.1 p.2) request

end SQLean.MaintenanceContract.TargetLookup
