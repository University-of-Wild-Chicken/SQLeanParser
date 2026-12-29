import SQLean.ClosedAlter.Checker
import SQLean.ForeignTableContract.Prerequisites
import SQLean.AlterObjectContract.Prerequisites

/-! A closed relation inventory can settle dependencies without supplying
the whole object or foreign-server catalog. The two IF EXISTS forms have
different effects. A missing ALTER source can skip a move. A guarded
foreign table can skip parent lookup only if the destination exists. -/
namespace SQLean.SchemaRelationTargets
open Advanced SelectContract
open Lean (Json toJson)

def conditions := [
  "Standalone PostgreSQL 16.15. The supplied tables, named key indexes and stock relations cover the requested schema or the effective search path, including temporary relations, foreign tables, views, sequences, partitions and indexes. For a guarded creation they also cover the creation namespace.",
  "Resolution is stable without event triggers, concurrent changes or hooks. Schema, server, extension and privilege checks may determine the first SQLSTATE."]

private def result (base : Json) (code : String) (missing : Option (List Name))
    (skip : Bool := false) : Json :=
  let fields : List (String × Json) := [
    ("status",toJson (if skip then "valid" else "invalid")),
    ("resolution",toJson (if missing.isSome then "closed-relations" else "foreign-definition")),
    ("obstruction",if skip then Json.null else toJson code),("obligations",.arr #[]),
    ("conditions",toJson conditions)] ++ missing.toList.map (fun path => ("missingRelation",toJson path))
  fields.foldl (fun j pair => j.setObjVal! pair.1 pair.2) base

namespace Alter
open AlterObjectContract

def name? : AlterIdentity → Option Name
  | .relation _ t _ => some t.name
  | .trigger _ t => some t.name
  | .routine .. => none

def Covers (tables : Catalog) (s : State) (ref : AlterIdentity) :=
  ∀ o ∈ s.objects, o.kind.className = "pg_class" →
    o.schema ∈ ClosedAlter.path (namespaceOf ref) s.searchPath →
    ClosedAlter.Represented tables InitialCatalog.relationNames o.name

private theorem empty (target : name? ref = some n)
    (a : ClosedAlter.Absent tables InitialCatalog.relationNames n)
    (complete : Covers tables s ref) : visibleCandidates s ref = [] := by
  have rows : (ClosedAlter.path (namespaceOf ref) s.searchPath).flatMap (fun ns =>
      s.objects.filter (fun o => o.schema == ns && o.name == n && o.kind.className == "pg_class")) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro o mem
    obtain ⟨ns,path,selected⟩ := List.mem_flatMap.mp mem
    obtain ⟨found,hit⟩ := List.mem_filter.mp selected
    simp only [Bool.and_eq_true,beq_iff_eq] at hit
    exact a.excludes (hit.1.2 ▸ complete o found hit.2 (hit.1.1.symm ▸ path))
  unfold ClosedAlter.path List.singleton at rows
  cases ref <;> simp only [name?,Option.some.injEq] at target
  · subst n; simp [visibleCandidates,candidates,rows]
  · contradiction
  · subst n; simp [visibleCandidates,candidates,rows]

theorem excludes (target : name? cmd.target = some n)
    (a : ClosedAlter.Absent tables InitialCatalog.relationNames n)
    (complete : Covers tables s cmd.target) (required : skipOK cmd = false) :
    ¬ Nonempty (Certificate (some s) cmd) := by
  rintro ⟨c⟩
  have miss := empty target a complete
  rw [Option.some.inj c.supplied] at miss
  rcases Prerequisites.uniqueOrSkipped c.step with ⟨_,lookup,_⟩|⟨skip,_⟩
  · rw [miss] at lookup; contradiction
  · rw [required] at skip; contradiction

/-- An unqualified skip has no database or schema access precondition.
The complete original inventory itself witnesses the successor. -/
theorem skipped (target : name? cmd.target = some n)
    (a : ClosedAlter.Absent tables InitialCatalog.relationNames n)
    (complete : Covers tables s cmd.target) (valid : legal s = true)
    (allowed : skipOK cmd = true) (form : permittedForm cmd = true)
    (db : databaseOf cmd.target = none) (ns : namespaceOf cmd.target = none) :
    ∃ cert : Certificate (some s) cmd, cert.after = s := by
  have signature : signatureOK cmd.target = true := by
    cases h : cmd.target <;> simp [h,name?] at target <;> rfl
  exact ⟨⟨s,rfl,valid,form,signature,by simp [locationOK,db,ns],
    s,.skip allowed (empty target a complete),valid⟩,rfl⟩

structure Decision (source : String) (cmd : AlterObject) where
  name : Name
  target : name? cmd.target = some name
  lookup : ClosedAlter.Lookup source name
  proof : ∀ s, Covers lookup.tables s cmd.target →
    if skipOK cmd then legal s = true → ∃ c : Certificate (some s) cmd, c.after = s
    else ¬ Nonempty (Certificate (some s) cmd)

def check? (source : String) (cmd : AlterObject) : Option (Decision source cmd) := do
  let ⟨n,target⟩ ← (name? cmd.target).attach
  let l ← ClosedAlter.lookup? source (namespaceOf cmd.target) n
  if skip : skipOK cmd then
    if ok : permittedForm cmd = true ∧ databaseOf cmd.target = none ∧ namespaceOf cmd.target = none then
      return ⟨n,target,l,by
        intro s complete
        rw [ite_eq_left skip]
        exact fun legal => skipped target l.absent complete legal skip ok.1 ok.2.1 ok.2.2⟩
    none
  else
    return ⟨n,target,l,by
      intro s complete
      rw [ite_eq_right skip]
      exact excludes target l.absent complete (Bool.eq_false_iff.mpr skip)⟩

def code := "alter_object.missing_relation"

def Decision.json {source cmd} (d : Decision source cmd) : Json :=
  result (Prerequisites.report cmd) code
    (some ((databaseOf cmd.target).toList ++ (namespaceOf cmd.target).toList ++ [d.name])) (skipOK cmd)

end Alter

namespace Foreign
open ForeignTableContract Dependencies

/-- Only lookup paths reached by this definition must be covered. -/
def Covers (source : String) (s : State) (ref : ForeignRelationName) (creating : Bool) :=
  ∀ ts, (Advanced.decodeCatalogJson source).toOption = some ts →
    ∀ ns n, (ns,n) ∈ s.names.relations →
      ((ref.path = [n] ∧ ns ∈ (if creating then [s.names.creationSchema] else s.names.searchPath)) ∨
        ref.path = [ns,n]) → ClosedAlter.Represented ts InitialCatalog.relationNames n

def Complete (source : String) (s : State) (w : ForeignTableDefinition) :=
  (w.guarded = true → Covers source s w.target true) ∧
    ∀ p ∈ parents w, Covers source s p false

structure Absent (source : String) (ref : ForeignRelationName) where
  name : Name
  lookup : ClosedAlter.Lookup source name
  proof : ∀ s creating, Covers source s ref creating → ¬ Present s ref creating

def absent? (source : String) (ref : ForeignRelationName) : Option (Absent source ref) := do
  match path : ref.path with
  | [n] =>
    let l ← ClosedAlter.lookup? source none n
    return ⟨n,l,by
      intro s creating covered bound
      unfold Present at bound
      rw [path] at bound
      obtain ⟨ns,onPath,mem⟩ := bound
      exact l.absent.excludes (covered _ l.decoded ns n mem (.inl ⟨path,onPath⟩))⟩
  | [ns,n] =>
    let l ← ClosedAlter.lookup? source (some ns) n
    return ⟨n,l,by
      intro s creating covered bound
      unfold Present at bound
      rw [path] at bound
      exact l.absent.excludes (covered _ l.decoded ns n bound (.inr path))⟩
  | _ => none

structure Decision (source : String) (cmd : Cmd) where
  definition : ForeignTableDefinition
  written : writtenDefinition cmd = some definition
  missing : Option (List Name)
  proof : ∀ state s, Complete source s definition → ¬ Nonempty (Certificate state (some s) cmd)

private def fresh? (source : String) (w : ForeignTableDefinition) :
    Option (PLift (∀ s, Complete source s w → w.guarded = true → ¬ Present s w.target true)) := do
  if g : w.guarded then
    let a ← absent? source w.target
    return ⟨fun s covered _ => a.proof s true (covered.1 g)⟩
  else return ⟨fun _ _ h => False.elim (g h)⟩

def check? (source : String) (cmd : Cmd) : Option (Decision source cmd) := do
  let ⟨w,written⟩ ← (writtenDefinition cmd).attach
  let ⟨fresh⟩ ← fresh? source w
  if bad : forbidden w then
    return ⟨w,written,none,fun _ s complete => excludes written (fresh s complete) (.inl bad)⟩
  (parents w).attach.findSome? fun item => do
    let ⟨p,mem⟩ := item
    let miss ← absent? source p
    return ⟨w,written,some p.path,fun _ s complete =>
      excludes written (fresh s complete) (.inr ⟨p,mem,miss.proof s false (complete.2 p mem)⟩)⟩

def Decision.code {source cmd} (d : Decision source cmd) :=
  if d.missing.isSome then "foreign_table.missing_parent" else "foreign_table.definition"

def Decision.json {source cmd} (d : Decision source cmd) (base : Inspection source cmd) : Json :=
  result base.json d.code d.missing

end Foreign
end SQLean.SchemaRelationTargets
