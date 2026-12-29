import SQLean.ClosedDrop.Spec
import SQLean.ClosedAlter.Checker
import SQLean.ObjectDropContract.Checker

namespace SQLean.ClosedDrop
open Advanced ObjectDropContract
open Lean (Json toJson)

def conditions := [
  "The supplied standalone tables, named key indexes and stock relations cover all possible pg_class names on the effective search path and in the requested schemas. This includes temporary objects and every relation kind.",
  "The command runs at top level in writable autocommit mode, with no event triggers or concurrent catalog changes. A missing required relation rules out deletion without choosing the first error."]

private structure Miss (source : String) (path : List Name) where
  schema : Option Name
  name : Name
  exactPath : path = schema.toList ++ [name]
  lookup : ClosedAlter.Lookup source name

private def miss? (source : String) (path : List Name) : Option (Miss source path) := do
  match h : path with
  | [name] => return ⟨none,name,h,← ClosedAlter.lookup? source none name⟩
  | [schema,name] => return ⟨some schema,name,h,← ClosedAlter.lookup? source (some schema) name⟩
  | _ => none

private def plainMiss (source : String) (path : List Name) :=
  path.length == 1 && (miss? source path).isSome

structure Checked (source : String) (cmd : ObjectRemoval) where
  name : Name
  lookup : ClosedAlter.Lookup source name
  witness : List Name
  member : witness ∈ relationPaths cmd
  missing : witness.getLast? = some name
  valid : Judgment lookup.tables InitialCatalog.relationNames cmd

/-- One absent root suffices to refute a required deletion. Guarded
lists need an absence proof at every position, including duplicates. -/
def inspect? (source : String) (cmd : ObjectRemoval) : Option (Checked source cmd) := do
  if ordinary : modeConflict cmd = false then
    let ⟨p,found⟩ ← ((relationPaths cmd).find? (fun p => (miss? source p).isSome)).attach
    let m ← miss? source p
    have member := List.mem_of_find?_eq_some found
    have finalName : p.getLast? = some m.name := by simp [m.exactPath]
    if guarded : cmd.ifExists then
      if all : (relationPaths cmd).all (plainMiss source) then
        return ⟨m.name,m.lookup,p,member,finalName,.skipped guarded ordinary
          (by intro empty; simp [empty] at member) (by
            intro path mem
            have present := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all path mem)
            obtain ⟨u,_⟩ := Option.isSome_iff_exists.mp present.2
            have plain : u.schema = none := by
              have width := present.1
              rw [u.exactPath] at width
              cases value : u.schema <;> simp [value] at width ⊢
            have same := Option.some.inj (u.lookup.decoded.symm.trans m.lookup.decoded)
            exact ⟨u.name,u.exactPath.trans (by rw [plain]; rfl), same ▸ u.lookup.absent⟩)⟩
      none
    else
      return ⟨m.name,m.lookup,p,member,finalName,.refused (by simpa using guarded)
        m.schema m.name (m.exactPath ▸ member) m.lookup.absent⟩
  else none

def Checked.json (r : Checked source cmd) : Json :=
  let fields : List (String × Json) := [
    ("resolution",toJson "closed-relations"), ("obligations",Json.arr #[]),
    ("status",toJson (if cmd.ifExists then "valid" else "invalid")),
    ("conditions",toJson conditions), ("relationPaths",toJson (relationPaths cmd)),
    ("absentPaths",toJson (if cmd.ifExists then relationPaths cmd else [r.witness]))]
  fields.foldl (fun o f => o.setObjVal! f.1 f.2) (requirements cmd)

def qualifiedConditions := [
  "The supplied standalone tables, named key indexes and stock relations cover every pg_class name on the effective search path and in every requested schema, including temporary names.",
  "Explicit schema inventories are complete. Each referenced schema must be absent or grant USAGE to the actor. A present schema without USAGE gives 42501 even under IF EXISTS.",
  "Names and grants are stable during a writable command with no intervening hooks or event triggers."]

structure QualifiedCheck (source : String) (cmd : ObjectRemoval) where
  name : Name
  lookup : ClosedAlter.Lookup source name
  proof : Qualified lookup.tables InitialCatalog.relationNames cmd

/-- For a guarded list with at least one schema qualifier, certify a
conditional no-op only if every relation name is provably absent. -/
def qualified? (source : String) (cmd : ObjectRemoval) : Option (QualifiedCheck source cmd) := do
  if guarded : cmd.ifExists then
    if simple : concurrent? cmd = none then
      let ⟨p,found⟩ ← ((relationPaths cmd).find? (fun p => p.length == 2)).attach
      let m ← miss? source p
      have mem := List.mem_of_find?_eq_some found
      have qualified : ∃ k n, [k,n] ∈ relationPaths cmd := by
        have width := List.find?_some found
        rw [m.exactPath] at width mem
        cases ns : m.schema with
        | none => simp [ns] at width
        | some k => exact ⟨k,m.name,by simpa [ns] using mem⟩
      if all : (relationPaths cmd).all (fun p => (miss? source p).isSome) then
        return ⟨m.name,m.lookup,guarded,simple,qualified,by
          intro path member
          obtain ⟨u,_⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all path member)
          have same := Option.some.inj (u.lookup.decoded.symm.trans m.lookup.decoded)
          exact ⟨u.schema,u.name,u.exactPath,same ▸ u.lookup.absent⟩⟩
  none

def QualifiedCheck.json (_r : QualifiedCheck source cmd) : Json :=
  let fields : List (String × Json) := [
    ("resolution",toJson "qualified-relations"), ("relationPaths",toJson (relationPaths cmd)),
    ("absentPaths",toJson (relationPaths cmd)), ("conditions",toJson qualifiedConditions)]
  fields.foldl (fun o f => o.setObjVal! f.1 f.2) (requirements cmd)

def QualifiedCheck.effect (_r : QualifiedCheck source cmd) : Json :=
  Json.mkObj [
    ("kind","conditional-relation-skip"),
    ("schemas",toJson ((relationPaths cmd).filterMap fun path =>
      match path with | [k,_] => some k | _ => none)),
    ("whenAbsentOrUsable","unchanged"),("whenDenied","42501")]

end SQLean.ClosedDrop
