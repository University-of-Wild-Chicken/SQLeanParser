import SQLean.ObjectDropContract.Checker
import SQLean.CatalogObjectContract.Checker

/-! Resolve the prefix of a DROP using a closed owner, rename or address inventory.
No pg_depend component is inferred from the absence of a dependency list. -/
namespace SQLean.ObjectDropContract.Lookup
open Advanced
open Lean (Json)

inductive Decision where
  | refused (code : String)
  | skipped (targets : List (Option RoutineDropContract.Address))
  deriving Repr

/-- A closed object ledger takes precedence over the empty table list for
single table and view drops as well as lists. Reject competing inventories
in the projection even when each one is separately legal. -/
def requested (source : String) : Bool := Id.run do
  let some doc := (Json.parse source).toOption | return false
  let some fields := doc.getObj?.toOption | return false
  let ledgers := ["objectOwners","renameState","catalogObjects"]
  return (doc.getObjVal? "tables").toOption == some (.arr #[]) &&
    ledgers.any fields.contains && fields.toList.all fun (k,v) =>
      k == "tables" || ledgers.contains k || (k == "rawModeVariables" && v == Json.arr #[])

/-- A namespace owner can remove many contained objects. Without a
namespace row, a negative object-owner check alone cannot prove 42501.
All role flags and grant inheritance come from the supplied inventory. -/
def authority (s : ObjectOwnerContract.State) : Bool :=
  s.roles.any (fun r => r.name == s.actor && r.superuser) ||
  s.objects.all fun o => o.schema.all fun n =>
    ObjectOwnerContract.closed s "pg_namespace" n &&
    s.objects.any fun ns => ns.catalog == "pg_namespace" && ns.name == n

theorem namespace_witness {s : ObjectOwnerContract.State} (ok : authority s = true)
    (ordinary : s.roles.any (fun r => r.name == s.actor && r.superuser) = false)
    (mem : o ∈ s.objects) (scope : o.schema = some n) :
    ObjectOwnerContract.closed s "pg_namespace" n = true ∧
    ∃ ns ∈ s.objects, ns.catalog = "pg_namespace" ∧ ns.name = n := by
  simp only [authority,ordinary,Bool.false_or,List.all_eq_true] at ok
  simpa [scope,List.any_eq_true] using ok o mem

/-- Check that both explicit lookup inventories close the same keys.
A description or extension membership never supplies a dependency graph. -/
private def registry? (source : String) : Option (RenameContract.State × Bool) := do
  let owners ← (ObjectOwnerContract.decode source).toOption
  let rename ← (RenameContract.decode source).toOption
  let catalog ← (CatalogObjectContract.decode source).toOption
  match owners,rename,catalog with
  | some s,none,none => return (⟨s,[],[],[]⟩,false)
  | none,some s,none => return (s,true)
  | none,none,some c =>
    guard (CatalogObjectContract.legal c)
    let keys ← c.inventory.owners.closedNames?
    guard (c.closedNames.all keys.contains && keys.all c.closedNames.contains)
    return (c.inventory,true)
  | _,_,_ => none

/-- When member facts are unavailable, the parent can still be absent.
A visible parent must not be mistaken for an absent trigger or rule. -/
private def inventory? (source : String) : Option State := do
  guard (requested source)
  let (names,members) ← registry? source
  let closed ← names.owners.closedNames?
  guard (authority names.owners)
  guard (names.owners.searchPath.all (fun ns => !ns.startsWith "pg_temp_" && ns != "pg_temp"))
  let keys := if members then closed else closed.filter fun row =>
    !["pg_trigger","pg_policy","pg_rewrite"].contains row.1
  return {graph := {names, columns := [], temporarySchema := none, additional := [],
                    dependencies := [], closed := [], pinned := []}, closedNames := keys}

private theorem registered_authority {source s} (h : inventory? source = some s) :
    authority s.graph.names.owners = true := by
  simp only [inventory?, bind, guard, pure, Option.bind_eq_some_iff] at h
  rcases h with ⟨_,_,names,_,_,_,_,auth,_,_,eq⟩
  cases eq
  split at auth
  · assumption
  · contradiction

inductive Judgment (facts : State) (cmd : ObjectRemoval) : Decision → Prop where
  | refused (failed : lookupTargets (nameSlice facts cmd) cmd = .error (.sql code)) :
      Judgment facts cmd (.refused code)
  | skipped (found : lookupTargets (nameSlice facts cmd) cmd = .ok targets)
      (absent : targets.reduceOption.isEmpty = true) (clear : arrayRoot cmd = false) :
      Judgment facts cmd (.skipped targets)

structure Checked (source : String) (cmd : ObjectRemoval) where
  facts : State
  supplied : inventory? source = some facts
  consistent : legal facts = true
  ordinary : concurrent? cmd = none
  result : Decision
  checked : Judgment facts cmd result

theorem Checked.authorizedInventory {source cmd} (c : Checked source cmd) :
    ObjectDropContract.Lookup.authority c.facts.graph.names.owners = true :=
  registered_authority c.supplied

/-- Every graph extension with this name projection has the same first
SQL error or the same unchanged successor, including under CASCADE. -/
theorem Checked.agrees {source cmd} (c : Checked source cmd) {s : State}
    (same : nameSlice s cmd = nameSlice c.facts cmd) :
    transition s cmd = match c.result with
      | .refused code => .error (.sql code)
      | .skipped targets => .ok ⟨s,targets,[]⟩ := by
  rcases c with ⟨_,_,_,ordinary,_,h⟩
  cases h with
  | refused failed => exact lookup_refusal ordinary same failed
  | skipped found absent clear => exact lookup_skipped ordinary same found absent clear

theorem Checked.excludes {source cmd} (c : Checked source cmd) {s : State}
    (same : nameSlice s cmd = nameSlice c.facts cmd) (bad : c.result = .refused code) :
    ¬ Nonempty (Certificate (some s) cmd) := by
  have h := c.agrees same
  rw [bad] at h
  exact noCertificate h

theorem Checked.certificate {source cmd} (c : Checked source cmd) {s : State}
    (same : nameSlice s cmd = nameSlice c.facts cmd) (ok : c.result = .skipped targets)
    (valid : legal s = true) : Nonempty (Certificate (some s) cmd) := by
  have h := c.agrees same
  rw [ok] at h
  exact ⟨⟨s,rfl,valid,⟨s,targets,[]⟩,h,valid⟩⟩

def inspect? (source : String) (cmd : ObjectRemoval) : Option (Checked source cmd) := do
  let ⟨s,supplied⟩ ← (inventory? source).attach
  if consistent : legal s then
    if ordinary : concurrent? cmd = none then
      match h : lookupTargets (nameSlice s cmd) cmd with
      | .error (.sql _code) => return ⟨s,supplied,consistent,ordinary,_,.refused h⟩
      | .error .outside => none
      | .ok targets =>
        if absent : targets.reduceOption.isEmpty then
          if clear : arrayRoot cmd = false then
            return ⟨s,supplied,consistent,ordinary,_,.skipped h absent clear⟩
          else none
        else none
    else none
  else none

def conditions := [
  "PostgreSQL 16.15 with no temporary schemas or concurrent DDL. Closed names, kinds, identities, schema ownership, visibility and inherited role privileges describe the current database.",
  "Only name resolution, protected system types or routines and guarded misses. No dependency or deletion inventory is supplied or inferred."]

end SQLean.ObjectDropContract.Lookup

namespace SQLean.RoutineDropContract.Lookup
open Advanced

inductive Decision where
  | refused (code : String)
  | skipped (targets : List (Option Nat))
  deriving Repr

inductive Judgment (facts : State) (cmd : RoutineRemoval) : Decision → Prop where
  | refused (failed : lookupTargets (nameSlice facts cmd) cmd = .error (.sql code)) :
      Judgment facts cmd (.refused code)
  | skipped (found : lookupTargets (nameSlice facts cmd) cmd = .ok targets)
      (absent : targets.reduceOption.isEmpty = true) :
      Judgment facts cmd (.skipped targets)

structure Checked (source : String) (cmd : RoutineRemoval) where
  facts : ObjectDropContract.State
  supplied : ObjectDropContract.Lookup.inventory? source = some facts
  consistent : legal facts.graph = true
  independent : needsColumns cmd = false
  result : Decision
  checked : Judgment facts.graph cmd result

theorem Checked.authorizedInventory {source cmd} (c : Checked source cmd) :
    ObjectDropContract.Lookup.authority c.facts.graph.names.owners = true :=
  ObjectDropContract.Lookup.registered_authority c.supplied

theorem Checked.agrees {source cmd} (c : Checked source cmd) {s : State}
    (same : nameSlice s cmd = nameSlice c.facts.graph cmd) :
    transition s cmd = match c.result with
      | .refused code => .error (.sql code)
      | .skipped targets => .ok ⟨s,targets,[]⟩ := by
  rcases c with ⟨_,_,_,_,_,h⟩
  cases h with
  | refused failed => exact lookup_refusal same failed
  | skipped found absent => exact lookup_skipped same found absent

theorem Checked.excludes {source cmd} (c : Checked source cmd) {s : State}
    (same : nameSlice s cmd = nameSlice c.facts.graph cmd) (bad : c.result = .refused code) :
    ¬ Nonempty (Certificate s cmd) := by
  have h := c.agrees same
  rw [bad] at h
  exact noCertificate h

theorem Checked.certificate {source cmd} (c : Checked source cmd) {s : State}
    (same : nameSlice s cmd = nameSlice c.facts.graph cmd) (ok : c.result = .skipped targets)
    (valid : legal s = true) : Nonempty (Certificate s cmd) := by
  have h := c.agrees same
  rw [ok] at h
  exact ⟨⟨⟨s,targets,[]⟩,valid,h,valid⟩⟩

def inspect? (source : String) (cmd : RoutineRemoval) : Option (Checked source cmd) := do
  let ⟨s,supplied⟩ ← (ObjectDropContract.Lookup.inventory? source).attach
  if consistent : legal s.graph then
    if independent : needsColumns cmd = false then
      match h : lookupTargets (nameSlice s.graph cmd) cmd with
      | .error (.sql _code) => return ⟨s,supplied,consistent,independent,_,.refused h⟩
      | .error .outside => none
      | .ok targets =>
        if absent : targets.reduceOption.isEmpty then
          return ⟨s,supplied,consistent,independent,_,.skipped h absent⟩
        else none
    else none
  else none

end SQLean.RoutineDropContract.Lookup
