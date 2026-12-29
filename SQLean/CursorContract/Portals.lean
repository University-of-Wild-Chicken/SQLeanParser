import SQLean.CursorContract.Requirements

/-! A client can read the live cursor names and scrollability from pg_cursors
without saving declaration SQL, row counts, descriptors or positions. -/
namespace SQLean.CursorContract.Portals
open Advanced SelectContract Requirements
open Lean (Json toJson)

structure Row where
  name : Name
  scrollable : Bool
  deriving Lean.ToJson, Lean.FromJson

structure Inventory where
  active : Bool
  readOnly : Bool
  cursors : List Row
  deriving Lean.ToJson, Lean.FromJson

def Inventory.valid (i : Inventory) : Bool :=
  (i.cursors.map (·.name)).Nodup && i.cursors.all (fun r => nameValid r.name)

def Inventory.named (i : Inventory) (name : Name) :=
  ((i.cursors.filter (·.name == name)).map (fun r => some r.scrollable))

structure Agrees (i : Inventory) (s : State) : Prop where
  phase : s.transaction = if i.active then .active else .idle
  readOnly : s.readOnly = i.readOnly
  names : ∀ n, (named s n).map (·.scrollable) = i.named n

theorem Agrees.bound (a : Agrees i s) (one : i.named n = [some scroll]) :
    ∃ e, named s n = [e] ∧ e.scrollable = some scroll := by
  simpa [List.map_eq_singleton_iff] using (a.names n).trans one

theorem Agrees.vacant (a : Agrees i s) : named s n = [] ↔ i.named n = [] := by
  rw [← a.names n,List.map_eq_nil_iff]

/-- Every live session admits CLOSE ALL, with the transaction and read-only
bit preserved and no cursors remaining. This also proves validity of the
successor without requiring a saved declaration for any of the cursors. -/
def closeAll (before : StateValid p c s) (live : s.transaction ≠ .failed) :
    Certificate p c params (some s) (.close none) :=
  ⟨s,rfl,closed s none,[],live,before,.closeAll,⟨by simp [closed],by simp [closed]⟩⟩

theorem closeAll_exact (before : StateValid p c s) (live : s.transaction ≠ .failed) :
    (closeAll (params := params) before live).after = {s with cursors := []} := rfl

/-- A sign is decisive only when the scan direction is independent of
the current position. MOVE BACKWARD ALL can rewind an untouched portal. -/
def fixedScan (move : Bool) : CursorDirection → Option BackwardScan
  | .forward none => some .no
  | .backward none => if move then none else some .yes
  | .absolute n => if n < 0 then some .yes else none
  | .relative n | .forward (some n) =>
    if n > 0 then some .no else if n < 0 then some .yes else if move then some .no else none
  | .backward (some n) => some (if n < 0 || (n == 0 && move) then .no else .yes)

theorem fixedScan_exact (fixed : fixedScan move dir = some need) (e : Entry) :
    e.scan move dir = need := by
  cases dir with
  | absolute n =>
    simp only [fixedScan] at fixed
    split at fixed
    · rename_i neg
      have notPos : ¬n > 0 := by omega
      have nonzero : (n == 0) = false := by simp; omega
      cases fixed
      simp [Entry.scan,backwardScan,notPos,nonzero,neg]
    · contradiction
  | relative n =>
    simp only [fixedScan] at fixed
    simp only [Entry.scan,backwardScan]
    cases move <;> simp_all <;> grind
  | forward n | backward n =>
    cases n <;> cases move <;> simp_all [fixedScan,Entry.scan,backwardScan] <;> grind

inductive Decision (i : Inventory) (r : Requirement) where
  | accept (proof : ∀ s, Agrees i s → r.allows s)
  | reject (code : String) (proof : ∀ s, Agrees i s → ¬ r.allows s)

theorem acceptance (h : Exact p c params cmd r) (proof : ∀ s, Agrees i s → r.allows s)
    (a : Agrees i s) :
    ∃ after out, Transition p c params s cmd after out ∧ r.describes s after out :=
  h.realize s (proof s a)

theorem refusal (h : Exact p c params cmd r) (proof : ∀ s, Agrees i s → ¬ r.allows s)
    (a : Agrees i s) (after : State) (out : List OutputColumn) :
    ¬ Transition p c params s cmd after out :=
  fun step => proof s a (h.necessary s after out step)

def decide? (i : Inventory) : (r : Requirement) → Option (Decision i r)
  | .impossible code => some (.reject code (fun _ _ h => h))
  | .close none => some (.accept (fun _ _ => trivial))
  | .close (some n) =>
    match binding : i.named n with
    | [] => some (.reject "34000" (by
        rintro s a ⟨e,present⟩
        rw [a.vacant.mpr binding] at present
        contradiction))
    | [some _] => some (.accept (by
        intro s a
        obtain ⟨e,h,_⟩ := a.bound binding
        exact ⟨e,h⟩))
    | _ => none
  | .opening n hold safe _ => do
    if tx : i.active = true ∨ hold = true then
      if lock : i.readOnly = false ∨ safe = true then
        if fresh : i.named n = [] then
          return .accept (by
            intro s a
            exact ⟨a.vacant.mpr fresh,by simpa [a.phase] using tx,by rw [a.readOnly]; exact lock⟩)
        else
          return .reject "42P03" (by
            rintro s a ⟨yes,_⟩
            exact fresh (a.vacant.mp yes))
      none
    else
      return .reject "25P01" (by
        rintro s a ⟨_,session,_⟩
        apply tx
        simpa [a.phase] using session)
  | .scan n move dir => do
    match binding : i.named n with
    | [] => return .reject "34000" (by
        rintro s a ⟨e,present,_⟩
        rw [a.vacant.mpr binding] at present
        contradiction)
    | [some true] => return .accept (by
        intro s a
        obtain ⟨e,h,scroll⟩ := a.bound binding
        exact ⟨e,h,.inr scroll⟩)
    | [some false] =>
      match scan : fixedScan move dir with
      | some .no => return .accept (by
          intro s a
          obtain ⟨e,h,_⟩ := a.bound binding
          exact ⟨e,h,.inl (fixedScan_exact scan e)⟩)
      | some .yes => return .reject "55000" (by
          rintro s a ⟨e,h,can⟩
          have scroll := (a.names n).trans binding
          simp [h] at scroll
          simp [fixedScan_exact scan e,scroll] at can)
      | _ => none
    | _ => none


/-- Public evidence at each precision. A supplied complete state retains
its ordinary certificate. In the absence of both inputs the checker must
produce a full certificate for every well-formed live state. -/
structure Projected (p : Profile) (c : Catalog) (params : SelectContract.ParameterEnv)
    (i : Inventory) (cmd : CursorCommand) where
  valid : i.valid = true
  requirement : Requirement
  exactness : Exact p c params cmd requirement
  permits : ∀ s, Agrees i s → requirement.allows s

def Evidence (p : Profile) (c : Catalog) (params : SelectContract.ParameterEnv)
    (snapshot : Option State) (inventory : Option Inventory) (cmd : CursorCommand) : Type :=
  match snapshot,inventory with
  | some s,_ => Certificate p c params (some s) cmd
  | none,some i => Projected p c params i cmd
  | none,none => ∀ s, StateValid p c s → s.transaction ≠ .failed → Certificate p c params (some s) cmd

def check (p : Profile) (c : Catalog) (params : SelectContract.ParameterEnv)
    (snapshot : Option State) (inventory : Option Inventory) (cmd : CursorCommand) (fuel : Nat) :
    Except Failure (Evidence p c params snapshot inventory cmd) :=
  if fuel == 0 then .error exhausted else
  match snapshot,inventory with
  | some s,_ => CursorContract.check p c params (some s) cmd fuel
  | none,some i => do
    if valid : i.valid then
      let some contract := derive? p c params fuel cmd |
        throw (unsupported "cursor_definition" "The cursor definition needs further evidence")
      match decide? i contract.val with
      | some (.accept proof) => return ⟨valid,contract.val,contract.property,proof⟩
      | some (.reject code _) => throw (invalid ("postgresql." ++ code) "The portal inventory excludes this cursor operation")
      | none => throw (unsupported "cursor_environment" "Additional cursor facts are required")
    else throw (invalid "environment.cursorPortals" "Malformed or duplicate cursor registry")
  | none,none =>
    match cmd with
    | .close none => .ok fun _ h live => closeAll h live
    | _ => throw (unsupported "cursor_environment" "Supply a cursor registry for this command")

def input? (src : String) : Option (Option Json) := do
  let obj ← ((Json.parse src).bind Json.getObj?).toOption
  guard (obj.contains "tables" && obj.toList.all (fun (k,v) =>
    k == "tables" || k == "cursorPortals" || (k == "rawModeVariables" && v == Json.arr #[])))
  return obj.get? "cursorPortals"

def read? (data : Json) : Option Inventory := do
  let i : Inventory ← (Lean.fromJson? data).toOption
  guard (i.valid && toJson i == data)
  return i

def conditions := [
  "A live PostgreSQL 16.15 session outside restricted operations. When supplied, cursorPortals lists all ready named SQL cursors with their actual scrollability and transaction flags.",
  "A FETCH returns the descriptor of its named portal. The projection describes the operation without guessing a cursor position, execution result or missing query descriptor."]

end SQLean.CursorContract.Portals

