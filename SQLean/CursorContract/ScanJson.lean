import SQLean.CursorContract.Scan
import SQLean.CursorContract.Portals
import SQLean.CursorContract.OpeningJson

namespace SQLean.CursorContract.Scan
open Advanced SelectContract
open Lean (Json toJson)

/-- Check one concrete, scrollable VALUES declaration as an existence
witness. It never becomes the caller's input, descriptor or cursor state. -/
private def witness? (p : Profile) (tabs : Catalog) (params : SelectContract.ParameterEnv)
    (fuel : Nat) (n : Name) (a : Action) : Option (Plan p tabs params (a.command n)) := do
  guard params.isEmpty
  let decl : CursorDeclaration := ⟨n,[.scroll],none,{body := .values [[.literal (.int 1)]]},none⟩
  let .ok opened := CursorContract.check p tabs [] (some ⟨.active,false,[]⟩) (.declare decl) fuel | none
  let .ok cert := CursorContract.check p tabs params (some opened.after) (a.command n) fuel | none
  return ⟨n,a,rfl,opened.after,⟨cert⟩⟩

def check? (p : Profile) (tabs : Catalog) (params : SelectContract.ParameterEnv)
    (fuel : Nat) : (cmd : CursorCommand) → Option (Plan p tabs params cmd)
  | .fetch move d n => witness? p tabs params fuel n (.scan move d)
  | .close (some n) => witness? p tabs params fuel n .close
  | _ => none

def profileName := "sqlean-pg16-named-cursor-v0.1"

def conditions := [
  "One live PostgreSQL 16.15 session with a complete registry of ready named SQL cursors. The named portal must exist with a checked declaration and stable descriptor.",
  "A scan must be forward at the supplied position or the portal must be scrollable. Both registry states must validate. FETCH returns the bound descriptor. Execution, row values and fetched counts are external."]

private def direction : CursorDirection → String × Option Int
  | .forward count => ("forward",count)
  | .backward count => ("backward",count)
  | .absolute n => ("absolute",some n)
  | .relative n => ("relative",some n)

def Plan.fetch (plan : Plan p tabs params cmd) : Bool :=
  plan.action matches .scan false _

def Plan.json (plan : Plan p tabs params cmd) : Json :=
  let operation : List (String × Json) := match plan.action with
    | .close => [("command","close"),("whenBound","remove")]
    | .scan move d =>
      let (kind,count) := direction d
      [("command",toJson (if move then "move" else "fetch")),("whenBound","advance"),
       ("direction",toJson kind),("count",toJson count),("requiresScanPermission",toJson true)]
  Json.mkObj ([("kind",toJson "conditional-named-cursor"),("name",toJson plan.name),
    ("whenAbsent","excluded"),("descriptor",toJson (if plan.fetch then "bound-portal" else "none")),
    ("otherPortals","preserve-order-and-revalidate")] ++ operation)

/-- Complete states and portal inventories retain their earlier evidence.
With neither supplied, DECLARE proves a conditional opening, while a
named scan or close requires an existing binding. -/
def Evidence (p : Profile) (tabs : Catalog) (params : SelectContract.ParameterEnv)
    (state : Option State) (inventory : Option Portals.Inventory) (cmd : CursorCommand) : Type :=
  match state,inventory,cmd with
  | none,none,.declare d => Opening.Plan p tabs params d
  | none,none,.fetch move d n => Plan p tabs params (.fetch move d n)
  | none,none,.close (some n) => Plan p tabs params (.close (some n))
  | s,i,c => Portals.Evidence p tabs params s i c

def check (p : Profile) (tabs : Catalog) (params : SelectContract.ParameterEnv)
    (state : Option State) (inventory : Option Portals.Inventory) (cmd : CursorCommand) (fuel : Nat)
    (allowOpening := true) :
    Except Failure (Evidence p tabs params state inventory cmd) :=
  if fuel == 0 then .error exhausted else
  let effect := fun c => match check? p tabs params fuel c with
    | some plan => Except.ok plan
    | none => Except.error (unsupported "cursor_environment" "Supply the named cursor declaration and position")
  match state,inventory,cmd with
  | none,none,.fetch move d n => effect (.fetch move d n)
  | none,none,.close (some n) => effect (.close (some n))
  | some s,i,c => Portals.check p tabs params (some s) i c fuel
  | none,some i,c => Portals.check p tabs params none (some i) c fuel
  | none,none,.declare d =>
    match if allowOpening then Opening.plan? p tabs params fuel d else none with
    | some plan => .ok plan
    | none => .error (unsupported "cursor_environment" "Supply a cursor registry for this command")
  | none,none,.close none => Portals.check p tabs params none none (.close none) fuel

end SQLean.CursorContract.Scan
