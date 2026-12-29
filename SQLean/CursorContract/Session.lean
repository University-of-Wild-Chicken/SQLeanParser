import SQLean.CursorContract.Portals
import SQLean.TransactionControl.Actions
import SQLean.TransactionControl.Json

/-! A registered session can settle the phase preconditions of a portal
command without supplying a list of live cursor names. A full cursor
snapshot has its own transaction state and is checked first. -/
namespace SQLean.CursorContract.Session
open Advanced SelectContract
open Lean (Json toJson)

private def convert : TransactionControlContract.Phase → Phase
  | .active => .active
  | .idle => .idle
  | .failed => .failed

def phase? (source : String) (catalog : Catalog) : Option Phase := do
  let obj ← ((Json.parse source).bind Json.getObj?).toOption
  guard (obj.contains "tables" && !obj.contains "cursorState" && !obj.contains "cursorPortals")
  if obj.contains "transactionControl" then
    guard (obj.toList.all fun (k,v) =>
      k == "tables" || k == "transactionControl" || (k == "rawModeVariables" && v == Json.arr #[]))
    let .ok (some s) := TransactionControlContract.decode source | none
    guard (TransactionControlContract.consistent catalog s)
    return convert s.transaction
  let f ← TransactionControlContract.Actions.read? source
  return convert (← f.phase)

inductive Action where
  | aborted
  | needsBlock
  | closeAll
  deriving BEq, DecidableEq, Repr

def Action.issue : Action → Option String
  | .aborted => some "25P02"
  | .needsBlock => some "25P01"
  | .closeAll => none

/-- Idle DECLARE is refuted only after validating the declaration.
An aborted transaction fails before analysis, including for CLOSE ALL. -/
inductive Derives (p : Profile) (c : Catalog) (params : SelectContract.ParameterEnv) :
    Phase → CursorCommand → Action → Prop where
  | failed : Derives p c params .failed cmd .aborted
  | idle (typed : DefinitionValid p c params d out) (plain : held d = false) :
      Derives p c params .idle (.declare d) .needsBlock
  | close (live : phase ≠ .failed) : Derives p c params phase (.close none) .closeAll

theorem Derives.excludes (h : Derives p c params s.transaction cmd action)
    (bad : action.issue = some code) : ¬ Nonempty (Certificate p c params (some s) cmd) := by
  rintro ⟨⟨before,given,after,columns,live,_,step,_⟩⟩
  cases given
  generalize eq : s.transaction = phase at h
  cases h with
  | failed => exact live eq
  | idle _ plain =>
    cases step with
    | declare _ _ block _ => simp [eq,plain] at block
  | close _ => cases bad

theorem Derives.complete (h : Derives p c params s.transaction cmd .closeAll)
    (before : StateValid p c s) : Nonempty (Certificate p c params (some s) cmd) := by
  generalize eq : s.transaction = phase at h
  cases h with
  | close live => exact ⟨Portals.closeAll before (by rw [eq]; exact live)⟩

structure Report (source : String) (p : Profile) (c : Catalog) (params : SelectContract.ParameterEnv)
    (cmd : CursorCommand) where
  phase : Phase
  read : phase? source c = some phase
  action : Action
  valid : Derives p c params phase cmd action

/-- An ordinary cursor needs a transaction block, but errors in the
declaration or the query can precede this test. -/
def needsBlock? (p : Profile) (c : Catalog) (params : SelectContract.ParameterEnv)
    (fuel : Nat) (cmd : CursorCommand) : Option (PLift (Derives p c params .idle cmd .needsBlock)) := do
  match eq : cmd with
  | .declare d =>
    if plain : held d = false then
      let .ok query := checkDefinition p c params d fuel | none
      return ⟨eq.symm ▸ Derives.idle query.property plain⟩
    none
  | _ => none

def inspect? (source : String) (p : Profile) (c : Catalog) (params : SelectContract.ParameterEnv)
    (cmd : CursorCommand) (fuel : Nat) : Option (Report source p c params cmd) := do
  match h : phase? source c with
  | none => none
  | some phase =>
    if failed : phase = .failed then
      return ⟨.failed,failed ▸ h,.aborted,.failed⟩
    else
      match eq : cmd with
      | .close none => return ⟨phase,h,.closeAll,eq.symm ▸ Derives.close failed⟩
      | _ =>
        if idle : phase = .idle then
          let proof ← needsBlock? p c params fuel cmd
          return ⟨.idle,idle ▸ h,.needsBlock,proof.down⟩
        none

def conditions := [
  "A single PostgreSQL 16.15 primary session with the registered transaction phase and a consistent named SQL cursor registry.",
  "The phase alone can refuse a command or prove that CLOSE ALL removes all cursors. No cursor names or query results are inferred."]

def Report.json (r : Report source p c params cmd) : Json :=
  let effect := match r.action with
    | .aborted => "aborted" | .needsBlock => "requires-transaction" | .closeAll => "close-all"
  Json.mkObj [("kind",toJson "cursor-transition"),("resolution",toJson "transaction-phase"),
    ("phase",toJson r.phase.label),("effect",toJson effect),("conditions",toJson conditions),
    ("status",toJson (if r.action.issue.isSome then "invalid" else "valid"))]

end SQLean.CursorContract.Session

