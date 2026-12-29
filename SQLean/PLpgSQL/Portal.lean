import SQLean.PLpgSQL.Spec
import SQLean.CursorContract.Spec

namespace SQLean.PLpgSQL
open Advanced SelectContract

/-- PostgreSQL 16 starts a bound cursor variable at NULL. CLOSE keeps its
assigned portal name. A fresh OPEN can use the name again after closing. -/
inductive PortalState where
  | unassigned | closed | live (position : CursorContract.Position)
  deriving Repr, BEq, DecidableEq

/-- Integer expressions have been evaluated successfully by the caller. -/
def resolvedDirection (value : Advanced.Expr → Int) : PLCursorMotion → CursorDirection
  | .next => .forward (some 1)
  | .prior => .backward (some 1)
  | .first => .absolute 1
  | .last => .absolute (-1)
  | .absolute e => .absolute (value e)
  | .relative e => .relative (value e)
  | .many forward count =>
    if forward then .forward (count.map value) else .backward (count.map value)

inductive FetchEffect where
  | unchanged
  | qualifiedNulls (targets : List PLLoopTarget)
  | qualifiedRow (targets : List PLLoopTarget)
  | fieldNulls (targets : List (Name × Option Name))
  | fieldRow (targets : List (Name × Option Name))
  | nulls (targets : List Name)
  | row (targets : List Name)
  deriving Repr, BEq, DecidableEq

/-- FOUND only changes on FETCH/MOVE. An absent row resets every FETCH
destination, while a row containing a NULL field is still a found row. -/
structure PortalResult where
  state : PortalState
  found : Option Bool := none
  assignment : FetchEffect := .unchanged
  deriving Repr, BEq, DecidableEq

inductive PortalObservation where
  | complete (result : PortalResult)
  | sqlstate (code : String)
  | needsPosition
  deriving Repr, BEq, DecidableEq

/-- Local cursor actions in a stable transaction with no external portal-name
reuse. For a successful scan, `processed` is SPI_processed and the supplied
scrollability is the effective capability of this portal. Expression, query,
and target conversion failures can occur before a completion is observed. -/
def observePortal (state : PortalState) (action : PLCursorAction) (scrollable : Bool)
    (value : Advanced.Expr → Int) (processed : Nat) : PortalObservation :=
  match action, state with
  | .openCursor, .live _ | .openWith _, .live _ => .sqlstate "42P03"
  | .openCursor, _ | .openWith _, _ => .complete ⟨.live .before, none, .unchanged⟩
  | _, .unassigned => .sqlstate "22004"
  | _, .closed => .sqlstate "34000"
  | .closeCursor, .live _ => .complete ⟨.closed, none, .unchanged⟩
  | .fetchQualified motion _, .live p | .fetchFields motion _, .live p | .fetch motion _, .live p | .move motion, .live p =>
    let moving := action matches .move _
    let d := resolvedDirection value motion
    let need := CursorContract.backwardScan moving p d
    if !scrollable && need == .yes then .sqlstate "55000"
    else if !scrollable && need == .positionDependent then .needsPosition
    else
      let assignments := match action with
        | .fetchQualified _ dest => if processed == 0 then .qualifiedNulls dest else .qualifiedRow dest
        | .fetchFields _ dest => if processed == 0 then .fieldNulls dest else .fieldRow dest
        | .fetch _ dest => if processed == 0 then .nulls dest else .row dest
        | _ => .unchanged
      .complete ⟨.live (CursorContract.nextPosition moving p d), some (processed > 0), assignments⟩

/-- OPEN FOR generates a name when its refcursor is NULL. Assigning that
name to a constant fails. A preassigned name is checked for a duplicate
portal; the supplied state belongs to that name in the current transaction. -/
def observeOpenFor (before : PortalState) (constant : Bool) : PortalObservation :=
  if constant && before == .unassigned then .sqlstate "22005"
  else observePortal before .openCursor false (fun _ => 0) 0

/-- A cursor FOR owns a portal during iteration and closes it on normal loop
exit. If it generated a name for an initially NULL variable, the variable
returns to NULL as well. A previously assigned portal name survives. -/
def finishCursorLoop (before : PortalState) (visited : Bool) : PortalObservation :=
  match before with
  | .live _ => .sqlstate "42P03"
  | .unassigned | .closed => .complete ⟨before, some visited, .unchanged⟩

/-- A runtime observation indexed by the static descriptor and certified
action. The caller supplies transaction-local portal facts and SPI row count. -/
structure ObservedCursor (profile : Profile) (ctx : Context) (locals : Locals) (name : Name)
    (action : PLCursorAction) (before : PortalState) (result : PortalObservation) : Prop where
  observation : ∃ decl scroll value processed, ctx.portal? name = some decl ∧
    (requiresBoundOpen action = true → (ctx.cursors.lookup name).isSome = true ∧ decl.canOpen = true) ∧
    CursorActionValid profile ctx locals decl.columns decl.formals action ∧ decl.scroll.all (· == scroll) = true ∧
    ((action matches .fetch ..) = true → processed ≤ 1) ∧
    observePortal before action scroll value processed = result

inductive PositionedObservation where
  | completed (found : Bool)
  | sqlstate (code : String)
  | needsPosition
  deriving Repr, BEq, DecidableEq

/-- A simple, same-table scan with a coherent portal and no independent
trigger, permission or assignment error. The supplied tuple flag distinguishes
a still-writable fetched row from a row already deleted in this transaction.
A NULL CURRENT OF refcursor supplies no non-null cursor parameter to SPI. -/
def observePositioned (portal : PortalState) (eligibleScan tupleWritable : Bool) : PositionedObservation :=
  match portal with
  | .unassigned => .sqlstate "42704"
  | .closed => .sqlstate "34000"
  | .live .before | .live .after => .sqlstate "24000"
  | .live .unknown => .needsPosition
  | .live .onRow => if eligibleScan then .completed tupleWritable else .sqlstate "24000"

end SQLean.PLpgSQL
