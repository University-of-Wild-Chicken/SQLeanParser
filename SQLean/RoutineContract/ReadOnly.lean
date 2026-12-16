import SQLean.RoutineContract.Checker
import Lean.Data.Json

/-! SQL and PL/pgSQL execution of nonvolatile routines. Check the
ordinary analysis independently of the read-only execution decision.
The caller supplies nullness in positional input order, after defaults. -/
namespace SQLean.RoutineContract.ReadOnly
open Advanced SelectContract

inductive Action where
  | write | rowLock | unusedCTE
  deriving Repr, BEq, DecidableEq

def Action.label : Action → String
  | .write => "write"
  | .rowLock => "row-lock"
  | .unusedCTE => "unreferenced-cte"

private def locked (q : Advanced.Query) : Bool :=
  q.ctes.isEmpty && CursorContract.topRowLock? q == some true

/-- Unreferenced SELECT CTEs need not be executed. In the one-CTE
case the source name must bind to the CTE and cannot be qualified.
A locking clause without a base relation has no row mark. -/
def queryAction? (q : Advanced.Query) : Option Action := do
  if locked q then return .rowLock
  let .select s := q.body | none
  match q.ctes with
  | [] =>
    if let [.expression (.scalarQuery inner) _] := s.items then
      if locked inner then return .rowLock
    if let some (.exists inner) := s.whereClause then
      if locked inner then return .rowLock
    match s.source with
    | some (.derived inner ..) | some (.derivedAnonymous inner _) =>
      guard (locked inner)
      return .rowLock
    | _ => none
  | [cte] =>
    guard (!q.recursive && cte.options == {} && locked cte.query)
    match s.source with
    | some (.table n _ _ none) =>
      guard (n == cte.name)
      return .rowLock
    | none =>
      let [.expression (.literal _) _] := s.items | none
      guard (q == {body := .select {items := s.items}, ctes := [cte]})
      return .unusedCTE
    | _ => none
  | _ => none

def operation? : WithBody → Option Action
  | .query q => queryAction? q
  | .insert _ | .update _ | .delete _ => some .write

/-- Detect the first statement only. A write in a later PL branch is
insufficient evidence that it will run. -/
def firstAction? : RoutineBody → Option Action
  | .quoted [x] | .atomic [x] none => operation? x
  | .quoted (x :: _) | .atomic (x :: _) _ => do
    let action ← operation? x
    guard (action != .unusedCTE)
    return action
  | .quotedCommands (.merge _ :: _) | .atomicCommands (.merge _ :: _) _ => some .write
  | .plpgsql (.mutation x _ _) => if x matches .query _ then none else some .write
  | .plpgsql (.performRows q _) => do
    guard (locked q)
    return .rowLock
  | _ => none

/-- Removing only volatility permits the existing checker to establish
the signature, column bindings, expression types and final descriptor.
The original declaration still determines access and STRICT semantics. -/
def analysis (r : Routine) : Routine :=
  {r with properties := r.properties.filter fun p => !(p matches .volatility _)}

def supported (r : Routine) : Bool :=
  r.properties.all (fun p => p matches .volatility _ | .strict _) &&
  r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
  r.arguments.all (fun a => a.mode == .input && signatureType a.type) &&
  (match r.result with | .scalar t => signatureType t | _ => false)

inductive Outcome where
  | skipped | blocked | conditional | read
  deriving Repr, BEq, DecidableEq

def outcome (action : Action) (strict : Bool) (arity : Nat) (nulls : Option (List Bool)) : Outcome :=
  let run := if action = .unusedCTE then Outcome.read else Outcome.blocked
  if !strict || arity == 0 then run
  else match nulls with
    | none => .conditional
    | some flags => if true ∈ flags then .skipped else run

theorem skipped_of_null (hasNull : true ∈ (flags : List Bool)) :
    outcome action true (arity + 1) (some flags) = .skipped := by
  simp [outcome, hasNull]

theorem blocked_when_called {action : Action} (active : action ≠ .unusedCTE)
    (args : List Bool) (allPresent : true ∉ args) :
    outcome action strict arity (some args) = .blocked := by
  simp [outcome, active, allPresent]

structure Evidence (profile : Profile) (catalog : Catalog) (r : Routine)
    (ctx : PLpgSQL.Caller) (nulls : Option (List Bool)) where
  behavior : FunctionBehavior
  declared : functionBehavior r = .ok behavior
  nonvolatile : behavior.volatility ≠ .volatile
  ordinary : supported r = true
  arity : nulls.all (fun flags => flags.length == r.arguments.length) = true
  valid : RoutineContract.Certificate profile catalog (analysis r) ctx
  action : Action
  first : firstAction? r.body = some action

def Evidence.result (e : Evidence profile catalog r ctx nulls) : Outcome :=
  outcome e.action e.behavior.strict r.arguments.length nulls

def check? (profile : Profile) (catalog : Catalog) (r : Routine) (ctx : PLpgSQL.Caller)
    (nulls : Option (List Bool)) (fuel : Nat) : Option (Evidence profile catalog r ctx nulls) := do
  if ordinary : supported r then
    if arity : nulls.all (fun flags => flags.length == r.arguments.length) then
      match declared : functionBehavior r, first : firstAction? r.body with
      | .ok b, some action =>
        if nonvolatile : b.volatility ≠ .volatile then
          let valid ← (RoutineContract.check profile catalog (analysis r) fuel ctx).toOption
          return ⟨b, declared, nonvolatile, ordinary, arity, valid.down, action, first⟩
        else none
      | _,_ => none
    else none
  else none

def decode (schema : String) (arity : Nat) : Except String (Option (List Bool)) := do
  let some input := (← (← Lean.Json.parse schema).getObj?).get? "routineInvocationNulls" | return none
  let values ← (← input.getArr?).toList.mapM Lean.Json.getBool?
  unless values.length == arity do throw "Supply one Boolean null flag for each declared input"
  return some values

end SQLean.RoutineContract.ReadOnly
