import SQLean.CursorContract.Spec
import SQLean.SelectContract.Descriptor.Checker

namespace SQLean.CursorContract
open Advanced SelectContract

private def require (p : Prop) [Decidable p] (err : Failure) : Except Failure (PLift p) :=
  if h : p then pure ⟨h⟩ else throw err

private def checkNumbered (uses : List Parameter) :
    Except Failure (PLift (∀ p ∈ uses, ∃ n > 0, p = Parameter.numbered n)) := do
  if numbered : uses.all (fun p => match p with | .numbered n => n > 0 | _ => false) = true then
    return ⟨by
      intro p member
      have test := List.all_eq_true.mp numbered p member
      cases p with
      | numbered n => exact ⟨n, of_decide_eq_true test, rfl⟩
      | anonymous n => contradiction⟩
  throw (unsupported "cursor_parameters" "Use numbered PostgreSQL parameters in a cursor query")

private def composed (profile : Profile) (catalog : Catalog) : Nat → (q : Advanced.Query) →
    Except Failure {out // Arm profile catalog q (knownColumns out)}
  | 0, _ => throw exhausted
  | fuel + 1, q => do
    let gap := unsupported "cursor_set" "Missing query evidence for a cursor set operand"
    if h : (aggregateInput? q).isSome then
      let base := ((aggregateInput? q).get h).1
      let distinct := ((aggregateInput? q).get h).2
      let agg ← AggregateContract.check profile catalog [] base fuel
      if eq : DistinctAllowed distinct agg.output then
        if col : DistinctCollations distinct (knownColumns agg.output) then
          return ⟨agg.output,.grouped (Option.some_get h).symm agg.valid eq col⟩
      throw gap
    let arm := fun (part : Advanced.Query) => do
      match checkQueryIn fuel profile catalog [] [] part with
      | .ok ok => return (⟨ok.inputs,.ordinary ok.operandValid⟩ :
          {inputs // Arm profile catalog part inputs})
      | .error (.unsupported _) =>
        let inner ← composed profile catalog fuel part
        return ⟨_,inner.property⟩
      | .error e => throw e
    match shape : q with
    | ⟨.set op all l r, [], false, [], none, none, [], first⟩ =>
      if lhs : l.locking = [] then
        if rhs : r.locking = [] then
          let left ← arm l
          let right ← arm r
          let cols ← checkSetColumns fuel op all left.val right.val
          return ⟨cols.val, shape.symm ▸ Arm.combine (first := first) left.property right.property lhs rhs cols.property⟩
      throw gap
    | _ => throw gap


def checkDefinition (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (d : CursorDeclaration)
    (fuel : Nat) : Except Failure {output // DefinitionValid profile catalog params d output} := do
  let ⟨name⟩ ← require (nameValid d.name = true) (unsupported "cursor_name" "Cursor name requires a representable identifier")
  if d.into.isSome && ((d.options.contains .scroll && d.options.contains .noScroll) ||
      (d.options.contains .insensitive && d.options.contains .asensitive)) then
    throw (invalid "postgresql.42P11" "Conflicting cursor options")
  let ⟨noInto⟩ ← require (d.into = none) (invalid "postgresql.42601" "SELECT INTO is prohibited in a cursor declaration")
  let ⟨locks⟩ ← require ((topRowLock? d.query).isSome = true) (unsupported "cursor_lock_targets" "Top-level cursor row locking requires an independently resolved base source")
  let ⟨opts⟩ ← require (optionsValid d = true) (invalid "cursor_options" "Conflicting scrolling/sensitivity options or an incompatible row-locking clause")
  let ⟨env⟩ ← checkEnvironment profile catalog params
  match checkTopLevelQuery fuel profile catalog params d.query with
  | .ok query =>
    let ⟨used⟩ ← checkNumbered query.uses
    return ⟨query.output, ⟨name,noInto,locks,opts,env.wellFormed,env.collations,env.supported,
      .select query.valid used⟩⟩
  | .error (.unsupported reason) =>
    if closed : params = [] then
      match Descriptor.check profile catalog params d.query fuel with
      | .ok c => return ⟨c.output,⟨name,noInto,locks,opts,env.wellFormed,env.collations,
          env.supported,.embedded closed c.valid⟩⟩
      | .error (.unsupported _) =>
        match composed profile catalog fuel d.query with
        | .ok c => return ⟨c.val,⟨name,noInto,locks,opts,env.wellFormed,env.collations,
            env.supported,.composed closed c.property⟩⟩
        | .error (.unsupported _) => throw (.unsupported reason)
        | .error e => throw e
      | .error e => throw e
    if AggregateContract.handles d.query then
      let q ← AggregateContract.analyze profile catalog params fuel d.query
      let ⟨used⟩ ← checkNumbered q.uses
      return ⟨q.output,⟨name,noInto,locks,opts,env.wellFormed,env.collations,env.supported,
        .aggregate q.proof used⟩⟩
    throw (.unsupported reason)
  | .error e => throw e

private def entries (profile : Profile) (catalog : Catalog) (phase : Phase) (fuel : Nat) : (xs : List Entry) →
    Except Failure (PLift (∀ e ∈ xs, DefinitionValid profile catalog e.parameters e.declaration e.output ∧
      entryStateValid phase e = true))
  | [] => pure ⟨by simp⟩
  | e :: xs => do
    let q ← checkDefinition profile catalog e.parameters e.declaration fuel
    let ⟨exact⟩ ← require (q.val = e.output) (unsupported "cursor_descriptor" "Saved cursor descriptor differs from the supplied catalog")
    let ⟨state⟩ ← require (entryStateValid phase e = true) (invalid "cursor_state" "Cursor lifetime or effective scrollability conflicts with its declaration/session")
    let tail ← entries profile catalog phase fuel xs
    return ⟨by
      intro x member
      rcases List.mem_cons.mp member with eq | inside
      · subst x; exact ⟨exact ▸ q.property, state⟩
      · exact tail.down x inside⟩

private def checkState (profile : Profile) (catalog : Catalog) (s : State) (fuel : Nat) : Except Failure (PLift (StateValid profile catalog s)) := do
  let ⟨distinct⟩ ← require ((s.cursors.map (·.declaration.name)).Nodup) (invalid "cursor_duplicate" "A cursor registry must have distinct names")
  return ⟨⟨distinct, (← entries profile catalog s.transaction fuel s.cursors).down⟩⟩

structure Result (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (s : State) (cmd : CursorCommand) where
  after : State
  output : List OutputColumn
  valid : Transition profile catalog params s cmd after output

private def execute (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (s : State)
    (fuel : Nat) : (cmd : CursorCommand) → Except Failure (Result profile catalog params s cmd)
  | .declare d => do
    let query ← checkDefinition profile catalog params d fuel
    let ⟨tx⟩ ← require (s.transaction = .active ∨ held d = true) (invalid "cursor_transaction" "A non-holdable cursor requires an active transaction")
    let lockError := if topRowLock? d.query == some true then invalid "cursor_read_only" "Read-only transaction cannot lock rows of this permanent table"
      else unsupported "cursor_read_only_shape" "Nested read-only query effects require additional planning evidence"
    let ⟨lock⟩ ← require (s.readOnly = false ∨ (topRowLock? d.query = some false ∧ readOnlyShape d.query = true)) lockError
    match fresh : named s d.name with
    | [] => return ⟨_, _, .declare query.property fresh tx lock⟩
    | _ => throw (invalid "cursor_duplicate" "A cursor with that name is already open")
  | .fetch move d n => do
    let ⟨count⟩ ← require (countValid d = true) (unsupported "cursor_count" "FETCH count is outside the PostgreSQL grammar integer range")
    match binding : named s n with
    | [e] =>
      let need := e.scan move d
      let failure := if need == .yes && e.scrollable == some false then invalid "cursor_no_scroll" "Cursor can only scan forward"
        else unsupported "cursor_scroll_evidence" "This movement depends on actual scrollability or current row position"
      let ⟨scroll⟩ ← require (need = .no ∨ e.scrollable = some true) failure
      return ⟨_, _, .fetch binding count scroll⟩
    | _ => throw (invalid "cursor_missing" "Cursor is not open in this session")
  | .close none => return ⟨_, _, .closeAll⟩
  | .close (some n) => do
    match binding : named s n with
    | [_] => return ⟨_, _, .close binding⟩
    | _ => throw (invalid "cursor_missing" "Cursor is not open in this session")

private def inState (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (s : State)
    (cmd : CursorCommand) (fuel : Nat) : Except Failure (Certificate profile catalog params (some s) cmd) := do
  let ⟨before⟩ ← checkState profile catalog s fuel
  let ⟨live⟩ ← require (s.transaction ≠ .failed) (invalid "cursor_failed_transaction" "Aborted transaction requires rollback")
  let r ← execute profile catalog params s fuel cmd
  return ⟨s, rfl, r.after, r.output, live, before, r.valid, (← checkState profile catalog r.after fuel).down⟩

def check (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (environment : Option State) (cmd : CursorCommand) (fuel : Nat := 1024) :
    Except Failure (Certificate profile catalog params environment cmd) := do
  if fuel == 0 then throw exhausted
  match h : environment with
  | none => throw (unsupported "cursor_environment" "Supply cursorState with transaction phase and cursor registry")
  | some s => return h ▸ (← inState profile catalog params s cmd fuel)

end SQLean.CursorContract
