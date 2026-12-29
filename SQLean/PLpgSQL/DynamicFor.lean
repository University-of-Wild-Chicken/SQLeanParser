import SQLean.PLpgSQL.DynamicRows

/-! Dynamic query loops inside a protected integer set-returning function.
SPI parses the whole command and binds parameters before checking whether a
single cursor can be opened. A successful loop assigns its target per fetch,
retains the last value or assigns NULL on an empty scan, and updates FOUND on
exit without setting ROW_COUNT. Errors jump to a handler before this update. -/
namespace SQLean.PLpgSQL.DynamicFor

open Advanced SelectContract
open Lean (Json toJson)
open DynamicInto (Cell E)
open DynamicRows (State Step Transfer Exit)

structure Loop where
  target : Name
  source : E
  usingArgs : List E
  body : PLProgram
  tail : PLProgram

/-- A multi-statement cursor cannot be opened. Parse analysis of its
member queries can still report a parameter error. Arithmetic evaluation
is immaterial because no member is executed. -/
def batchState? (values : List Cell) : List WithBody → Option String
  | [] => some "42P11"
  | .query q :: qs => do
    match ← DynamicInto.selection? values q with
    | .error ⟨.parameter,code⟩ | .error ⟨.binding,code⟩ => return code
    | _ => batchState? values qs
  | _ => none

theorem batch_parameter (bad : DynamicInto.selection? vs q = some (.error ⟨.parameter,e⟩)) :
    batchState? vs (.query q :: qs) = some e := by
  simp [batchState?,bad]

theorem batch_unevaluated (bad : DynamicInto.selection? vs q = some (.error ⟨.evaluation,e⟩)) :
    batchState? vs (.query q :: qs) = batchState? vs qs := by
  simp [batchState?,bad]

/-- Each iteration observes a particular row, so unordered distinct
values cannot be represented by the bag used for RETURN QUERY. -/
def fetch? (s : State) (l : Loop) : Option (Except String (List Cell)) := do
  let params ← l.usingArgs.mapM (DynamicInto.argument? s.env)
  match ← DynamicRows.parse? s.env l.source "42P11" with
  | .error code => return .error code
  | .ok (.batch first mid last) => return .error (← batchState? params (first :: (mid ++ [last])))
  | .ok (.template (.query q)) =>
    match ← DynamicInto.selection? params q with
    | .error f => return .error f.state
    | .ok sel =>
      let rows ← DynamicRows.receive? sel
      guard rows.ordered
      return .ok rows.cells
  | _ => none

def iteration? (l : Loop) (s : State) (cell : Cell) : Option Step := do
  let bound ← DynamicRows.write? s l.target (.integer cell)
  DynamicRows.actions? true none bound l.body

def advances : Transfer → Bool
  | .proceed | .again => true
  | _ => false

/-- EXIT belongs to this loop. RETURN leaves the enclosing function.
An exception unwinds the loop without touching the current diagnostics. -/
def stop (t : Step) : Step :=
  match t.transfer with
  | .failed _ => t
  | .returned => ⟨{t.state with found := true},.returned⟩
  | _ => ⟨{t.state with found := true},.proceed⟩

theorem stop_diagnostics (t : Step) :
    (stop t).state.rowCount = t.state.rowCount ∧ (stop t).state.buffer = t.state.buffer := by
  unfold stop
  split <;> exact ⟨rfl,rfl⟩

/-- Remaining rows of an already nonempty cursor. -/
inductive Visits (l : Loop) : State → List Cell → Step → Prop where
  | done : Visits l s [] ⟨{s with found := true},.proceed⟩
  | halt (step : iteration? l s v = some t) (endLoop : advances t.transfer = false) :
      Visits l s (v :: vs) (stop t)
  | next (step : iteration? l s v = some t) (more : advances t.transfer = true)
      (later : Visits l t.state vs result) : Visits l s (v :: vs) result

def visit? (l : Loop) (s : State) : List Cell → Option Step
  | [] => some ⟨{s with found := true},.proceed⟩
  | v :: vs => do
    let t ← iteration? l s v
    if advances t.transfer then visit? l t.state vs else return stop t

theorem visit_exact : visit? l s vs = some result ↔ Visits l s vs result := by
  constructor
  · induction vs generalizing s with
    | nil =>
      intro ok
      cases Option.some.inj ok
      exact .done
    | cons v vs ih =>
      cases step : iteration? l s v with
      | none => simp [visit?,step]
      | some t =>
        cases more : advances t.transfer with
        | false =>
          intro ok
          simp [visit?,step,more] at ok
          subst result
          exact .halt step more
        | true =>
          intro ok
          simp [visit?,step,more] at ok
          exact .next step more (ih ok)
  · intro h
    induction h with
    | done => rfl
    | halt step halt => simp [visit?,step,halt]
    | next step more _ ih => simp [visit?,step,more,ih]

theorem Visits.unique (a : Visits l s vs r) (b : Visits l s vs t) : r = t :=
  Option.some.inj ((visit_exact.mpr a).symm.trans (visit_exact.mpr b))

theorem Visits.found (scan : Visits l s vs r) (success : r.problem = none) :
    r.state.found = true := by
  induction scan with
  | done => rfl
  | next _ _ _ ih => exact ih success
  | @halt _ _ t _ _ _ =>
    cases t with
    | mk state transfer =>
      cases transfer <;> simp [stop,Step.problem] at success ⊢

theorem failure_preserves (error : iteration? l s v = some ⟨state,.failed code⟩) :
    Visits l s (v :: rest) ⟨state,.failed code⟩ :=
  .halt error rfl

theorem exit_ignores_tail (exit : iteration? l s v = some ⟨state,.leave⟩) :
    Visits l s (v :: rest) ⟨{state with found := true},.proceed⟩ :=
  .halt exit rfl

def scan? (l : Loop) (s : State) : Except String (List Cell) → Option Step
  | .error code => some ⟨s,.failed code⟩
  | .ok [] => do
    let cleared ← DynamicRows.write? s l.target (.integer none)
    return ⟨{cleared with found := false},.proceed⟩
  | .ok (v :: vs) => visit? l s (v :: vs)

theorem empty_scan (cleared : DynamicRows.write? s l.target (.integer none) = some t) :
    scan? l s (.ok []) = some ⟨{t with found := false},.proceed⟩ := by
  simp [scan?,cleared]

theorem scan_found (ok : scan? l s (.ok vs) = some t) (success : t.problem = none) :
    t.state.found = !vs.isEmpty := by
  cases vs with
  | nil =>
    simp [scan?,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,rfl⟩ := ok
    rfl
  | cons _ _ => exact (visit_exact.mp ok).found success

structure Frame where
  initial : State
  head : PLProgram
  loop : Loop
  handlers : PLHandlers

def frame? (r : Routine) (schema : String) : Option Frame := do
  let f ← DynamicRows.bind? r schema
  let (head,rest) := match f.body with
    | .executeSQL cmd args .returnRows next => (PLProgram.executeSQL cmd args .returnRows .done,next)
    | .returnNext e next => (.returnNext e .done,next)
    | body => (.done,body)
  let .forExecute none [target] (.runtime source) args body tail := rest | none
  let _ ← DynamicRows.write? f.initial target (.integer none)
  return ⟨f.initial,head,⟨target,source,args,body,tail⟩,f.handlers⟩

def run? (f : Frame) : Option Step := do
  let start ← DynamicRows.perform? none f.initial f.head
  if start.transfer != .proceed then return start
  let rows ← fetch? start.state f.loop
  let stop ← scan? f.loop start.state rows
  if stop.transfer != .proceed then return stop
  DynamicRows.perform? none stop.state f.loop.tail

theorem cursor_failure (ready : DynamicRows.perform? none f.initial f.head = some ⟨s,.proceed⟩)
    (error : fetch? s f.loop = some (.error code)) : run? f = some ⟨s,.failed code⟩ := by
  simp [run?,ready,error,scan?]

structure Certificate (r : Routine) (schema : String) where
  frame : Frame
  bound : frame? r schema = some frame
  raw : Step
  executed : run? frame = some raw
  exit : Exit frame.handlers raw

theorem Certificate.unique (a b : Certificate r schema) :
    a.exit.index = b.exit.index ∧ a.exit.finalStep = b.exit.finalStep := by
  obtain ⟨f,h,x,e,p⟩ := a
  obtain ⟨g,k,y,l,q⟩ := b
  have fg := Option.some.inj (h.symm.trans k)
  subst g
  have xy := Option.some.inj (e.symm.trans l)
  subst y
  exact p.proof.unique q.proof

def certify? (r : Routine) (schema : String) : Option (Certificate r schema) := do
  let ⟨f,bound⟩ ← (frame? r schema).attach
  let ⟨step,run⟩ ← (run? f).attach
  return ⟨f,bound,step,run,← DynamicRows.route? f.handlers step⟩

def Certificate.report (c : Certificate r schema) : Json :=
  DynamicRows.rowReport c.raw c.exit

def Certificate.issue (c : Certificate r schema) : Option Diagnostic :=
  c.exit.finalStep.problem.map fun code =>
    ⟨"postgresql." ++ code,"An exception escaped the dynamic loop or its enclosing block"⟩

def conditions := DynamicRows.conditions ++ [
  "The cursor uses a stable order whenever distinct rows are visited. The integer loop target is a writable local."]

end SQLean.PLpgSQL.DynamicFor
