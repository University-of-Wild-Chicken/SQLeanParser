import SQLean.RoutineContract.TargetCall

/-! A single positional target sees the declared scalar or record shape
before strictness or body execution. A predictable value error on entry
is separate evidence and leaves the static body judgment intact. -/
namespace SQLean.PLpgSQL.TargetCall
open Advanced SelectContract RoutineContract NamedArguments DeclaredRange
open Lean (Json toJson)

variable {r : Routine} {source : String} {call : Call r source} {d : Decision call}
  {p : RoutineContract.TargetCall.Projection d}

/-- There are no defaults, OUT placeholders or hidden arguments in the
positional PL/pgSQL frame. The nullness bits are those of the written
expressions, including the non-nullness of an array with NULL cells. -/
structure Site (p : RoutineContract.TargetCall.Projection d) where
  entry : PolymorphicEntry.Witness r
  fn : (r.result != .procedure) = true
  arity : call.cmd.arguments.length = (inputArgs r).length
  actual : p.flags = call.values.map Value.isNull
  width : p.columns.length = max (outputArgs r).length 1

theorem Site.count (s : Site p) : p.flags.length = (inputArgs r).length := by
  rw [s.actual,List.length_map,← call.typed.1,s.arity]

theorem Site.record (s : Site p) (outs : 1 < (outputArgs r).length) :
    p.column.name = p.name ∧ p.column.type.base = .catalogAtom .anonymousRecord := by
  apply p.row
  rw [s.width]
  omega

/-- A strict function contributes a single SQL NULL target if any
argument is NULL. It does not evaluate either OUT assignment. -/
theorem Site.action (s : Site p) :
    nullInputAction? r p.flags = some (if s.entry.behavior.strict && p.flags.contains true
      then .returnNull else .enterBody) := by
  simp [nullInputAction?,guard,s.fn,s.count,s.entry.properties,Except.toOption]
  split <;> simp_all
  exact s.entry.single

/-- Relate the parsed actuals directly to the entry judgment for every
concrete PL/pgSQL frame with those input bits. -/
theorem Site.invoke (s : Site p) (σ : Bool → Type) (args : s.entry.body.inputs σ)
    (frame : s.entry.body.nulls σ args = some (call.values.map Value.isNull)) :
    s.entry.invoke σ args = some (if s.entry.behavior.strict && p.flags.contains true
      then .bypass else .entered (s.entry.body.run σ args)) :=
  s.entry.call σ args p.flags (by rw [s.actual]; exact frame) s.fn s.count

/-- Execution failures require a successful static body check for the
actual OIDs and an entered program. -/
structure Failure (p : RoutineContract.TargetCall.Projection d) where
  checked : RoutineContract.Certificate .basicV37 [] r {routineInvocationTypes := some p.types}
  entered : nullInputAction? r p.flags = some .enterBody
  reason : Execution
  raised : executionAt? call p.types p.flags = some reason
  failed : reason ≠ .clear

theorem Failure.unique (a b : Failure p) : a.reason = b.reason :=
  Option.some.inj (a.raised.symm.trans b.raised)

theorem Failure.noSkip (w : Failure p) (s : Site p) :
    (s.entry.behavior.strict && p.flags.contains true) = false := by
  have h := w.entered
  rw [s.action] at h
  split at h <;> simp_all

def Failure.state (w : Failure p) : String :=
  match h : w.reason with
  | .overflow => "22003"
  | .dimension => "22000"
  | .clear => False.elim (w.failed h)

private def failure? (p : RoutineContract.TargetCall.Projection d)
    (entered : nullInputAction? r p.flags = some .enterBody) : Option (Failure p) := do
  let some ⟨reason,raised⟩ := (executionAt? call p.types p.flags).attach | none
  if bad : reason ≠ .clear then
    let cert ← (RoutineContract.check .basicV37 [] r 1024 {routineInvocationTypes := some p.types}).toOption
    return ⟨cert.down,entered,reason,raised,bad⟩
  none

inductive Assessment (p : RoutineContract.TargetCall.Projection d) where
  | bypass (site : Site p) (skip : nullInputAction? r p.flags = some .returnNull)
  | enter (site : Site p) (run : nullInputAction? r p.flags = some .enterBody)
      (error : Option (Failure p))

def assess? (p : RoutineContract.TargetCall.Projection d) : Option (Assessment p) := do
  let w ← PolymorphicEntry.certify r
  if h : (r.result != .procedure) = true ∧
      call.cmd.arguments.length = (inputArgs r).length ∧ p.flags = call.values.map Value.isNull ∧
      p.columns.length = max (outputArgs r).length 1 then
    let site : Site p := ⟨w,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
    if bypass : w.behavior.strict && p.flags.contains true then
      return .bypass site (by rw [site.action, ite_eq_left bypass])
    else
      have run : nullInputAction? r p.flags = some .enterBody := by
        rw [site.action,ite_eq_right bypass]
      return .enter site run (failure? p run)
  none

def Assessment.report (assessment : Assessment p) : Json :=
  match assessment with
  | .bypass .. => Json.mkObj [("stage",toJson "strict-bypass")]
  | .enter _ _ none => Json.mkObj [("stage",toJson "body-entry")]
  | .enter _ _ (some w) => Json.mkObj [("stage",toJson "body-execution"),("sqlstate",toJson w.state)]


/-- PostgreSQL can describe the target as record before it specializes
the OUT variables. This contrasts with a scalar array result, whose OID
must be known before planning, even if strictness skips the body. -/
structure LateFields (d : Decision call) where
  entry : PolymorphicEntry.Witness r
  name : Name
  target : ordinaryTarget? r call.tree = some (name,call.cmd)
  record : 1 < (outputArgs r).length
  layout : Layout call
  positional : call.cmd.namedArguments = []
  family : UnknownArguments.Assignment layout.trial
  actual : family.raw = layout.raw
  common : Bool
  demand : UnknownArguments.demandsArray family common = true
  seen : UnknownArguments.observesArray (family.family common) = true
  onlyOutputs : UnknownArguments.needsArray layout.trial common false = false
  inputs : List ScalarType
  concrete : (inputArgs r).mapM (UnknownArguments.resolve? family.simple family.common) = some inputs
  flags : List Bool
  present : layout.flags = some flags
  actualFlags : flags = call.values.map Value.isNull
  action : NullInputAction
  selected : nullInputAction? r flags = some action
  fn : (r.result != .procedure) = true
  count : flags.length = (inputArgs r).length
  failure : ∃ bound order plain, d = .matched bound order plain layout
    (.missingArray family actual common demand seen)

theorem LateFields.written (w : LateFields d) :
    w.layout.supplied = List.range call.cmd.arguments.length :=
  RoutineContract.TargetCall.positional w.layout w.positional

theorem LateFields.skip (w : LateFields d) (strict : w.entry.behavior.strict = true)
    (null : true ∈ call.values.map Value.isNull) : w.action ≠ .enterBody := by
  have h := w.entry.skip w.flags w.fn w.count (by rw [w.actualFlags]; simpa using null) strict
  exact fun e => h (w.selected.trans (congrArg some e))

def late? (d : Decision call) : Option (LateFields d) := do
  match failed : d with
  | .matched bound order plain layout (.missingArray family actual common demand seen) =>
    let entry ← PolymorphicEntry.certify r
    if before : (recordRange? r call.tree).isNone ∧ (declaredRange? r call.tree).isNone then
      match parsed : ordinaryTarget? r call.tree with
      | some (name,cmd) =>
        have same : cmd = call.cmd := by
          have h := call.shape
          simp [command?,Option.isNone_iff_eq_none.mp before.1,
            Option.isNone_iff_eq_none.mp before.2,parsed] at h
          exact h
        let some ⟨inputs,orderTypes⟩ := ((inputArgs r).mapM
          (UnknownArguments.resolve? family.simple family.common)).attach | none
        let some ⟨flags,placed⟩ := layout.flags.attach | none
        if h : 1 < (outputArgs r).length ∧ call.cmd.namedArguments = [] ∧
            UnknownArguments.needsArray layout.trial common false = false ∧
            flags = call.values.map Value.isNull ∧ (r.result != .procedure) = true ∧
            flags.length = (inputArgs r).length then
          let some ⟨action,selected⟩ := (nullInputAction? r flags).attach | none
          return ⟨entry,name,same ▸ parsed,h.1,layout,h.2.1,family,actual,common,demand,seen,h.2.2.1,
            inputs,orderTypes,flags,placed,h.2.2.2.1,action,selected,h.2.2.2.2.1,h.2.2.2.2.2,
            ⟨bound,order,plain,failed⟩⟩
        none
      | none => none
    else none
  | _ => none

def LateFields.fields (w : LateFields d) : List (String × Json) :=
  let named := Json.mkObj [("stage",toJson "bound"),("supplied",toJson call.cmd.arguments.length),
    ("positions",toJson w.layout.supplied),("defaults",.arr #[]),
    ("inputTypes",toJson (w.inputs.map UnknownArguments.label)),("nullInputs",toJson w.flags)]
  let target := Json.mkObj [("name",toJson w.name),("type",toJson "record"),
    ("setReturning",toJson (effectiveResult r matches .setOf _)),("fields",.null)]
  let stage := if w.action == .enterBody then
      Json.mkObj [("stage",toJson "output-resolution"),("sqlstate",toJson "42704")]
    else Json.mkObj [("stage",toJson "strict-bypass")]
  [("namedCall",named),("selectedCall",target),("plpgsqlTarget",stage)]

end SQLean.PLpgSQL.TargetCall
