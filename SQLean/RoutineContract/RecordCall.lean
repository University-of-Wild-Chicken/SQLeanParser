import SQLean.RoutineContract.NamedArguments

/-! A polymorphic SQL function returning RECORD has two row shapes.
The function checks assignment to the caller's definition list. The
SELECT sees aliases and any additional ordinality column. -/
namespace SQLean.RoutineContract.RecordCall
open Advanced SelectContract NamedArguments
open Lean (Json toJson)

def scope (name : Name) (spec : FunctionTable) : Except FunctionTableError SelectContract.Scope :=
  functionTableScope .basicV37 spec [.scalar ⟨name,⟨.catalogAtom .anonymousRecord,true⟩,none⟩]

def expose (spec : FunctionTable) (row : List OutputColumn) : List OutputColumn :=
  renameOutput spec.aliases (if spec.ordinality then row ++ [⟨"ordinality",⟨.int64,false⟩,none⟩] else row)

private theorem rename_types (names : List Name) (cols : List OutputColumn) :
    (renameOutput names cols).map OutputColumn.type = cols.map OutputColumn.type := by
  induction names generalizing cols with
  | nil => rfl
  | cons n ns ih => cases cols <;> simp [renameOutput,ih]

structure Descriptor (name : Name) (spec : FunctionTable) where
  visible : SelectContract.Scope
  resolved : scope name spec = .ok visible
  record : SelectContract.Scope
  supplied : scope name {spec with ordinality := false, aliases := []} = .ok record
  projection : visible.output = expose spec record.output

theorem Descriptor.types (d : Descriptor n spec) :
    d.visible.output.map OutputColumn.type =
      d.record.output.map OutputColumn.type ++
      (if spec.ordinality then [⟨.int64,false⟩] else []) := by
  rw [d.projection,expose,rename_types]
  split <;> simp

theorem Descriptor.rowUnique (a b : Descriptor n spec) :
    a.record = b.record ∧ a.visible = b.visible :=
  ⟨Except.ok.inj (a.supplied.symm.trans b.supplied),Except.ok.inj (a.resolved.symm.trans b.resolved)⟩

inductive Outcome (name : Name) (spec : FunctionTable) where
  | accepted (d : Descriptor name spec)
  | refused (e : FunctionTableError) (state : String)
      (failed : scope name spec = .error e) (code : e.sqlstate = some state)

theorem refused_excludes (d : Descriptor n spec) (h : scope n spec = .error e) : False := by
  rw [d.resolved] at h
  contradiction

def check? (name : Name) (spec : FunctionTable) : Option (Outcome name spec) := do
  match resolved : scope name spec with
  | .error e =>
    match code : e.sqlstate with
    | some state => return .refused e state resolved code
    | none => none
  | .ok visible =>
    match supplied : scope name {spec with ordinality := false, aliases := []} with
    | .ok record =>
      if same : visible.output = expose spec record.output then
        return .accepted ⟨visible,resolved,record,supplied,same⟩
      none
    | .error _ => none

variable {r : Routine} {source : String} {call : Call r source}

/-- Only a candidate with resolved input types can produce a descriptor
judgment. Argument failure therefore cannot be hidden by a row error. -/
structure Checked (decision : Decision call) where
  bound : decision.inputs.isSome = true
  spec : FunctionTable
  parsed : recordRange? r call.tree = some (spec,call.cmd)
  result : Outcome r.name spec

theorem Checked.afterBinding {decision : Decision call} (c : Checked decision) :
    decision.issue = none := decision.ready.mpr c.bound

def certify? (decision : Decision call) : Option (Checked decision) := do
  if bound : decision.inputs.isSome then
    match parsed : recordRange? r call.tree with
    | none => none
    | some (spec,cmd) =>
      have same : cmd = call.cmd := by
        have h := call.shape
        simp [command?,parsed] at h
        exact h
      return ⟨bound,spec,same ▸ parsed,← check? r.name spec⟩
  none

def Checked.issue {decision : Decision call} (c : Checked decision) : Option Diagnostic :=
  match c.result with
  | .accepted _ => none
  | .refused _ state .. => some ⟨"postgresql." ++ state,"Invalid column definition list for a record function"⟩

def Checked.columns {decision : Decision call} (c : Checked decision) : Option (List OutputColumn) :=
  match c.result with
  | .accepted d => some d.record.output
  | .refused .. => none

theorem Checked.anonymous {decision : Decision call} (c : Checked decision) :
    anonymousSqlRecord r = true := by
  cases h : anonymousSqlRecord r with
  | false =>
    have impossible := c.parsed
    simp [recordRange?,h,guard,Alternative.failure] at impossible
  | true => rfl

/-- Use the function's own descriptor at body checking time, before
exposing aliases and appending ordinality in the outer SELECT. -/
theorem Checked.assignment {decision : Decision call} (c : Checked decision)
    {cols : List OutputColumn} (present : c.columns = some cols) {caller : PLpgSQL.Caller}
    (supplied : caller.expectedRecord = c.columns) :
    bodyOutputFitsAt catalog r caller last = true ↔ rowAssignment? cols last = some true := by
  simp [bodyOutputFitsAt,c.anonymous,supplied,present]

theorem assignment_width {fields projection : List OutputColumn}
    (ok : rowAssignment? fields (some projection) = some true) :
    projection.length = fields.length := by
  by_cases eq : projection.length = fields.length
  · exact eq
  · simp [rowAssignment?,eq,Option.bind_eq_some_iff] at ok

theorem Descriptor.visibleWidth (d : Descriptor n spec)
    (ok : rowAssignment? d.record.output (some projected) = some true) :
    d.visible.output.length = projected.length + (if spec.ordinality then 1 else 0) := by
  have h := congrArg List.length d.types
  rw [assignment_width ok]
  cases eq : spec.ordinality <;> simpa [eq] using h

def Checked.report {decision : Decision call} (c : Checked decision)
    (encode : OutputColumn → Json) : Json :=
  Json.mkObj ([("rowsFrom",toJson c.spec.rowsFrom),("withOrdinality",toJson c.spec.ordinality)] ++
    match c.result with
    | .accepted d => [("columns",toJson (d.record.output.map encode)),
        ("visibleColumns",toJson (d.visible.output.map encode))]
    | .refused _ state .. => [("sqlstate",toJson state)])

/-- In a SELECT target there is no range-item definition list. Derive
the row directly from the specialized body, then recheck the entire
function against that same row. No caller-chosen target types are used. -/
def projection? (r : Routine) : Option (List OutputColumn) := do
  let .quoted [.query q] := r.body | none
  let checked ← (checkQueries 1024 .basicV37 [] r [.query q]).toOption
  checked.val

theorem projection_typed {r cols} (h : projection? r = some cols) :
    ∃ q, r.body = .quoted [.query q] ∧ QueriesValid .basicV37 [] r [.query q] (some cols) := by
  unfold projection? at h
  split at h
  · rename_i q body
    refine ⟨q,body,?_⟩
    cases checked : checkQueries 1024 .basicV37 [] r [.query q] with
    | error => simp [checked,Except.toOption] at h
    | ok witness =>
      simp [checked,Except.toOption] at h
      exact h ▸ witness.property
  · contradiction

structure Inferred (d : Decision call) where
  target : recordRange? r call.tree = none
  anonymous : anonymousSqlRecord r = true
  types : List ScalarType
  flags : List Bool
  bound : d.inputs = some (types,flags)
  entered : nullInputAction? r flags = some .enterBody
  instance_ : Routine
  specialized : invocationRoutine r (some types) (arrayPolymorphic r) = .ok instance_
  columns : List OutputColumn
  projected : projection? instance_ = some columns
  nonempty : columns ≠ []
  valid : RoutineContract.Certificate .basicV37 [] r
    {routineInvocationTypes := some types, expectedRecord := some columns}

theorem Inferred.unique {d : Decision call} (a b : Inferred d) : a.columns = b.columns := by
  have types := (Prod.mk.inj (Option.some.inj (a.bound.symm.trans b.bound))).1
  have h := a.specialized
  rw [types] at h
  have same := Except.ok.inj (h.symm.trans b.specialized)
  have ha := a.projected
  rw [same] at ha
  exact Option.some.inj (ha.symm.trans b.projected)

def infer? (d : Decision call) : Option (Inferred d) := do
  match target : recordRange? r call.tree with
  | some _ => none
  | none =>
    if anonymous : anonymousSqlRecord r then
      match bound : d.inputs with
      | none => none
      | some (types,flags) =>
        if entered : nullInputAction? r flags = some .enterBody then
          match specialized : invocationRoutine r (some types) (arrayPolymorphic r) with
          | .error _ => none
          | .ok inst =>
            match projected : projection? inst with
            | none => none
            | some cols =>
              if nonempty : cols ≠ [] then
                guard (cols.length ≤ 1600 && cols.all (fun c =>
                  UnknownArguments.elementTypes.contains c.type.base.unmodified))
                let valid ← (RoutineContract.check .basicV37 [] r 1024
                  {routineInvocationTypes := some types, expectedRecord := some cols}).toOption
                return ⟨target,anonymous,types,flags,bound,entered,inst,specialized,cols,projected,
                  nonempty,valid.down⟩
              none
        none
    none

end SQLean.RoutineContract.RecordCall
