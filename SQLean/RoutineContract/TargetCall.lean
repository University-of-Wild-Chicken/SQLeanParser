import SQLean.RoutineContract.DeclaredRange

/-! A SQL function used as a single SELECT target contributes one
column, even when its result is a row. Keep the specialized row and
the expression type distinct. -/
namespace SQLean.RoutineContract.TargetCall
open Advanced SelectContract NamedArguments
open Lean (Json toJson)

variable {r : Routine} {source : String} {call : Call r source} {d : Decision call}

/-- No named arguments means that every supplied position is the
corresponding input position after removing pure OUT parameters. -/
private theorem suppliedPrefix (isPositional : cmd.namedArguments = [])
    (accepted : CallContract.namedPositions? sig cmd = some slots) :
    slots = List.range cmd.arguments.length := by
  have same (xs : List Nat) (ys : List Nat) (h : (xs.mapM fun i =>
      if i < (allArgs sig).length then some i else none) = some ys) : ys = xs := by
    induction xs generalizing ys with
    | nil => simpa using h.symm
    | cons x xs ih =>
      rw [List.mapM_cons] at h
      split at h
      · cases rest : xs.mapM (fun i => if i < (allArgs sig).length then some i else none) with
        | none => simp [rest] at h
        | some zs =>
          simp [rest] at h
          exact h.symm.trans (by rw [ih zs rest])
      · simp at h
  unfold CallContract.namedPositions? at accepted
  simp [isPositional,guard,Option.bind_eq_some_iff,Alternative.failure] at accepted
  exact same _ _ accepted.1

theorem positional (p : Layout call) (h : call.cmd.namedArguments = []) :
    p.supplied = List.range call.cmd.arguments.length := by
  have found := p.found
  unfold positions? at found
  cases match_ : CallContract.namedPositions? (signature r) call.cmd with
  | none => simp [match_] at found
  | some slots =>
    simp [match_] at found
    exact found.2.symm.trans (suppliedPrefix h match_)

structure Projection (d : Decision call) where
  name : Name
  parsed : ordinaryTarget? r call.tree = some (name,call.cmd)
  types : List ScalarType
  flags : List Bool
  bound : d.inputs = some (types,flags)
  instance_ : Routine
  specialized : invocationRoutine r (some types) (arrayPolymorphic r) = .ok instance_
  columns : List OutputColumn
  declared : DeclaredRange.result? instance_ = some columns
  nonempty : columns ≠ []

theorem Projection.boundSuccessfully (p : Projection d) : d.issue = none := by
  apply d.ready.mpr
  simp [p.bound]

theorem Projection.unique (p q : Projection d) :
    p.name = q.name ∧ p.types = q.types ∧ p.columns = q.columns := by
  have name := (Prod.mk.inj (Option.some.inj (p.parsed.symm.trans q.parsed))).1
  have ts := (Prod.mk.inj (Option.some.inj (p.bound.symm.trans q.bound))).1
  have h := p.specialized
  rw [ts] at h
  have inst := Except.ok.inj (h.symm.trans q.specialized)
  have cols := p.declared
  rw [inst] at cols
  exact ⟨name,ts,Option.some.inj (cols.symm.trans q.declared)⟩

def certify? (d : Decision call) : Option (Projection d) := do
  if earlier : (recordRange? r call.tree).isNone ∧ (declaredRange? r call.tree).isNone then
    match parsed : ordinaryTarget? r call.tree with
    | none => none
    | some (title,cmd) =>
      have same : cmd = call.cmd := by
        have h := call.shape
        simp [command?,Option.isNone_iff_eq_none.mp earlier.1,
          Option.isNone_iff_eq_none.mp earlier.2,parsed] at h
        exact h
      match bound : d.inputs with
      | some (ts,bs) =>
        match spec : invocationRoutine r (some ts) (arrayPolymorphic r) with
        | .ok inst =>
          match cols : DeclaredRange.result? inst with
          | some cs =>
            if filled : cs ≠ [] then
              return ⟨title,same ▸ parsed,ts,bs,bound,inst,spec,cs,cols,filled⟩
            none
          | none => none
        | .error _ => none
      | none => none
  none

def Projection.column (p : Projection d) : OutputColumn :=
  match p.columns with
  | [col] => {col with name := p.name}
  | _ => ⟨p.name,⟨.catalogAtom .anonymousRecord,true⟩,none⟩

theorem Projection.single (p : Projection d) (one : p.columns = [col]) :
    p.column.name = p.name ∧ p.column.type = col.type := by
  simp [column,one]

theorem Projection.row (p : Projection d) (many : 1 < p.columns.length) :
    p.column.name = p.name ∧ p.column.type.base = .catalogAtom .anonymousRecord := by
  unfold column
  split
  · rename_i _ h
    simp [h] at many
  · exact ⟨rfl,rfl⟩

def Projection.report (p : Projection d) : Json :=
  let ty := if p.columns.length > 1 then "record" else UnknownArguments.label p.column.type.base
  Json.mkObj [("name",toJson p.column.name),("type",toJson ty),
    ("setReturning",toJson (effectiveResult r matches .setOf _)),
    ("fields",toJson (p.columns.map fun c =>
      Json.mkObj [("name",toJson c.name),("type",toJson (UnknownArguments.label c.type.base))]))]

end SQLean.RoutineContract.TargetCall
