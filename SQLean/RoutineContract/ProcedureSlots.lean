import SQLean.RoutineContract.TargetCall

/-! An ordinary SQL CALL has three different lists of types. Lookup
uses every slot, the body reads IN, INOUT and packed VARIADIC, and the returned row
has only OUT and INOUT. Slot indices always refer to the declaration. -/
namespace SQLean.RoutineContract.ProcedureSlots
open Advanced SelectContract NamedArguments
open Lean (Json toJson)

structure Slot where
  position : Nat
  mode : RoutineMode
  type : ScalarType
  isNull : Bool

def body (slots : List Slot) := slots.filter (fun s => s.mode != .output)
def result (slots : List Slot) := slots.filter (fun s => s.mode == .output || s.mode == .inout)

theorem outOnly (mem : s ∈ slots) (mode : s.mode = RoutineMode.output) :
    s ∉ body slots ∧ s ∈ result slots := by
  simp [body,result,mode,mem]; decide

theorem inOnly (mem : s ∈ slots) (mode : s.mode = RoutineMode.input) :
    s ∈ body slots ∧ s ∉ result slots := by
  simp [body,result,mode,mem]; decide

theorem both (mem : s ∈ slots) (mode : s.mode = RoutineMode.inout) :
    s ∈ body slots ∧ s ∈ result slots := by
  simp [body,result,mode,mem]; decide

variable {r : Routine} {source : String} {call : Call r source}
  {p : Layout call} {d : Decision call}

/-- Use the original formal to compute each type by family and require
agreement with the concrete declaration, including typed OUT placeholders. -/
def slots? (a : Binding p) : Option (List Slot) :=
  r.arguments.zipIdx.mapM fun (arg,i) => do
    let actual ← p.rows.lookup i
    let t ← UnknownArguments.resolve? a.assignment.simple a.assignment.common arg
    guard (a.target? i == some t)
    return ⟨i,arg.mode,t,actual.isNull⟩

/-- The virtual expanded formals participate only in candidate selection.
After packing, use the actual declared array parameter exactly once. -/
def packedSlots? (x : Expansion call) : Option (List Slot) :=
  r.arguments.zipIdx.mapM fun (arg,i) => do
    let t ← x.packed.types[i]?
    let isNull ← (expandedNulls call)[i]?
    let actual ← x.packed.instance_.arguments[i]?
    guard (routineType actual.type == some t)
    return ⟨i,arg.mode,t,isNull⟩

inductive Routed (call : Call r source) : Routine → List Slot → Prop where
  | ordinary (p : Layout call) (a : Binding p)
      (ord : p.supplied = List.range call.cmd.arguments.length)
      (routed : slots? a = some slots) : Routed call a.concrete slots
  | packed (x : Expansion call) (routed : packedSlots? x = some slots)
      (nonempty : call.values.drop (PositionalArguments.fixed r) ≠ [])
      (nonNull : (expandedNulls call).getLast? = some false) :
      Routed call x.packed.instance_ slots

def Slot.key (s : Slot) := (s.position,s.mode)

def positions (r : Routine) :=
  r.arguments.zipIdx.map (fun (a,i) => (i,a.mode))

private theorem keys (xs : List (RoutineArgument × Nat)) (ss : List Slot)
    (f : RoutineArgument × Nat → Option Slot)
    (shape : ∀ a i s, f (a,i) = some s → s.key = (i,a.mode))
    (built : xs.mapM f = some ss) :
    ss.map Slot.key = xs.map (fun (a,i) => (i,a.mode)) := by
  induction xs generalizing ss with
  | nil => simp at built; simp [← built]
  | cons x xs ih =>
    obtain ⟨a,i⟩ := x
    rw [List.mapM_cons] at built
    cases h : f (a,i) with
    | none => simp [h] at built
    | some s =>
      cases tail : xs.mapM f with
      | none => simp [h,tail] at built
      | some rest =>
        simp [h,tail] at built
        subst ss
        simp [shape a i s h,ih rest tail]

/-- In either branch every slot retains its declaration index and mode.
In particular an OUT before the first input cannot shift that input
onto the placeholder during body projection. -/
theorem Routed.keys (h : Routed call concrete slots) :
    slots.map Slot.key = positions r := by
  cases h with
  | ordinary p a ord routed =>
    unfold slots? at routed
    refine ProcedureSlots.keys _ _ _ ?_ routed
    intro arg i s built
    simp [guard,Option.bind_eq_some_iff,Alternative.failure] at built
    obtain ⟨_,_,_,_,_,rfl⟩ := built
    rfl
  | packed x routed _ _ =>
    unfold packedSlots? at routed
    refine ProcedureSlots.keys _ _ _ ?_ routed
    intro arg i s built
    simp [guard,Option.bind_eq_some_iff,Alternative.failure] at built
    obtain ⟨_,_,h|h⟩ := built
    all_goals obtain ⟨_,_,_,_,rfl⟩ := h; rfl

theorem Routed.ordered (h : Routed call concrete slots) :
    slots.map Slot.position = List.range r.arguments.length := by
  have k := congrArg (List.map Prod.fst) h.keys
  simp only [positions,List.map_map,Function.comp_def,Slot.key] at k
  exact k.trans ((List.zipIdx_map_snd 0 r.arguments).trans List.range_eq_range'.symm)

structure Descriptor (concrete : Routine) (types : List ScalarType) (flags : List Bool)
    (call : Call r source) where
  procedure : (r.result == .procedure) = true
  positional : call.cmd.namedArguments = []
  slots : List Slot
  routed : Routed call concrete slots
  inputs : (body slots).map Slot.type = types
  nulls : (body slots).map Slot.isNull = flags
  fields : List OutputColumn
  declared : outputColumns? concrete = some fields
  outputs : (result slots).map Slot.type = fields.map (·.type.base)

variable {concrete : Routine} {types : List ScalarType} {flags : List Bool}

theorem Descriptor.once (c : Descriptor concrete types flags call) :
    (c.slots.map Slot.position).Nodup := c.routed.ordered ▸ List.nodup_range

theorem Descriptor.covers (c : Descriptor concrete types flags call) (i : Nat) :
    i ∈ c.slots.map Slot.position ↔ i < r.arguments.length := by
  rw [c.routed.ordered,List.mem_range]

theorem Descriptor.width (c : Descriptor concrete types flags call) :
    types.length = flags.length ∧ c.fields.length = (result c.slots).length := by
  have h := congrArg List.length c.outputs
  simp [← c.inputs,← c.nulls] at h ⊢
  exact h.symm

def descriptor? (concrete : Routine) (types : List ScalarType) (flags : List Bool)
    (slots : List Slot) (routed : Routed call concrete slots) :
    Option (Descriptor concrete types flags call) := do
  if proc : r.result == .procedure then
    if pos : call.cmd.namedArguments = [] then
      match declared : outputColumns? concrete with
      | some fields =>
        if ok : (body slots).map Slot.type = types ∧ (body slots).map Slot.isNull = flags ∧
            (result slots).map Slot.type = fields.map (·.type.base) then
          return ⟨proc,pos,slots,routed,ok.1,ok.2.1,fields,declared,ok.2.2⟩
        none
      | none => none
  none

structure Certificate (d : Decision call) where
  concrete : Routine
  types : List ScalarType
  flags : List Bool
  descriptor : Descriptor concrete types flags call
  sent : d.inputs = some (types,flags)
  specialized : invocationRoutine r (some types) false = .ok concrete

theorem Certificate.ready (c : Certificate d) : d.issue = none := by
  apply d.ready.mpr
  simp [c.sent]

theorem Certificate.unique (x y : Certificate d) :
    x.types = y.types ∧ x.flags = y.flags ∧ x.descriptor.fields = y.descriptor.fields := by
  obtain ⟨ts,fs⟩ := Prod.mk.inj (Option.some.inj (x.sent.symm.trans y.sent))
  have spec := x.specialized
  rw [ts] at spec
  have inst := Except.ok.inj (spec.symm.trans y.specialized)
  have cols := x.descriptor.declared
  have same := congrArg outputColumns? inst
  exact ⟨ts,fs,Option.some.inj (cols.symm.trans (same.trans y.descriptor.declared))⟩

def certify? (d : Decision call) : Option (Certificate d) := do
  if pos : call.cmd.namedArguments = [] then
    guard (r.result == .procedure)
    match hd : d with
    | .matched _ _ _ p (.execute a) =>
      match routed : slots? a with
      | some ss =>
        let c ← descriptor? a.concrete a.inputs a.flags ss
          (Routed.ordinary p a (TargetCall.positional p pos) routed)
        return ⟨_,_,_,c,congrArg Decision.inputs hd,a.specialized⟩
      | none => none
    | .expanded _ _ x =>
      match routed : packedSlots? x with
      | some ss =>
        let c ← descriptor? x.packed.instance_ x.packed.types (expandedNulls call) ss
          (Routed.packed x routed x.nonempty x.shape.2)
        return ⟨_,_,_,c,congrArg Decision.inputs hd,x.packed.accepted⟩
      | none => none
    | _ => none
  else none

def Certificate.report (c : Certificate d) : Json :=
  let desc := c.descriptor
  Json.mkObj [("slotTypes",toJson (desc.slots.map fun s => UnknownArguments.label s.type)),
    ("slotNulls",toJson (desc.slots.map Slot.isNull)),
    ("bodyPositions",toJson ((body desc.slots).map Slot.position)),
    ("resultPositions",toJson ((result desc.slots).map Slot.position)),
    ("fields",toJson (desc.fields.map fun f =>
      Json.mkObj [("name",toJson f.name),("type",toJson (UnknownArguments.label f.type.base))]))]

end SQLean.RoutineContract.ProcedureSlots
