import SQLean.RoutineContract.PolymorphicObligation

/-! A single SELECT that copies input cells can be checked before choosing
an argument vector. Every result is either a cell of the same declared
type or a stock literal. The theorem below quantifies over arbitrary
resolved carriers and descriptors, independent of the finite call replay. -/
namespace SQLean.RoutineContract.SQLPolymorphicProjection
open Advanced SymbolicBody
open Lean (Json toJson)

variable {r : Routine} {σ : DataType → Type} {t : DataType}
  {e : Advanced.Expr} {items : List Advanced.SelectItem} {ts : List DataType}

/-- Constructors can depend on the existence of an array type and on the
rank of the selected elements. Do not discharge those obligations here. -/
def simple : Slot r e t → Bool
  | .arg .. | .text .. | .nullInt | .branch .. => true
  | .array .. => false

def supported : {xs : List Advanced.SelectItem} → {ys : List DataType} → Program r xs ys → Bool
  | _,_,.nil => true
  | _,_,.cons x xs => simple x && supported xs

inductive Origin (f : Frame r σ) : Cell σ → Prop where
  | input {t : DataType} (found : (inputs r)[i]? = some t) :
      Origin f ⟨t,.atom (f.read i t found)⟩
  | literal (s : String) :
      Origin f ⟨⟨.text,[]⟩,.atom (some (f.text s))⟩
  | nullInt : Origin f ⟨⟨.int,[]⟩,.atom none⟩

theorem origin (s : Slot r e t) (ok : simple s = true) (f : Frame r σ) :
    Origin f ⟨t,s.value f⟩ := by
  cases s with
  | arg _ _ found => exact .input found
  | text str => exact .literal str
  | nullInt => exact .nullInt
  | array => contradiction
  | branch p =>
    by_cases h : p.testValue f = some true
    · simp only [Slot.value,Branch.value,h,ite_true]; exact .input p.onTrue.found
    · simp only [Slot.value,Branch.value,h,ite_false]; exact .input p.otherwise.found

theorem origins (p : Program r items ts) (ok : supported p = true) (f : Frame r σ) :
    ∀ c ∈ p.run f, Origin f c := by
  induction p with
  | nil => simp [Program.run]
  | cons x xs ih =>
    simp only [supported,Bool.and_eq_true] at ok
    obtain ⟨hx,hxs⟩ := ok
    intro c hc
    rcases List.mem_cons.mp hc with rfl | mem
    · exact origin x hx f
    · exact ih hxs c mem

structure Witness (r : Routine) where
  body : SymbolicBody.Witness r
  checked : supported body.targets = true
  behavior : FunctionBehavior
  properties : functionBehavior r = .ok behavior
  descriptor : anonymousSqlRecord r = false

/-- The flags describe the actual cells after defaults, common type
coercions and packing. A SQL NULL differs from a non-null composite all
of whose attributes are NULL. -/
structure Call (r : Routine) (σ : DataType → Type) extends Frame r σ where
  flags : List Bool
  width : flags.length = (inputArgs r).length
  consistent : ∀ i t (found : (inputs r)[i]? = some t),
    flags[i]? = some (read i t found).isNone

theorem Call.hasNull (f : Call r σ) : f.flags.contains true = true ↔
    ∃ (i : Nat) (t : DataType) (found : (inputs r)[i]? = some t), f.read i t found = none := by
  rw [List.contains_iff_mem, List.mem_iff_getElem?]
  constructor
  · rintro ⟨i,hi⟩
    have bound : i < (inputs r).length := by
      simpa [inputs,f.width] using List.getElem?_eq_some_iff.mp hi |>.choose
    have found := List.getElem?_eq_getElem bound
    exact ⟨i,_,found,Option.isNone_iff_eq_none.mp (Option.some.inj ((f.consistent i _ found).symm.trans hi))⟩
  · rintro ⟨i,t,found,null⟩
    exact ⟨i,by rw [f.consistent i t found,null]; rfl⟩

def Witness.action (w : Witness r) (f : Call r σ) : NullInputAction :=
  if r.result != .procedure && w.behavior.strict && f.flags.contains true then
    if effectiveResult r matches .setOf _ then .returnEmptySet else .returnNull
  else .enterBody

theorem Witness.functionAction (w : Witness r) (f : Call r σ) (fn : (r.result != .procedure) = true) :
    nullInputAction? r f.flags = some (w.action f) := by
  simp [action,nullInputAction?,guard,fn,f.width,w.properties,Except.toOption]
  split <;> first | rfl | simp_all

theorem Witness.procedureAction (w : Witness r) (f : Call r σ) (proc : r.result = .procedure) :
    w.action f = .enterBody := by
  rw [action,proc]; rfl

def visible (r : Routine) (xs : List (Cell σ)) :=
  if discardResult r then [] else xs

/-- For each resolved call that enters the body, the typed SELECT
produces a unique row, with no conversion of any forwarded input. The
result descriptor agrees slot for slot under any type substitution,
including named rows, arrays and domains. A procedure without OUT or
INOUT parameters discards its one internal row. -/
theorem Witness.project (w : Witness r) (f : Call r σ) {α : Type} (resolve : DataType → α) :
    ∃ row, Row f.toFrame w.body.items row ∧
      (∀ other, Row f.toFrame w.body.items other → row = other) ∧
      (∀ c ∈ row, Origin f.toFrame c) ∧
      (visible r row).map (fun c => resolve c.fst) = (OutputShape.outputTypes r).map resolve := by
  obtain ⟨valid,types⟩ := w.body.targets.correct f.toFrame
  refine ⟨_,valid,fun _ other => valid.unique other,origins _ w.checked _,?_⟩
  have exactTypes := w.body.fit
  rw [← exactTypes]
  unfold visible
  split
  · rfl
  · simpa only [List.map_map, Function.comp_def] using congrArg (List.map resolve) types

structure Certificate (source : String) (stmt : Advanced.Statement) where
  binding : PolymorphicObligation.Certificate source stmt
  proof : Witness binding.routine
  outputs : (OutputShape.outputTypes binding.routine).mapM OutputShape.shape? = some binding.program.results

private theorem shapeMap {types : List DataType} {ys : List OutputShape.Shape}
    (h : types.mapM OutputShape.shape? = some ys) :
    types.map OutputShape.shape? = ys.map some := by
  induction types generalizing ys with
  | nil => simp at h; simp [← h]
  | cons t ts ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at h
    obtain ⟨_,first,_,rest,rfl⟩ := h
    simp [first,ih rest]

/-- Each shape in the published result list comes from the corresponding
visible cell. No shape is inferred from an example invocation. -/
theorem Certificate.projectedShapes (c : Certificate source stmt)
    (f : Call c.binding.routine σ) :
    ∃ row, Row f.toFrame c.proof.body.items row ∧
      (visible c.binding.routine row).map (fun cell => OutputShape.shape? cell.fst) =
        c.binding.program.results.map some := by
  obtain ⟨row,h,_,_,types⟩ := c.proof.project f OutputShape.shape?
  exact ⟨row,h,types.trans (shapeMap c.outputs)⟩

def certify? (source : String) (stmt : Advanced.Statement) : Option (Certificate source stmt) := do
  let binding ← PolymorphicObligation.certify? source stmt
  let r := binding.routine
  guard (r.schema.all (· == "public") && r.properties.all fun p =>
    p matches .strict _ | .volatility _ | .cost _ | .rows _)
  let body ← SymbolicBody.certify r
  if ok : supported body.targets = true ∧ anonymousSqlRecord r = false ∧
      (OutputShape.outputTypes r).mapM OutputShape.shape? = some binding.program.results then
    match properties : functionBehavior r with
    | .ok behavior => return ⟨binding,⟨body,ok.1,behavior,properties,ok.2.1⟩,ok.2.2⟩
    | _ => none
  else none

def conditions := [
  "The selected PostgreSQL 16.15 SQL routine is installed. Resolution, evaluation, default substitution, compatible coercions, variadic packing and type checks at SQL function entry have succeeded. Anonymous record arrays and other pseudo-type results are excluded.",
  "The entered SELECT uses the resolved argument cells and stock literal types and collations. STRICT can skip the body. This judgment supplies no specific argument vector, call result or registration evidence."]

def Certificate.report (c : Certificate source stmt) : Json :=
  let r := c.binding.routine
  Json.mkObj [("scope","all-admissible-frames"),("strict",toJson c.proof.behavior.strict),
    ("procedure",toJson (r.result == .procedure)),("discarded",toJson (discardResult r)),
    ("setReturning",toJson (effectiveResult r matches .setOf _)),
    ("operations",toJson c.proof.body.targets.tokens),
    ("inputs",toJson (c.binding.formal.map OutputShape.label)),
    ("outputs",toJson (c.binding.program.results.map OutputShape.label))]

end SQLean.RoutineContract.SQLPolymorphicProjection
