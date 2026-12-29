import SQLean.RoutineContract.SQLPolymorphicContainers

/-! SQL input frames for array editing, text conversion and indexed record
scans. A frame retains physical dimensions. Editing a vector, displaying
all cells and reading a single subscript require different views of it. -/
namespace SQLean.RoutineContract.SQLPolymorphicFrames
open Advanced OutputShape ContainerBody
open SQLPolymorphicContainers (Storage Arity)
open Lean (Json toJson)

variable {r : Routine} {σ : Bool → Type} {b : Bool} {α : Type} {s : Shape}

inductive View where
  | edits
  | strings
  deriving DecidableEq

def View.name : View → String
  | .edits => "ordinary-vectors"
  | .strings => "stock-text-conversions"

/-- An empty array has no dimensions. Nonempty vectors keep their actual
lower bound on both append and prepend. A text join visits the full
row-major buffer and drops the NULL cells before inserting delimiters. -/
def linear (a : Storage α) : ContainerBody.Vector α :=
  ⟨match a.axes with | [] => 1 | (lo,_) :: _ => lo, a.cells⟩

theorem linear_exact (a : Storage α) (h : a.axes.length ≤ 1) :
    linear a = a.vector := by
  cases e : a.axes with
  | nil =>
    have z : a.cells = [] := List.length_eq_zero_iff.mp (by simpa [e] using a.size)
    simp [linear,Storage.vector,e,z,ContainerBody.Vector.empty]
  | cons head rest =>
    cases rest with
    | nil => simp [linear,Storage.vector,e]
    | cons _ _ => simp [e] at h

structure Frame (r : Routine) (σ : Bool → Type) (view : View) extends ContainerBody.Frame r σ where
  storage : {b : Bool} → Ref r (.array b) → Option (Storage (σ b))
  packed : ∀ {b : Bool} (a : Ref r (.array b)), read a = (storage a).map linear
  editable : view = .edits → ∀ {b : Bool} (a : Ref r (.array b)) (v : Storage (σ b)),
    storage a = some v → v.axes.length ≤ 1

variable {view : View}

theorem Frame.vector (f : Frame r σ .edits) (a : Ref r (.array b)) :
    f.read a = (f.storage a).map Storage.vector := by
  rw [f.packed]
  cases h : f.storage a with
  | none => rfl
  | some v => simp only [Option.map_some,linear_exact v (f.editable rfl a v h)]; rfl

theorem Frame.push (f : Frame r σ .edits) (a : Ref r (.array b)) (x : Scalar r b) (front : Bool) :
    (ArrayExpr.push front x a).run f.toFrame =
      some (ContainerBody.push front (x.run f.toFrame) ((f.storage a).map Storage.vector)) := by
  simp only [ArrayExpr.run, f.vector]

theorem Frame.concat (f : Frame r σ .edits) (x y : ArrayExpr r b)
    (hx : x.run f.toFrame = some u) (hy : y.run f.toFrame = some v) :
    ((Target.cat x y).run f.toFrame).map ContainerBody.Vector.cells = some (u.cells ++ v.cells) := by
  rw [Target.run,hx,hy]
  exact concat_cells u v

theorem Frame.join (f : Frame r σ .strings) (a : Ref r (.array b)) (sep : Ref r .text)
    (xs : Storage (σ b)) (delim : String) (ha : f.storage a = some xs) (hd : f.read sep = some delim) :
    (Target.join a sep).run f.toFrame =
      some (String.intercalate delim (xs.cells.filterMap (·.map (f.display b)))) := by
  rw [Target.run,f.packed,ha,hd]; rfl

theorem Frame.quoteNull (f : Frame r σ .strings) (a : Ref r (.elem b)) (left : Ref r .text)
    (sep : String) (fallback : Option String) (ha : f.read a = none) :
    (Target.quote left fallback sep a).run f.toFrame =
      ((show Option String from f.read left) <|> fallback).map (fun t => t ++ sep ++ "NULL") := by
  rw [Target.run,ha]; rfl

theorem Frame.quotePresent (f : Frame r σ .strings) (a : Ref r (.elem b)) (left : Ref r .text)
    (sep : String) (fallback : Option String) (ha : f.read a = some v) :
    (Target.quote left fallback sep a).run f.toFrame =
      ((show Option String from f.read left) <|> fallback).map
        (fun t => t ++ sep ++ quoteNullable (some (f.asText b v))) := by
  rw [Target.run,ha]; rfl

/-- The omitted value has already been inserted at call resolution.
An explicit NULL never triggers substitution of a default. -/
theorem Frame.prefixText (f : Frame r σ .strings) (a : Ref r (.elem b)) (lead : String) :
    (Target.prefixText lead a).run f.toFrame =
      (f.read a).map (fun v => lead ++ f.asText b v) := by
  rw [Target.run]
  cases f.read a <;> rfl

private def scalarInput : Scalar r b → Bool
  | .arg _ => true
  | _ => false

private def operand : ArrayExpr r b → Bool
  | .arg _ => true
  | .push _ x _ => scalarInput x
  | .make x xs => (x :: xs).all scalarInput

def supported : View → Target r s → Bool
  | .edits, .vector x => operand x
  | .edits, .cat x y => operand x && operand y
  | .strings, .prefixText .. | .strings, .quote .. | .strings, .join .. => true
  | _, _ => false

structure Single (r : Routine) where
  view : View
  cells : ContainerBody.Witness r
  operations : cells.program.all (fun p => supported view p.snd) = true
  declared : anonymousSqlRecord r = false

def Single.row (p : Single r) (f : Frame r σ p.view) :=
  execute f.toFrame p.cells.program

theorem Single.total (p : Single r) (v : Binding r) (f : Frame r σ p.view) :
    Row f.toFrame p.cells.shape.items (p.row f) ∧
    (∀ other, Row f.toFrame p.cells.shape.items other → other = p.row f) ∧
    (p.row f).map Sigma.fst = p.cells.shape.shapes ∧
    Targets v p.cells.shape.items (p.cells.shape.shapes.map v.resolve) := by
  refine ⟨(row_iff _ _ _).mpr ?_,?_,?_,p.cells.shape.typed v⟩
  · rw [p.cells.extracted]; rfl
  · intro other proof
    have h := (row_iff _ _ _).mp proof
    rw [p.cells.extracted] at h
    exact (Option.some.inj h).symm
  · simpa [row,execute,List.map_map,Function.comp_def] using p.cells.fit

/-! A caller-selected record descriptor is checked positionally. The number
of rows comes from the first dimension. A single subscript on a higher
rank array reads NULL, even if the buffer contains non-NULL cells. -/

def lower (a : Storage α) : Int :=
  match a.axes with
  | [] => 1
  | (lo,_) :: _ => lo

def indexed (a : Storage α) : List (Int × Option α) :=
  (List.range (Arity.one.count a.axes)).map fun (i : Nat) => (lower a + (i : Int),a.offset .one i)

theorem indexed_count (a : Storage α) :
    (indexed a).length = Arity.one.count a.axes := by simp [indexed]

theorem indexed_cell (a : Storage α) (i : Nat) (h : i < Arity.one.count a.axes) :
    (indexed a)[i]? = some (lower a + i, a.vector.index (lower a + i)) := by
  have atIndex : (List.range (Arity.one.count a.axes))[i]? = some i := by simp [h]
  simp only [indexed,List.getElem?_map,atIndex,Option.map_some]
  by_cases rank : a.axes.length = 1
  · cases e : a.axes with
    | nil => simp [e] at rank
    | cons head rest =>
      cases rest with
      | nil =>
        simp only [Storage.offset,Arity.width,rank,↓reduceIte]
        rcases head with ⟨lo,n⟩
        simp [lower,e,a.vectorOffset e]
      | cons _ _ => simp [e] at rank
  · simp [Storage.wrongRank _ rank, Storage.offset,Arity.width,rank]

theorem indexed_high_rank (a : Storage α) (rank : 1 < a.axes.length) :
    ∀ pair ∈ indexed a, pair.snd = none := by
  intro pair mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  simp [Storage.offset,Arity.width,Nat.ne_of_gt rank]

structure Records (r : Routine) where
  body : GuardedBody.Certificate r
  array : Ref r (.array body.family)
  selected : body.action = .scan array true
  caller : anonymousSqlRecord r = true
  set : (effectiveResult r matches .setOf _) = true

theorem Records.outputs (p : Records r) : p.body.shape.outputs = [.int,.elem p.body.family] := by
  rw [← p.body.fit,p.selected]; rfl

def Records.rows (p : Records r) (f : SQLPolymorphicContainers.Frame r σ) : List (List (Result σ)) :=
  ((f.storage p.array).map indexed |>.getD []).map fun (i,x) =>
    [⟨.int,some (Int32.ofInt i)⟩,⟨.elem p.body.family,x⟩]

theorem Records.atIndex (p : Records r) (f : SQLPolymorphicContainers.Frame r σ)
    (a : Storage (σ p.body.family)) (found : f.storage p.array = some a)
    (i : Nat) (inRange : i < Arity.one.count a.axes)
    (below : -2^31 ≤ lower a + i) (above : lower a + i < 2^31) :
    ∃ n : Int32, n.toInt = lower a + i ∧ (p.rows f)[i]? =
      some [⟨.int,some n⟩,⟨.elem p.body.family,a.vector.index n.toInt⟩] := by
  refine ⟨_,Int32.toInt_ofInt_of_le below above,?_⟩
  rw [Records.rows,found,Option.map_some,Option.getD_some,List.getElem?_map,
    indexed_cell _ _ inRange,Int32.toInt_ofInt_of_le below above]
  rfl

theorem Records.required (p : Records r) (v : Binding r) : p.body.shape.need.holds v := by
  rw [← p.body.condition,p.selected]; trivial

theorem Records.total (p : Records r) (v : Binding r) (f : SQLPolymorphicContainers.Frame r σ) :
    Guarded.Results v p.body.shape.cols p.body.shape.items [.int32,v.element p.body.family] ∧
    ∀ rows, List.Perm rows (p.rows f) →
      rows.length = ((f.storage p.array).map (fun a => Arity.one.count a.axes)).getD 0 ∧
      ∀ row ∈ rows, row.map Sigma.fst = p.body.shape.outputs := by
  have typed := p.body.shape.typed v (p.required v)
  rw [p.outputs] at typed
  refine ⟨typed,?_⟩
  intro rows perm
  constructor
  · rw [perm.length_eq]
    unfold Records.rows
    rw [List.length_map]
    cases f.storage p.array with
    | none => rfl
    | some a => exact indexed_count a
  intro row mem
  obtain ⟨⟨i,x⟩,_,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp mem)
  rw [p.outputs]; rfl

theorem Records.descriptor (p : Records r) (a : PolymorphicObligation.Actual (.guarded p.body)) :
    a.record = some [.int32,a.binding.element p.body.family] := by
  rw [a.descriptor p.caller,PolymorphicObligation.Program.results,p.outputs]; rfl

inductive Plan (r : Routine) where
  | single (p : Single r)
  | records (p : Records r)

def Plan.program : Plan r → PolymorphicObligation.Program r
  | .single p => .container p.cells
  | .records p => .guarded p.body

def Plan.Input (σ : Bool → Type) : Plan r → Type
  | .single p => Frame r σ p.view
  | .records _ => SQLPolymorphicContainers.Frame r σ

def Plan.frame : (p : Plan r) → p.Input σ → ContainerBody.Frame r σ
  | .single _, f => f.toFrame
  | .records _, f => f.toFrame

/-- Test the actual arguments after variadic packing. A NULL element
of a present array never marks the whole array as NULL. -/
def Plan.flags (p : Plan r) (f : p.Input σ) :=
  (List.range (inputArgs r).length).map fun i =>
    match h : slotShape r i with
    | some _ => ((p.frame f).read ⟨i,h⟩).isNone
    | none => false

theorem Plan.hasNull (p : Plan r) (f : p.Input σ) :
    (p.flags f).contains true = true ↔ ∃ (s : Shape) (a : Ref r s), (p.frame f).read a = none := by
  rw [List.contains_iff_mem,flags,List.mem_map]
  constructor
  · rintro ⟨i,_,null⟩
    split at null
    · rename_i s h
      exact ⟨s,⟨i,h⟩,Option.isNone_iff_eq_none.mp null⟩
    · contradiction
  · rintro ⟨s,⟨i,found⟩,null⟩
    refine ⟨i,List.mem_range.mpr ?_,?_⟩
    · apply Nat.lt_of_not_ge
      intro outside
      simp [slotShape,List.getElem?_eq_none outside] at found
    · split
      · rename_i t h
        have eq := Option.some.inj (h.symm.trans found)
        subst t
        exact Option.isNone_iff_eq_none.mpr null
      · rename_i h
        rw [found] at h; contradiction

def Plan.rows : (p : Plan r) → p.Input σ → List (List (Result σ))
  | .single p, f => [p.row f]
  | .records p, f => p.rows f

theorem Plan.typed (p : Plan r) (v : Binding r) (f : p.Input σ) :
    PolymorphicObligation.Specialized v p.program (.ok (p.program.results.map v.resolve)) ∧
    ∀ row ∈ p.rows f, row.map Sigma.fst = p.program.results := by
  cases p with
  | single p =>
    have cert := p.total v f
    refine ⟨.container p.cells cert.2.2.2,?_⟩
    intro row mem
    have eq : row = p.row f := List.mem_singleton.mp mem
    subst row
    exact cert.2.2.1
  | records p =>
    exact ⟨.guarded p.body (p.body.shape.typed v (p.required v)),
      ((p.total v f).2 _ (List.Perm.refl _)).2⟩

def Plan.scope : Plan r → String
  | .single p => p.view.name
  | .records _ => "indexed-record"

def Plan.operations : Plan r → List Json
  | .single p => p.cells.program.map fun x => x.snd.token
  | .records p => [p.body.action.token]

structure Certificate (source : String) (stmt : Advanced.Statement) where
  binding : PolymorphicObligation.Certificate source stmt
  plan : Plan binding.routine
  compiled : binding.program = plan.program
  behavior : FunctionBehavior
  properties : functionBehavior binding.routine = .ok behavior
  function : (binding.routine.result != .procedure) = true

variable {source : String} {stmt : Advanced.Statement}

/-- The body judgment computes the result for a resolved frame. It
does not discharge the obligations of an as-yet unidentified caller. -/
theorem Certificate.typed (w : Certificate source stmt) (v : Binding w.binding.routine)
    (f : w.plan.Input σ) :
    PolymorphicObligation.Specialized v w.binding.program (.ok (w.binding.program.results.map v.resolve)) ∧
    ∀ row ∈ w.plan.rows f, row.map (fun c => v.resolve c.fst) =
      w.binding.program.results.map v.resolve := by
  rw [w.compiled]
  have proof := w.plan.typed v f
  refine ⟨proof.1,?_⟩
  intro row mem
  rw [← proof.2 row mem,List.map_map]
  rfl

def Certificate.action (w : Certificate source stmt) (flags : List Bool) : NullInputAction :=
  if w.behavior.strict && flags.contains true then
    if effectiveResult w.binding.routine matches .setOf _ then .returnEmptySet else .returnNull
  else .enterBody

theorem Certificate.entry (w : Certificate source stmt) (flags : List Bool)
    (width : flags.length = (inputArgs w.binding.routine).length) :
    nullInputAction? w.binding.routine flags = some (w.action flags) := by
  simp [Certificate.action,nullInputAction?,guard,w.function,width,w.properties,Except.toOption]
  split <;> first | rfl | simp_all

theorem Certificate.bypass (w : Certificate source stmt) (f : w.plan.Input σ) :
    nullInputAction? w.binding.routine (w.plan.flags f) ≠ some .enterBody ↔
    w.behavior.strict = true ∧ ∃ (s : Shape) (a : Ref w.binding.routine s), (w.plan.frame f).read a = none := by
  rw [w.entry _ (by simp [Plan.flags]),← w.plan.hasNull f]
  unfold action
  split <;> simp_all
  split <;> simp

private def plan? (r : Routine) (program : PolymorphicObligation.Program r) :
    Option {p : Plan r // program = p.program} := do
  match h : program with
  | .container cells =>
    if declared : anonymousSqlRecord r = false then
      if ok : cells.program.all (fun p => supported .edits p.snd) = true then
        return ⟨.single ⟨.edits,cells,ok,declared⟩,h⟩
      if ok : cells.program.all (fun p => supported .strings p.snd) = true then
        return ⟨.single ⟨.strings,cells,ok,declared⟩,h⟩
      none
    else none
  | .guarded body =>
    if caller : anonymousSqlRecord r = true ∧ (effectiveResult r matches .setOf _) = true then
      match sel : body.action with
      | .scan array true => return ⟨.records ⟨body,array,sel,caller.1,caller.2⟩,h⟩
      | _ => none
    else none
  | _ => none

def certify? (source : String) (stmt : Advanced.Statement) : Option (Certificate source stmt) := do
  let binding ← PolymorphicObligation.certify? source stmt
  let r := binding.routine
  guard (r.schema.all (· == "public") && r.arguments.all (fun a => a.name.all exactIdentifier) &&
    r.properties.all fun p => p matches .strict _ | .volatility _ | .cost _ | .rows _)
  if fn : (r.result != .procedure) = true then
    let plan ← plan? r binding.program
    match properties : functionBehavior r with
    | .ok behavior => return ⟨binding,plan.val,plan.property,behavior,properties,fn⟩
    | _ => none
  else none

def Certificate.conditions (w : Certificate source stmt) := [
  "The installed SQL function has a legal PostgreSQL 16.15 binding after defaults, coercions, variadic packing and argument evaluation. Scalar elements have ordinary stock array types. Stock operations are unshadowed, collations compatible, and bounds and sizes representable. STRICT can bypass entry.",
  match w.plan with
  | .single p =>
    match p.view with
    | .edits => "Entered array edits require NULL, empty or one-dimensional arrays. No vectors or domains over arrays. Higher ranks need a separate runtime shape check."
    | .strings => "Text casts and element output functions must succeed. A join displays non-NULL cells in storage order across all dimensions. An explicit NULL does not insert a default."
  | .records _ => "The caller must supply an anonymous record descriptor with integer then the resolved scalar element, without type modifiers. Index bounds fit int4. Generated rows are unordered.",
  "Registration, call resolution and execution are separate from this body judgment."]

def Certificate.report (w : Certificate source stmt) : Json :=
  let r := w.binding.routine
  Json.mkObj [("scope",toJson w.plan.scope),("strict",toJson w.behavior.strict),
    ("setReturning",toJson (effectiveResult r matches .setOf _ | .table _)),
    ("callerRecord",toJson (anonymousSqlRecord r)),("operations",toJson w.plan.operations),
    ("inputs",toJson (w.binding.formal.map OutputShape.label)),
    ("outputs",toJson (w.binding.program.results.map OutputShape.label))]

end SQLean.RoutineContract.SQLPolymorphicFrames
