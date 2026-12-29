import SQLean.RoutineContract.SQLPolymorphicContainers

/-! A type-dependent SELECT is checked for a set of stock substitutions.
The operator is checked at each declared element type, independently of any
example call. Arithmetic limits affect execution even on a typed input.
The separate invocation obligation retains the concrete caller's work. -/
namespace SQLean.RoutineContract.SQLPolymorphicOperators
open Advanced SelectContract OutputShape ContainerBody GuardedBody
open Lean (Json toJson)
open SQLPolymorphicContainers (Storage)

variable {r : Routine} {σ : Bool → Type} {b : Bool} {α : Type}

def stock : List ScalarType :=
  [.smallInt, .int32, .int64, .numeric [], .real, .doublePrecision, .text, .date, .bool]

def usesRange (formal : List Shape) (b : Bool) : Bool :=
  formal.any fun s => s == .range b || s == .multi b

/-- Restrict to the stock subtypes for which the modeled catalog contains
both a range and a multirange. The binding proof separately checks linkage. -/
def canLink (t : ScalarType) := [ScalarType.int32, .int64, .numeric [], .date].contains t

def admitted (formal : List Shape) (a : Action r b) : List ScalarType :=
  stock.filter fun t =>
    (!usesRange formal b || canLink t) && a.need.test (fun _ => t)

theorem admitted_iff (v : Binding r) (formal : List Shape) (a : Action r b) :
    v.element b ∈ admitted formal a ↔
      v.element b ∈ stock ∧ (usesRange formal b = true → canLink (v.element b) = true) ∧
      a.need.holds v := by
  have axis : a.need.predicate (fun _ => v.element b) ↔ a.need.holds v := by
    cases a <;> rfl
  rw [admitted, List.mem_filter, Bool.and_eq_true, Guarded.Need.test, decide_eq_true_eq, axis]
  cases usesRange formal b <;> simp

/-- Every supported action has an int4 operator witness. This is a
non-vacuity check for the operator guard, not an invocation claim. -/
theorem int4 (formal : List Shape) (a : Action r b)
    (h : a.need.test (fun _ => .int32) = true) : ScalarType.int32 ∈ admitted formal a := by
  apply List.mem_filter.mpr
  refine ⟨by simp [stock],?_⟩
  simp [h,show canLink .int32 = true from rfl]

/-- Sum, offset, assignment, comparison or aggregate. No generator row
is exposed directly. A target-list record must have declared fields. -/
structure Certificate (source : String) (stmt : Advanced.Statement) where
  binding : PolymorphicObligation.Certificate source stmt
  body : GuardedBody.Certificate binding.routine
  compiled : binding.program = .guarded body
  operator : body.action.need ≠ .none
  covered : ScalarType.int32 ∈ admitted binding.formal body.action
  descriptor : anonymousSqlRecord binding.routine = false
  behavior : FunctionBehavior
  properties : functionBehavior binding.routine = .ok behavior

variable {source : String} {stmt : Advanced.Statement}

def Certificate.accepts (w : Certificate source stmt) (v : Binding w.binding.routine) : Prop :=
  v.element w.body.family ∈ admitted w.binding.formal w.body.action

theorem Certificate.requirement (w : Certificate source stmt) (v : Binding w.binding.routine)
    (ok : w.accepts v) : w.binding.program.requires v := by
  rw [w.compiled,PolymorphicObligation.Program.requires,← w.body.condition]
  exact ((admitted_iff v _ _).mp ok).2.2

/-- The inferred operator type, the result descriptor of the unresolved
caller and every row of the entered SELECT agree for each admitted binding.
Scalar operations here denote successful evaluation only. -/
theorem Certificate.typed (w : Certificate source stmt) (v : Binding w.binding.routine)
    (ok : w.accepts v) (o : Operations w.binding.routine σ) :
    PolymorphicObligation.Specialized v w.binding.program (.ok (w.binding.program.results.map v.resolve)) ∧
    Guarded.Results v w.body.shape.cols w.body.shape.items (w.binding.program.results.map v.resolve) ∧
    ∀ rows, Rows w.body o rows → rows.length = 1 ∧
      ∀ row ∈ rows, row.map (fun c => v.resolve c.fst) = w.binding.program.results.map v.resolve := by
  have spec := PolymorphicObligation.specialize w.binding.program v (w.requirement v ok)
  rw [w.compiled] at spec ⊢
  have legal := ((admitted_iff v _ _).mp ok).2.2
  refine ⟨spec,(w.body.total o v legal).1,?_⟩
  intro rows perm
  constructor
  · rw [perm.length_eq]
    have genuine := w.operator
    cases h : w.body.action <;> first | rfl | rw [h] at genuine; contradiction
  intro row mem
  have cols := (w.body.action.columns o row (perm.mem_iff.mp mem)).trans w.body.fit
  simpa only [List.map_map, Function.comp_def, PolymorphicObligation.Program.results] using
    congrArg (List.map v.resolve) cols

def Certificate.action (w : Certificate source stmt)
    (f : SQLPolymorphicContainers.Frame w.binding.routine σ) : NullInputAction :=
  if w.binding.routine.result != .procedure && w.behavior.strict && f.flags.contains true then
    if effectiveResult w.binding.routine matches .setOf _ then .returnEmptySet else .returnNull
  else .enterBody

theorem Certificate.entry (w : Certificate source stmt)
    (f : SQLPolymorphicContainers.Frame w.binding.routine σ) :
    (w.binding.routine.result = .procedure ∧ w.action f = .enterBody) ∨
    (w.binding.routine.result ≠ .procedure ∧
      nullInputAction? w.binding.routine f.flags = some (w.action f)) := by
  by_cases hp : w.binding.routine.result = .procedure
  · left; exact ⟨hp,by rw [action,hp]; rfl⟩
  right
  refine ⟨hp,?_⟩
  have active : (w.binding.routine.result != .procedure) = true := by
    cases e : w.binding.routine.result <;> first | rfl | contradiction
  simp [action,nullInputAction?,guard,active,f.width,w.properties,Except.toOption]
  split <;> first | rfl | simp_all

/-! Entered signed-integer arithmetic. The carrier uses mathematical
integers. Check each pg_catalog arithmetic step at its actual result width,
including the left child of a chain. A SQL NULL is still a successful cell. -/
inductive Width where
  | int2 | int4 | int8
  deriving DecidableEq

def Width.type : Width → ScalarType
  | .int2 => .smallInt
  | .int4 => .int32
  | .int8 => .int64

def Width.bound : Width → Int
  | .int2 => 32768
  | .int4 => 2147483648
  | .int8 => 9223372036854775808

def Width.fits (k : Width) (n : Option Int) : Bool :=
  n.all fun x => -k.bound ≤ x && x < k.bound

def Width.checked (k : Width) (n : Option Int) : Except String (Option Int) :=
  if k.fits n then .ok n else .error "22003"

theorem Width.overflow (k : Width) (n : Option Int) :
    k.checked n = .error "22003" ↔ ∃ x, n = some x ∧ (x < -k.bound ∨ k.bound ≤ x) := by
  cases n with
  | none => simp [checked,fits]
  | some x =>
    simp [checked,fits]
    omega

abbrev Signed (_ : Bool) := Int

def integerOps (f : SQLPolymorphicContainers.Frame r Signed) : Operations r Signed :=
  ⟨f.toFrame,fun _ => Int.add,fun _ x i => x + i,fun _ i => i,fun _ x y => decide (x < y),
    fun _ x y => x == y,fun _ => none⟩

def stages (f : SQLPolymorphicContainers.Frame r Signed) (a : Action r b) : List (Option Int) :=
  let value (x : Scalar r b) := x.run f.toFrame
  let shift (x : Scalar r b) (n : Nat) := (value x).map (· + (n : Int))
  match a with
  | .sum x y z =>
    let first := strictSum Int.add (value x) (value y)
    first :: z.toList.map (fun t => strictSum Int.add first (value t))
  | .shift x n => [shift x n]
  | .offsets x n y m => [shift x n, shift y m]
  | .assign _ n => [some n]
  | _ => []

def entered (k : Width) (f : SQLPolymorphicContainers.Frame r Signed) (a : Action r b) :
    Except String (List (List (Result Signed))) := do
  let _ ← (stages f a).mapM k.checked
  return a.run (integerOps f)

theorem stage_bounds (k : Width) (xs : List (Option Int)) :
    xs.mapM k.checked =
      if xs.all k.fits then .ok xs else (.error "22003" : Except String _) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,ih]
    cases h : k.fits x <;> cases hx : xs.all k.fits <;>
      simp [Width.checked,h,hx,Bind.bind,Except.bind,pure,Except.pure]

theorem integer_failure (k : Width) (f : SQLPolymorphicContainers.Frame r Signed) (a : Action r b) :
    entered k f a = .error "22003" ↔
      ∃ x, some x ∈ stages f a ∧ (x < -k.bound ∨ k.bound ≤ x) := by
  have : (stages f a).all k.fits = true ↔
      ¬ ∃ x, some x ∈ stages f a ∧ (x < -k.bound ∨ k.bound ≤ x) := by
    rw [List.all_eq_true]
    constructor
    · rintro all ⟨x,mem,h⟩
      have fits := all _ mem
      simp [Width.fits] at fits
      omega
    · intro clear x mem
      cases x with
      | none => rfl
      | some x =>
        have safe : ¬ (x < -k.bound ∨ k.bound ≤ x) := fun h => clear ⟨x,mem,h⟩
        simp [Width.fits]; omega
  unfold entered
  rw [stage_bounds]
  split
  · rename_i h
    simp [Bind.bind,Except.bind,pure,Except.pure,this.mp h]
  · rename_i h
    exact iff_of_true rfl (Classical.byContradiction fun hn => h (this.mpr hn))

/-- Input cells are already converted to the resolved type. For an int4
offset with an int2 left input, for example, the original signature guard
withholds admission because the operator produces int4. -/
theorem Certificate.signed (w : Certificate source stmt)
    (v : Binding w.binding.routine) (ok : w.accepts v) (k : Width)
    (element : v.element w.body.family = k.type)
    (f : SQLPolymorphicContainers.Frame w.binding.routine Signed) :
    (∃ x, some x ∈ stages f w.body.action ∧ (x < -k.bound ∨ k.bound ≤ x) ∧
      entered k f w.body.action = .error "22003") ∨
    (∃ row, entered k f w.body.action = .ok [row] ∧
      row.map (fun c => v.resolve c.fst) = w.binding.program.results.map v.resolve ∧
      v.element w.body.family = k.type) := by
  by_cases good : (stages f w.body.action).all k.fits = true
  · right
    obtain ⟨len,types⟩ := (w.typed v ok (integerOps f)).2.2 _ (List.Perm.refl _)
    obtain ⟨row,one⟩ := List.length_eq_one_iff.mp len
    refine ⟨row,?_,types row (by rw [one]; simp),element⟩
    unfold entered
    rw [stage_bounds,ite_eq_left good,one]; rfl
  · left
    have bad : entered k f w.body.action = .error "22003" := by
      unfold entered
      rw [stage_bounds, ite_eq_right good]; rfl
    obtain ⟨x,mem,out⟩ := (integer_failure k f w.body.action).mp bad
    exact ⟨x,mem,out,bad⟩

/-- The minimum aggregate is insensitive to the *number* of NULL inputs.
For a multidimensional array generate_subscripts still emits first-axis
indices, but the single subscript contributes only NULLs. -/
theorem minimum_scan (lt : α → α → Bool) (a : Storage α) :
    minimum lt (a.scan .one) = minimum lt a.vector.cells := by
  cases e : a.axes with
  | nil =>
    rw [a.missing .one (by rw [e]; exact Nat.zero_lt_succ _)]
    simp [SQLPolymorphicContainers.Storage.vector,e,Vector.empty]
  | cons axis tail =>
    cases tail with
    | nil =>
      rw [a.complete .one (by rw [e]; rfl)]
      simp [SQLPolymorphicContainers.Storage.vector,e]
    | cons y ys =>
      rw [a.partialRank .one (by rw [e]; simp [SQLPolymorphicContainers.Arity.width])]
      have nulls (n : Nat) : minimum lt (List.replicate n none) = none :=
        (minimum_present _ _).mpr fun x hx => (List.mem_replicate.mp hx).2
      rw [nulls]
      simp [SQLPolymorphicContainers.Storage.vector,e,Vector.empty,minimum]

/-- A non-null result of the MIN fold is one of the original cells, with
no smaller element. No uniqueness is asserted for collating ties. -/
structure Comparison (α : Type) where
  less : α → α → Bool
  irrefl : ∀ x, less x x = false
  reverse : ∀ x y, less x y = true → less y x = false
  trans : ∀ x y z, less x y = false → less y z = false → less x z = false

theorem Comparison.minimum (c : Comparison α) (xs : List (Option α))
    (h : GuardedBody.minimum c.less xs = some x) :
    some x ∈ xs ∧ ∀ y, some y ∈ xs → c.less y x = false := by
  have loop (ys : List (Option α)) (a : Option α)
      (eq : ys.foldl (extremum c.less false) a = some x) :
      some x ∈ a :: ys ∧ ∀ y, some y ∈ a :: ys → c.less y x = false := by
    induction ys generalizing a with
    | nil =>
      change a = some x at eq
      simp [eq,c.irrefl]
    | cons v ys ih =>
      rw [List.foldl_cons] at eq
      obtain ⟨mem,low⟩ := ih _ eq
      cases a with
      | none => simpa [extremum] using And.intro mem low
      | some a =>
        cases v with
        | none => simpa [extremum] using And.intro mem low
        | some v =>
          have lose (u v : α) (le : c.less v u = false) (least : c.less u x = false) :
              c.less v x = false := c.trans _ _ _ le least
          cases l : c.less v a
          · simp [extremum,l] at mem low
            simp [low,lose a v l low.1]
            exact ⟨mem.imp_right Or.inr,low.2⟩
          · simp [extremum,l] at mem low
            simp [mem,low,lose v a (c.reverse v a l) low.1]
            exact low.2
  simpa using loop xs none h

/-- The generator's actual rank and lower bound feed the aggregate. The
ordinary one-column minimum and the bounded minimum use the same cells. -/
theorem aggregate_scan (f : SQLPolymorphicContainers.Frame r σ) (o : Operations r σ)
    (same : o.frame = f.toFrame) (a : Ref r (.array b))
    (bound : Option (Bool × Scalar r b)) :
    let xs := ((f.storage a).map (·.scan .one)).getD []
    let m := minimum (o.less b) xs
    let y := match bound with
      | none => m
      | some (greatest,x) => extremum (o.less b) greatest (x.run o.frame) m
    (Action.aggregate a bound).run o = [[⟨.elem b,y⟩]] := by
  have eq : minimum (o.less b) (((f.storage a).map (·.scan .one)).getD []) =
      minimum (o.less b) ((o.frame.read a).getD Vector.empty).cells := by
    rw [same, f.image]
    cases f.storage a with
    | none => rfl
    | some x => exact minimum_scan _ x
  cases bound with
  | none => dsimp only; rw [eq]; rfl
  | some p => cases p; dsimp only; rw [eq]; rfl

def certify? (source : String) (stmt : Advanced.Statement) : Option (Certificate source stmt) := do
  let binding ← PolymorphicObligation.certify? source stmt
  let r := binding.routine
  guard (r.schema.all (· == "public") && r.defaults.isEmpty &&
    r.properties.all fun p => p matches .strict _ | .volatility _ | .cost _ | .rows _)
  match compiled : binding.program with
  | .guarded body =>
    if ok : body.action.need ≠ .none ∧ body.action.need.test (fun _ => .int32) = true ∧
        anonymousSqlRecord r = false then
      match properties : functionBehavior r with
      | .ok behavior => return ⟨binding,body,compiled,ok.1,int4 _ _ ok.2.1,ok.2.2,behavior,properties⟩
      | _ => none
    else none
  | _ => none

def conditions := [
  "The installed PostgreSQL 16.15 SQL routine uses unmodified stock types, operators, aggregates and compatible collations. The active family element, after type resolution and variadic packing, is in the displayed operator profile. Stock ranges and multiranges have linked subtypes.",
  "The one-row SELECT has the declared output types on entry. STRICT may skip entry. Overflow and other execution errors remain possible. Neither installation, argument resolution nor a particular invocation is asserted."]

def Certificate.report (w : Certificate source stmt) : Json :=
  let r := w.binding.routine
  Json.mkObj [("scope","stock-operator-bindings"),("strict",toJson w.behavior.strict),
    ("procedure",toJson (r.result == .procedure)),("setReturning",toJson (effectiveResult r matches .setOf _)),
    ("compatible",toJson w.body.family),("operation",w.body.action.token),
    ("elementTypes",toJson ((admitted w.binding.formal w.body.action).map (fun x => typeNameLabel x.dataType.name))),
    ("inputs",toJson (w.binding.formal.map OutputShape.label)),
    ("outputs",toJson (w.body.shape.outputs.map OutputShape.label))]

end SQLean.RoutineContract.SQLPolymorphicOperators
