import SQLean.RoutineContract.PolymorphicObligation

/-! Polymorphic SQL functions and procedures whose result relies on stock
array and range operations. Array shape is supplied at entry. A subscript
with the wrong rank returns NULL. In a set-returning scan, the generators
still determine how many rows carry that NULL. -/
namespace SQLean.RoutineContract.SQLPolymorphicContainers
open Advanced OutputShape ContainerBody
open Lean (Json toJson)

inductive Arity where
  | one | two
  deriving DecidableEq

def Arity.width : Arity → Nat
  | .one => 1
  | .two => 2

/-- Count the Cartesian product of the dimensions requested by the
generators. Asking for a nonexistent dimension yields no indices. -/
def Arity.count : Arity → List (Int × Nat) → Nat
  | .one, (_,n) :: _ => n
  | .two, (_,m) :: (_,n) :: _ => m*n
  | _, _ => 0

structure Storage (α : Type) where
  axes : List (Int × Nat)
  cells : List (Option α)
  rank : axes.length ≤ 6
  size : cells.length = if axes.isEmpty then 0 else (axes.map Prod.snd).prod

variable {α : Type} {r : Routine} {σ : Bool → Type} {b : Bool} {s : Shape}

/-- The row-major offset of a generated index is independent of the
lower bounds. The last of the requested dimensions varies fastest. -/
def Storage.offset (a : Storage α) (k : Arity) (i : Nat) : Option α :=
  if a.axes.length = k.width then a.cells[i]?.join else none

def Storage.scan (a : Storage α) (k : Arity) :=
  (List.range (k.count a.axes)).map (a.offset k)

theorem Storage.count (a : Storage α) (k : Arity) :
    (a.scan k).length = k.count a.axes := by simp [scan]

theorem Storage.missing (a : Storage α) (k : Arity) (h : a.axes.length < k.width) :
    a.scan k = [] := by
  cases k <;> cases e : a.axes with
  | nil => simp [scan,e,Arity.count]
  | cons _ rest =>
    cases rest <;> simp [scan,e,Arity.count,Arity.width] at * <;> omega

theorem Storage.partialRank (a : Storage α) (k : Arity) (h : k.width < a.axes.length) :
    a.scan k = List.replicate (k.count a.axes) none := by
  apply List.ext_getElem
  · simp [scan]
  intro i _ _
  simp [scan,offset,Ne.symm (Nat.ne_of_lt h)]

theorem Storage.complete (a : Storage α) (k : Arity) (h : a.axes.length = k.width) :
    a.scan k = a.cells := by
  have len : k.count a.axes = a.cells.length := by
    rw [a.size]
    cases k <;> cases e : a.axes with
    | nil => simp [e,Arity.width] at h
    | cons _ rest =>
      cases rest with
      | nil => simp [e,Arity.width,Arity.count] at *
      | cons _ tail =>
        cases tail <;> simp [e,Arity.width,Arity.count] at *
  apply List.ext_getElem
  · rw [a.count,len]
  intro i _ hi
  simp [scan,offset,h,List.getElem?_eq_getElem hi]

/-- This one-dimensional image suffices for scalar indexing. It cannot
be used to expose an input array as an output array. -/
def Storage.vector (a : Storage α) : Vector α :=
  match a.axes with
  | [(lo,_)] => ⟨lo,a.cells⟩
  | _ => .empty

theorem Storage.vectorOffset (a : Storage α) (h : a.axes = [(lo,n)]) (i : Nat) :
    a.vector.index (lo + i) = a.cells[i]?.join := by
  simp only [vector,h]
  exact Vector.in_bounds ⟨lo,a.cells⟩ i

theorem Storage.wrongRank (a : Storage α) (h : a.axes.length ≠ 1) (i : Int) :
    a.vector.index i = none := by
  have empty : a.vector = .empty := by
    cases e : a.axes with
    | nil => simp [vector,e]
    | cons _ rest => cases rest <;> simp [vector,e] at *
  simp [empty,Vector.index,Vector.empty]

/-- A two-coordinate subscript uses the actual SQL bounds on both axes. -/
def Storage.pair (a : Storage α) (i j : Int) : Option α :=
  match a.axes with
  | [(x,m),(y,n)] =>
    if x ≤ i ∧ i < x+m ∧ y ≤ j ∧ j < y+n then
      a.cells[(i-x).toNat * n + (j-y).toNat]?.join
    else none
  | _ => none

/-- Enumerating the cross product with the second axis moving fastest
returns exactly the cells read by the two SQL subscripts. -/
theorem Storage.generatedPair (a : Storage α) (h : a.axes = [(x,m),(y,n)])
    (i j : Nat) (hi : i < m) (hj : j < n) :
    (a.scan .two)[i*n+j]? = some (a.pair (x+i) (y+j)) := by
  have bound : i*n+j < a.cells.length := by
    have step := Nat.mul_le_mul_right n hi
    rw [Nat.succ_mul] at step
    rw [a.size,h]
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,Nat.mul_one]
    omega
  have inside : x ≤ x + i ∧ x + i < x + m ∧ y ≤ y + j ∧ y + j < y + n := by omega
  have ix : (x + i - x).toNat = i := by omega
  have jy : (y + j - y).toNat = j := by omega
  rw [a.complete .two (by rw [h]; rfl)]
  simp [pair,h,inside,ix,jy,List.getElem?_eq_getElem bound]

structure Frame (r : Routine) (σ : Bool → Type) extends ContainerBody.Frame r σ where
  storage : {b : Bool} → Ref r (.array b) → Option (Storage (σ b))
  image : ∀ {b : Bool} (a : Ref r (.array b)), read a = (storage a).map Storage.vector

def Frame.isNull (f : Frame r σ) (i : Nat) : Bool :=
  match h : slotShape r i with
  | some _ => (f.read ⟨i,h⟩).isNone
  | none => false

def Frame.flags (f : Frame r σ) :=
  (List.range (inputArgs r).length).map f.isNull

theorem Frame.width (f : Frame r σ) : f.flags.length = (inputArgs r).length := by
  simp [flags]

theorem Frame.hasNull (f : Frame r σ) :
    f.flags.contains true = true ↔ ∃ (s : Shape) (a : Ref r s), f.read a = none := by
  rw [List.contains_iff_mem,flags,List.mem_map]
  constructor
  · rintro ⟨i,_,null⟩
    unfold isNull at null
    split at null
    · rename_i s h
      exact ⟨s,⟨i,h⟩,Option.isNone_iff_eq_none.mp null⟩
    · contradiction
  · rintro ⟨s,⟨i,found⟩,null⟩
    refine ⟨i,List.mem_range.mpr ?_,?_⟩
    · apply Nat.lt_of_not_ge
      intro outside
      simp [slotShape,List.getElem?_eq_none outside] at found
    · unfold isNull
      split
      · rename_i t h
        have eq := Option.some.inj (h.symm.trans found)
        subst t
        exact Option.isNone_iff_eq_none.mpr null
      · rename_i h
        rw [found] at h; contradiction

/-- Interpret just the accepted operations, using the actual array
dimensions. No conversion or element output function is consulted. -/
def scalar (f : Frame r σ) : Scalar r b → Option (σ b)
  | .arg x => f.read x
  | .index a n _ => (f.storage a).bind fun xs => xs.vector.index n
  | .bound x side => endpoint side (f.read x)
  | .multiBound x side => endpoint side ((f.read x).map hull)

theorem scalar_agrees (f : Frame r σ) (x : Scalar r b) :
    scalar f x = x.run f.toFrame := by
  cases x with
  | index a n _ => simp [scalar,Scalar.run,f.image]; cases f.storage a <;> rfl
  | _ => rfl

def basic : Target r s → Bool
  | .text _ | .scalar _ | .vector (.make ..) | .embed _ | .merge _ => true
  | .read (s := shape) _ => !(shape matches .array _ | .intArray)
  | _ => false

def operation : Target r s → Bool
  | .scalar _ | .vector (.make ..) | .embed _ | .merge _ => true
  | _ => false

def evaluate (f : Frame r σ) : Target r s → Option (Cell σ s)
  | .read x => f.read x
  | .text literal => some literal
  | .scalar x => scalar f x
  | .vector (.make first rest) => some ⟨1,(first :: rest).map (scalar f)⟩
  | .embed x => (f.read x).map Option.toList
  | .merge x => (f.read x).map hull
  | _ => none

theorem evaluate_agrees (f : Frame r σ) (t : Target r s) (ok : basic t = true) :
    evaluate f t = t.run f.toFrame := by
  cases t with
  | @vector b v =>
    cases v with
    | make head tail =>
      have eq := funext (fun x => scalar_agrees f (b := b) x)
      exact congrArg (fun fn => some (ContainerBody.Vector.mk 1 ((head :: tail).map fn))) eq
    | _ => contradiction
  | scalar x => exact scalar_agrees f x
  | _ => first | rfl | contradiction

theorem constructed (f : Frame r σ) (first : Scalar r b) (rest : List (Scalar r b)) (i : Nat) :
    (evaluate f (.vector (.make first rest))).bind (fun a => Vector.index a (1 + (i : Int))) =
      (first :: rest)[i]?.bind (scalar f) := by
  rw [evaluate_agrees f _ rfl]
  have eq := funext (fun x => scalar_agrees f (b := b) x)
  rw [eq]
  exact ArrayExpr.construct f.toFrame first rest i

structure Single (r : Routine) where
  shape : OutputShape.Witness r
  program : List (Column r)
  extracted : ContainerBody.compile r shape.items = some program
  scope : program.all (fun p => basic p.snd) = true
  active : program.any (fun p => operation p.snd) = true
  fit : program.map Sigma.fst = shape.shapes

def Single.row (p : Single r) (f : Frame r σ) : List (ContainerBody.Result σ) :=
  p.program.map (fun x => ⟨x.fst,evaluate f x.snd⟩)

theorem Single.typed (p : Single r) (v : Binding r) (f : Frame r σ) :
    Row f.toFrame p.shape.items (p.row f) ∧
    (∀ other, Row f.toFrame p.shape.items other → other = p.row f) ∧
    (p.row f).map Sigma.fst = p.shape.shapes ∧
    Targets v p.shape.items (p.shape.shapes.map v.resolve) := by
  have eq : p.row f = execute f.toFrame p.program := by
    apply List.map_congr_left
    intro x mem
    rw [evaluate_agrees f x.snd (List.all_eq_true.mp p.scope x mem)]
  refine ⟨(row_iff _ _ _).mpr ?_,?_,?_,p.shape.typed v⟩
  · rw [p.extracted,eq]; rfl
  · intro other derivation
    have h := (row_iff _ _ _).mp derivation
    rw [p.extracted] at h
    exact (Option.some.inj h).symm.trans eq.symm
  · simpa only [row,List.map_map,Function.comp_def] using p.fit

def Arity.action (k : Arity) (x : Ref r (.array b)) : GuardedBody.Action r b :=
  match k with
  | .one => .scan x false
  | .two => .grid x

structure Scan (r : Routine) where
  cert : GuardedBody.Certificate r
  rank : Arity
  array : Ref r (.array cert.family)
  selected : cert.action = rank.action array
  returnsSet : (effectiveResult r matches .setOf _) = true

def Scan.rows (p : Scan r) (f : Frame r σ) : List (List (ContainerBody.Result σ)) :=
  ((f.storage p.array).map (·.scan p.rank) |>.getD []).map fun x => [⟨.elem p.cert.family,x⟩]

theorem Scan.outputs (p : Scan r) : p.cert.shape.outputs = [.elem p.cert.family] := by
  rw [← p.cert.fit,p.selected]
  cases p.rank <;> rfl

/-- Unordered result. The number of generated rows can differ from the
number of cells. The scalar column type remains fixed in every case. -/
theorem Scan.typed (p : Scan r) (v : Binding r) (f : Frame r σ) :
    Guarded.Results v p.cert.shape.cols p.cert.shape.items (p.cert.shape.outputs.map v.resolve) ∧
    ∀ rows, List.Perm rows (p.rows f) →
      rows.length = ((f.storage p.array).map (fun a => p.rank.count a.axes)).getD 0 ∧
      ∀ row ∈ rows, row.map Sigma.fst = p.cert.shape.outputs := by
  have need : p.cert.shape.need = .none := by
    rw [← p.cert.condition,p.selected]
    cases p.rank <;> rfl
  refine ⟨p.cert.shape.typed v (by rw [need]; trivial),?_⟩
  intro rows perm
  constructor
  · rw [perm.length_eq]
    unfold Scan.rows
    rw [List.length_map]
    cases f.storage p.array with
    | none => rfl
    | some a => exact a.count p.rank
  intro row h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp h)
  rw [p.outputs]; rfl

def scan? (r : Routine) : Option (Scan r) := do
  let cert ← GuardedBody.certify r
  if set : (effectiveResult r matches .setOf _) = true then
    match sel : cert.action with
    | .scan a false => return ⟨cert,.one,a,sel,set⟩
    | .grid a => return ⟨cert,.two,a,sel,set⟩
    | _ => none
  else none

def single? (r : Routine) : Option (Single r) := do
  let shape ← OutputShape.certify r
  match h : ContainerBody.compile r shape.items with
  | none => none
  | some program =>
    if ok : program.all (fun p => basic p.snd) = true ∧
        program.any (fun p => operation p.snd) = true ∧ program.map Sigma.fst = shape.shapes then
      return ⟨shape,program,h,ok.1,ok.2.1,ok.2.2⟩
    none

inductive Plan (r : Routine) where
  | single (p : Single r)
  | scan (p : Scan r)

def Plan.shapes : Plan r → List Shape
  | .single p => p.shape.shapes
  | .scan p => p.cert.shape.outputs

def Plan.operations : Plan r → List Json
  | .single p => p.program.map fun x => x.snd.token
  | .scan p => [p.cert.action.token]

def Plan.dimensions : Plan r → Nat
  | .single _ => 0
  | .scan p => p.rank.width

def Plan.rows (f : Frame r σ) : Plan r → List (List (ContainerBody.Result σ))
  | .single p => [p.row f]
  | .scan p => p.rows f

theorem Plan.typed (p : Plan r) (v : Binding r) (f : Frame r σ) :
    ∀ row ∈ p.rows f, row.map Sigma.fst = p.shapes := by
  cases p with
  | single p =>
    intro row mem
    have eq : row = p.row f := List.mem_singleton.mp mem
    exact eq ▸ (p.typed v f).2.2.1
  | scan p => exact ((p.typed v f).2 _ (List.Perm.refl _)).2

structure Certificate (source : String) (stmt : Advanced.Statement) where
  binding : PolymorphicObligation.Certificate source stmt
  plan : Plan binding.routine
  behavior : FunctionBehavior
  properties : functionBehavior binding.routine = .ok behavior
  outputs : plan.shapes = binding.program.results

def Certificate.action (w : Certificate source stmt) (flags : List Bool) : NullInputAction :=
  if w.binding.routine.result != .procedure && w.behavior.strict && flags.contains true then
    if effectiveResult w.binding.routine matches .setOf _ then .returnEmptySet else .returnNull
  else .enterBody

theorem Certificate.functionAction (w : Certificate source stmt) (flags : List Bool)
    (width : flags.length = (inputArgs w.binding.routine).length)
    (fn : (w.binding.routine.result != .procedure) = true) :
    nullInputAction? w.binding.routine flags = some (w.action flags) := by
  simp [action,nullInputAction?,guard,fn,width,w.properties,Except.toOption]
  split <;> first | rfl | simp_all

theorem Certificate.procedureAction (w : Certificate source stmt) (flags : List Bool)
    (proc : w.binding.routine.result = .procedure) : w.action flags = .enterBody := by
  rw [action,proc]; rfl

/-- Every row emitted on entry agrees with the result types of the
original unresolved caller obligation. This covers both one-row SELECT
and all generated rows under each legal type substitution. -/
theorem Certificate.resultTypes (w : Certificate source stmt)
    (v : Binding w.binding.routine) (f : Frame w.binding.routine σ) :
    ∀ row ∈ w.plan.rows f, row.map (fun c => v.resolve c.fst) =
      w.binding.program.results.map v.resolve := by
  intro row mem
  rw [← w.outputs,← w.plan.typed v f row mem,List.map_map]
  rfl

theorem Certificate.entry (w : Certificate source stmt) (f : Frame w.binding.routine σ)
    (fn : (w.binding.routine.result != .procedure) = true) :
    nullInputAction? w.binding.routine f.flags = some (w.action f.flags) :=
  w.functionAction _ f.width fn

def certify? (source : String) (stmt : Advanced.Statement) : Option (Certificate source stmt) := do
  let binding ← PolymorphicObligation.certify? source stmt
  let r := binding.routine
  guard (r.schema.all (· == "public") && r.defaults.isEmpty && !anonymousSqlRecord r &&
    r.properties.all fun p => p matches .strict _ | .volatility _ | .cost _ | .rows _)
  let plan ← (single? r).map Plan.single <|> (scan? r).map Plan.scan
  if ok : plan.shapes = binding.program.results then
    match properties : functionBehavior r with
    | .ok behavior => return ⟨binding,plan,behavior,properties,ok⟩
    | _ => none
  else none

def conditions := [
  "The selected PostgreSQL 16.15 SQL routine is installed. Argument resolution, evaluation, common type coercion, variadic packing and SQL entry type checks have succeeded. Only scalar family elements with a stock array type and linked, normalized stock ranges and multiranges are modeled.",
  "Use stock operations, compatible collations and representable sizes and bounds. Input arrays have their actual rank and lower bounds. Generated rows have no guaranteed order. STRICT can skip entry. This judgment supplies no concrete call or registration evidence."]

def Certificate.report (c : Certificate source stmt) : Json :=
  let r := c.binding.routine
  Json.mkObj [("scope","all-admissible-frames"),("strict",toJson c.behavior.strict),
    ("procedure",toJson (r.result == .procedure)),("setReturning",toJson (effectiveResult r matches .setOf _)),
    ("operations",toJson c.plan.operations),("scanDimensions",toJson c.plan.dimensions),
    ("inputs",toJson (c.binding.formal.map OutputShape.label)),
    ("outputs",toJson (c.plan.shapes.map OutputShape.label))]

end SQLean.RoutineContract.SQLPolymorphicContainers
