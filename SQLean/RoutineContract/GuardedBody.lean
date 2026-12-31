import SQLean.RoutineContract.ContainerBody
import SQLean.RoutineContract.GuardedOutput

/-!
Conditional value semantics of polymorphic routines with SQL operators,
aggregate input, generated subscripts or an OUT assignment. Operator
resolution is proved separately in OutputShape.Guarded. Values are given
only for legal bindings where the selected scalar operations succeed.
-/
namespace SQLean.RoutineContract.GuardedBody
open Advanced SelectContract OutputShape ContainerBody
open OutputShape.Guarded (Need)

variable {r : Routine} {σ : Bool → Type} {b : Bool}

/-- Bound scalar operations are explicit parameters. The model only
consults an operation if its corresponding type premise holds. -/
structure Operations (r : Routine) (σ : Bool → Type) where
  frame : Frame r σ
  add : (b : Bool) → σ b → σ b → σ b
  offset : (b : Bool) → σ b → Nat → σ b
  assign : (b : Bool) → Nat → σ b
  less : (b : Bool) → σ b → σ b → Bool
  equal : (b : Bool) → σ b → σ b → Bool
  /-- For a two-dimensional subscript loop use the actual rectangular
  matrix, in storage order. Neither dimension's lower bound is output. -/
  matrix : {b : Bool} → Ref r (.array b) → Option (List (List (Option (σ b))))

def strictSum (add : α → α → α) (x y : Option α) : Option α := do
  let l ← x
  let u ← y
  return add l u

theorem sum_null (add : α → α → α) (x : Option α) :
    strictSum add none x = none ∧ strictSum add x none = none := by
  cases x <;> exact ⟨rfl,rfl⟩

theorem sum_exact (add : α → α → α) (value : α → Int) (x y : α)
    (exactAdd : value (add x y) = value x + value y) :
    (strictSum add (some x) (some y)).map value = some (value x + value y) := by
  rw [← exactAdd]; rfl

def extremum (less : α → α → Bool) (greatest : Bool) : Option α → Option α → Option α
  | none,y => y
  | x,none => x
  | some x,some y =>
    if (if greatest then less x y else less y x) then some y else some x

def minimum (less : α → α → Bool) (xs : List (Option α)) :=
  xs.foldl (extremum less false) none

theorem minimum_null (less : α → α → Bool) (xs : List (Option α)) :
    minimum less (none :: xs) = minimum less xs := rfl

theorem minimum_present (less : α → α → Bool) (xs : List (Option α)) :
    minimum less xs = none ↔ ∀ x ∈ xs, x = none := by
  have loop (ys : List (Option α)) (acc : Option α) :
      ys.foldl (extremum less false) acc = none ↔ acc = none ∧ ∀ y ∈ ys, y = none := by
    induction ys generalizing acc with
    | nil => simp
    | cons y ys ih =>
      rw [List.foldl_cons,ih]
      cases acc <;> cases y <;> simp [extremum]
      split <;> simp
  simpa [minimum] using loop xs none

def distinct (eq : α → α → Bool) : Option α → Option α → Bool
  | none,none => false
  | none,some _ | some _,none => true
  | some x,some y => !(eq x y)

theorem distinct_null (eq : α → α → Bool) (x : Option α) :
    distinct eq none x = x.isSome ∧ distinct eq x none = x.isSome := by
  cases x <;> exact ⟨rfl,rfl⟩

def indexed (v : Vector α) : List (Int × Option α) :=
  v.cells.zipIdx.map fun (x,i) => (v.lower + ↑i,x)

theorem indexed_values (v : Vector α) : (indexed v).map Prod.snd = v.cells := by
  simp [indexed,List.map_map,Function.comp_def]

theorem indexed_position (v : Vector α) (n : Nat) :
    (indexed v)[n]? = v.cells[n]?.map (fun x => (v.lower + ↑n,x)) := by
  simp [indexed,List.getElem?_zipIdx,Function.comp_def]

inductive Action (r : Routine) (b : Bool) where
  | sum (x y : Scalar r b) (z : Option (Scalar r b))
  | shift (x : Scalar r b) (n : Nat)
  | offsets (x : Scalar r b) (n : Nat) (y : Scalar r b) (m : Nat)
  | ordered (greatest : Bool) (x y : Scalar r b)
  | compare (negated : Bool) (x y : Scalar r b)
  | assign (x : Scalar r b) (n : Nat)
  | aggregate (a : Ref r (.array b)) (bound : Option (Bool × Scalar r b))
  | scan (a : Ref r (.array b)) (withIndex : Bool)
  | grid (a : Ref r (.array b))

def Action.need : Action r b → Need
  | .sum .. => .add b
  | .shift .. | .offsets .. => .offset b
  | .ordered .. => .ordered b
  | .compare .. => .equality b
  | .assign .. => .assignment b
  | .aggregate .. => .minimum b
  | .scan .. | .grid .. => .none

def Action.shapes : Action r b → List Shape
  | .offsets .. => [.array b]
  | .compare .. => [.bool]
  | .assign .. => [.elem b,.elem b]
  | .scan _ true => [.int,.elem b]
  | _ => [.elem b]

def Action.token : Action r b → Lean.Json
  | .sum x y z => op "sum" ([x.token,y.token] ++ z.toList.map Scalar.token)
  | .shift x n => op "offset" [x.token,Lean.toJson n]
  | .offsets x n y m => op "offsets" [x.token,Lean.toJson n,y.token,Lean.toJson m]
  | .ordered greatest x y => op (if greatest then "greatest" else "least") [x.token,y.token]
  | .compare negated x y => op "distinct" [Lean.toJson negated,x.token,y.token]
  | .assign x n => op "assign" [x.token,Lean.toJson n]
  | .aggregate a none => op "min" [a.pos]
  | .aggregate a (some (greatest,x)) => op (if greatest then "greatestMin" else "leastMin") [x.token,a.pos]
  | .scan a i => op (if i then "indexed" else "scan") [a.pos]
  | .grid a => op "matrix" [a.pos]

private def cell (b : Bool) (x : Option (σ b)) : Result σ := ⟨.elem b,x⟩

def Action.run (o : Operations r σ) (a : Action r b) : List (List (Result σ)) :=
  let val := Scalar.run (b := b) o.frame
  let single := fun x => [[cell (σ := σ) b x]]
  let shift := fun x n => (val x).map (fun t => o.offset b t n)
  match a with
  | .sum x y z =>
    let total := strictSum (o.add b) (val x) (val y)
    single (match z with | some t => strictSum (o.add b) total (val t) | none => total)
  | .shift x n => single (shift x n)
  | .offsets x n y m => [[⟨.array b,some (ContainerBody.Vector.mk 1 [shift x n,shift y m])⟩]]
  | .ordered greatest x y => single (extremum (o.less b) greatest (val x) (val y))
  | .compare negated x y => [[⟨.bool,some (distinct (o.equal b) (val x) (val y) != negated)⟩]]
  | .assign x n => [[cell b (val x), cell b (some (o.assign b n))]]
  | .aggregate array bound =>
    let m := minimum (o.less b) ((o.frame.read array).getD Vector.empty).cells
    single (match bound with
      | some (greatest,x) => extremum (o.less b) greatest (val x) m
      | none => m)
  | .scan array i =>
    (indexed ((o.frame.read array).getD Vector.empty)).map fun (index,value) =>
      if i then [⟨.int,some (Int32.ofInt index)⟩,cell b value] else [cell b value]
  | .grid array => ((o.matrix array).getD []).flatten.map fun x => [cell b x]

theorem Action.columns (o : Operations r σ) (a : Action r b) :
    ∀ row ∈ a.run o, row.map Sigma.fst = a.shapes := by
  cases a with
  | scan x i =>
    intro row h
    obtain ⟨⟨j,v⟩,_,rfl⟩ := List.mem_map.mp h
    cases i <;> rfl
  | grid x =>
    intro row h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    rfl
  | _ => simp [run,shapes,cell]

private def operation? (r : Routine) (e : Advanced.Expr) :
    Option ((b : Bool) × Action r b) := do
  match e with
  | .binary .add (.binary .add x y) z =>
    let ⟨b,l⟩ ← scalar? r x
    return ⟨b,.sum l (← sameScalar? r b y) (some (← sameScalar? r b z))⟩
  | .binary .add x (.literal (.int n)) =>
    let ⟨b,l⟩ ← scalar? r x
    return ⟨b,.shift l n⟩
  | .binary .add x y =>
    let ⟨b,l⟩ ← scalar? r x
    return ⟨b,.sum l (← sameScalar? r b y) none⟩
  | .array [.binary .add x (.literal (.int n)),.binary .add y (.literal (.int m))] =>
    let ⟨b,l⟩ ← scalar? r x
    return ⟨b,.offsets l n (← sameScalar? r b y) m⟩
  | .least [x,y] =>
    let ⟨b,l⟩ ← scalar? r x
    return ⟨b,.ordered false l (← sameScalar? r b y)⟩
  | .greatest [x,y] =>
    let ⟨b,l⟩ ← scalar? r x
    return ⟨b,.ordered true l (← sameScalar? r b y)⟩
  | .distinctFrom x y negated =>
    let ⟨b,l⟩ ← scalar? r x
    return ⟨b,.compare negated l (← sameScalar? r b y)⟩
  | _ => none

/-- Equal generator and subscript operands are essential. For example,
a subscript series from a different array need not have the same origin. -/
private def sourceMatches (src : Advanced.From) (array : Advanced.Expr) (dim : Nat) : Bool :=
  match src with
  | .rangeFunction (.call path args) _ _ false false =>
    match builtinName path,args with
    | some "generate_subscripts",[a,.literal (.int i)] => a == array && dim == i
    | some "generate_series",[.call lo [a,.literal (.int i)],.call hi [b,.literal (.int j)]] =>
      builtinName lo == some "array_lower" && builtinName hi == some "array_upper" &&
      a == array && b == array && dim == i && dim == j
    | _,_ => false
  | _ => false

private def stream? (r : Routine) (src : Advanced.From) (cols : List Name)
    (items : List Advanced.SelectItem) : Option ((b : Bool) × Action r b) := do
  let (item,indexed) ← match items with
    | [.expression e _] => some (e,false)
    | [.expression (.column none i none) _,.expression e _] =>
      if cols == [i] then some (e,true) else none
    | _ => none
  let (sub,aggregate,bound) := match item with
    | .least [x,.aggregate .min y false] => (y,true,some (false,x))
    | .greatest [x,.aggregate .min y false] => (y,true,some (true,x))
    | .aggregate .min x false => (x,true,none)
    | x => (x,false,none)
  let .subscript array indices := sub | none
  let ⟨.array b,a⟩ ← reference r array | none
  guard (indices == cols.map (fun n => .index (.column none n none)))
  if aggregate then
    guard (!indexed && cols.length == 1 && sourceMatches src array 1)
    match bound with
    | none => return ⟨b,.aggregate a none⟩
    | some (greatest,x) => return ⟨b,.aggregate a (some (greatest,← sameScalar? r b x))⟩
  guard (r.result matches .setOf _ | .table _)
  if cols.length == 1 && sourceMatches src array 1 then return ⟨b,.scan a indexed⟩
  let .join .cross left right sep := src | none
  guard (sep matches .none | .comma)
  guard (!indexed && cols.length == 2 && sourceMatches left array 1 && sourceMatches right array 2)
  return ⟨b,.grid a⟩

def compile (r : Routine) (w : Guarded.Witness r) :
    Option ((b : Bool) × Action r b) := do
  guard r.defaults.isEmpty
  let .quoted [.query q] := r.body | none
  let .select query := q.body | none
  if let some src := query.source then
    guard (q.limit.isNone && r.result != .procedure)
    return ← stream? r src w.cols w.items
  match w.items with
  | [.expression e _] =>
    guard (r.result != .procedure)
    operation? r e
  | [.expression e _,.expression (.literal (.int n)) _] =>
    guard (r.result == .procedure)
    let ⟨b,x⟩ ← scalar? r e
    return ⟨b,.assign x n⟩
  | _ => none

structure Certificate (r : Routine) where
  shape : Guarded.Witness r
  family : Bool
  action : Action r family
  extracted : compile r shape = some ⟨family,action⟩
  condition : action.need = shape.need
  fit : action.shapes = shape.outputs

/-- This is a bag semantics for SELECT without ORDER BY. The rows given
by iteration are a representative ordering. No particular order of
generated rows is guaranteed. -/
def Rows (w : Certificate r) (o : Operations r σ) (xs : List (List (Result σ))) : Prop :=
  xs.Perm (w.action.run o)

theorem Certificate.total (w : Certificate r) (o : Operations r σ) (v : Binding r)
    (legal : w.action.need.holds v) :
    Guarded.Results v w.shape.cols w.shape.items (w.shape.outputs.map v.resolve) ∧
    ∃ rows, Rows w o rows ∧ (∀ other, Rows w o other → rows.Perm other) ∧
      ∀ row ∈ rows, row.map Sigma.fst = w.shape.outputs := by
  rw [w.condition] at legal
  exact ⟨w.shape.typed v legal, w.action.run o, List.Perm.refl _,
    fun _ h => List.Perm.symm h,fun x hx => (w.action.columns o x hx).trans w.fit⟩

def certify (r : Routine) : Option (Certificate r) := do
  let shape ← Guarded.certify r
  match he : compile r shape with
  | none => none
  | some ⟨b,a⟩ =>
    if hc : a.need = shape.need then
      if hf : a.shapes = shape.outputs then return ⟨shape,b,a,he,hc,hf⟩
    none

def report? (r : Routine) : Option Lean.Json := do
  let w ← certify r
  return Lean.Json.mkObj [
    ("tokens", Lean.toJson [w.action.token]), ("discarded", Lean.toJson false),
    ("scope", Lean.toJson "On entry under the outputShape guard, with stock operators, canonical range bounds and successful arithmetic, ordering, equality and assignment as applicable. Arrays are empty or one-dimensional except for the matrix scan with two dimensions. Rows are unordered, with the declared or supplied result descriptor.")]

end SQLean.RoutineContract.GuardedBody
