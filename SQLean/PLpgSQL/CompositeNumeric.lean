import SQLean.PLpgSQL.CompositeTransfer

/-! NUMERIC arithmetic for a single invocation of a typed composite function.
Inputs denote evaluated datums. A declared typmod must admit each datum
exactly. Division selects a display scale before the int4 return cast. -/
namespace SQLean.PLpgSQL.CompositeNumeric
open Advanced SelectContract CompositeArithmetic
open CompositeTransfer (Plan)
open Lean (Json JsonNumber toJson)

def selected (op : String) (x y : ScalarType) :=
  resolveOverload (exactOperatorCatalog op) [.known ⟨x,true⟩,.known ⟨y,true⟩]

/-- Resolve mixed arithmetic including the implicit cast, using the stock
operator catalog. Modifiers are applied on assignment, outside lookup. -/
theorem mixed_division_stock (w : Width) :
    let target : FunctionOverload := ⟨[.numeric [],.numeric []],.numeric []⟩
    selected "/" (.numeric []) w.scalar = some target ∧
    selected "/" w.scalar (.numeric []) = some target := by
  cases w <;> exact ⟨rfl,rfl⟩

theorem decimal_stock :
    let inputs := [ScalarType.numeric [],.numeric []]
    selected "/" (.numeric []) (.numeric []) = some ⟨inputs,.numeric []⟩ ∧
    selected "+" (.numeric []) .int32 = some ⟨inputs,.numeric []⟩ ∧
    selected ">" (.numeric []) .int32 = some ⟨inputs,.bool⟩ := by
  exact ⟨rfl,rfl,rfl⟩

/-- Operands carry signed units and a nonnegative decimal scale. Precision
is checked separately because the result of NUMERIC addition is unconstrained
until it is assigned back to the record. -/
structure Decimal where
  units : Int
  scale : Nat
  deriving Repr, DecidableEq

def Decimal.factor (x : Decimal) : Int := 10 ^ x.scale

def Decimal.addInt (x : Decimal) (n : Int) : Decimal :=
  ⟨x.units + n * x.factor, x.scale⟩

theorem Decimal.add_exact (x : Decimal) (n : Int) :
    (x.addInt n).scale = x.scale ∧ (x.addInt n).units - x.units = n * x.factor := by
  simp [addInt]
  omega

/-- Null fields also need a target scale for the fresh-state branch. -/
inductive Format where
  | free
  | fixed (precision scale : Nat)
  deriving Repr, DecidableEq

def Format.scaleAt (f : Format) (input : Nat) : Nat :=
  match f with
  | .free => input
  | .fixed _ s => s

def Format.fits (f : Format) (x : Decimal) : Bool :=
  match f with
  | .free => true
  | .fixed p s => x.scale == s && x.units.natAbs < 10^p

/-- Accept an exact representation only. Rounding a value on the way into
the function would be an unproved claim about the caller's cast. -/
def read? (f : Format) (x : JsonNumber) : Option Decimal := do
  guard (x.exponent ≤ 38 && x.mantissa.natAbs < 10^38)
  let s := f.scaleAt x.exponent
  let y : Decimal := ⟨x.mantissa * 10^s / 10^x.exponent, s⟩
  guard (y.units * 10^x.exponent == x.mantissa * y.factor && f.fits y)
  return y

theorem read_exact (h : read? f x = some y) :
    y.units * 10^x.exponent = x.mantissa * y.factor ∧ f.fits y := by
  simp [read?, guard, Option.bind_eq_some_iff] at h
  rw [← h.2.2]
  exact h.2.1

def assign (f : Format) (x : Option Decimal) : Except String (Option Decimal) :=
  if x.all f.fits then .ok x else .error "22003"

theorem assign_fixed (f : Format) (x y : Option Decimal) :
    assign f x = .ok y ↔ x = y ∧ x.all f.fits := by
  unfold assign
  split <;> simp_all

theorem overflow (x : Decimal) (h : 10^p ≤ x.units.natAbs) :
    assign (.fixed p s) (some x) = .error "22003" := by
  simp [assign,Format.fits,Nat.not_lt.mpr h]

/-- Round a magnitude to the nearest integer, with an exact half going up. -/
def nearest (n d : Nat) : Nat :=
  n / d + if d ≤ 2 * (n % d) then 1 else 0

theorem nearest_bounds (n d : Nat) (hd : 0 < d) :
    2*n < 2*(d * nearest n d) + d ∧ 2*(d * nearest n d) ≤ 2*n + d := by
  have r := Nat.mod_lt n hd
  have e := Nat.div_add_mod n d
  unfold nearest
  split <;> simp only [Nat.mul_add,Nat.mul_one,Nat.add_zero] <;> omega

/-- The two inequalities characterize the unique rounded magnitude, including
the one-sided choice at a tie. -/
theorem nearest_iff (n d k : Nat) (hd : 0 < d) :
    nearest n d = k ↔ 2*n < 2*(d*k) + d ∧ 2*(d*k) ≤ 2*n + d := by
  constructor
  · rintro rfl
    exact nearest_bounds n d hd
  · rintro ⟨left,right⟩
    obtain ⟨lo,hi⟩ := nearest_bounds n d hd
    rcases Nat.lt_trichotomy (nearest n d) k with h | h | h
    · have le := Nat.mul_le_mul_left d (show nearest n d + 1 ≤ k from h)
      rw [Nat.mul_add,Nat.mul_one] at le
      omega
    · exact h
    · have le := Nat.mul_le_mul_left d (show k + 1 ≤ nearest n d from h)
      rw [Nat.mul_add,Nat.mul_one] at le
      omega

theorem nearest_half (n d : Nat) (h : 2*(n%d) = d) :
    nearest n d = n/d + 1 := by
  simp [nearest,h]

def roundRatio (n d : Int) : Int :=
  let mag := Int.ofNat (nearest n.natAbs d.natAbs)
  if (n < 0) = (d < 0) then mag else -mag

/-- PostgreSQL numeric.c uses the leading nonzero base-10000 digit and
its group position. The decimal exponent can be negative even for a
nonzero value. Floor division places 0.001 in group -1. -/
def Decimal.headGroup (x : Decimal) : Int × Nat :=
  if x.units == 0 then (0,0)
  else
    let digits := (toString x.units.natAbs).length
    let position := (digits : Int) - 1 - x.scale
    (position / 4, x.units.natAbs * 10^((position % 4).toNat + 1) / 10^digits)

/-- PG16 select_div_scale with DEC_DIGITS=4 and at least 16 significant
digits. The result preserves both input scales up to the display cap. -/
def divScale (x y : Decimal) : Nat :=
  let (a,i) := x.headGroup
  let (b,j) := y.headGroup
  let weight := a - b - (if i ≤ j then 1 else 0)
  min 1000 (max (max x.scale y.scale) (16 - 4 * weight).toNat)

theorem divScale_bounds (x y : Decimal) (hx : x.scale ≤ 1000) (hy : y.scale ≤ 1000) :
    x.scale ≤ divScale x y ∧ y.scale ≤ divScale x y ∧ divScale x y ≤ 1000 := by
  simp only [divScale]
  omega

def quotient (x y : Decimal) : Decimal :=
  let s := divScale x y
  ⟨roundRatio (x.units * y.factor * 10^s) (y.units * x.factor), s⟩

def narrow (x : Option Decimal) : Except String (Option Int) :=
  convert .i4 (x.map fun a => roundRatio a.units a.factor)

def divide (a b : Option Decimal) : Except String (Option Int) := do
  let some x := a | return none
  let some y := b | return none
  if y.units == 0 then throw "22012"
  narrow (some (quotient x y))

theorem divide_null (b : Option Decimal) : divide none b = .ok none := rfl

theorem divide_zero (x : Decimal) (s : Nat) :
    divide (some x) (some ⟨0,s⟩) = .error "22012" := rfl

theorem divide_success (x y : Decimal) :
    divide (some x) (some y) = .ok z ↔
    y.units ≠ 0 ∧
    let q := quotient x y
    z = some (roundRatio q.units q.factor) ∧ Width.i4.fits (roundRatio q.units q.factor) := by
  by_cases h : y.units = 0
  · simp [divide,h,bind,Except.bind,throw]
  · simp [divide,h,narrow,convert_ok]
    exact fun _ => eq_comm

inductive Operand where
  | decimal (format : Format) (x : Option Decimal)
  | whole (width : Width) (x : Option Int)

def Operand.value : Operand → Option Decimal
  | .decimal _ x => x
  | .whole _ x => x.map (fun n => ⟨n,0⟩)

def Operand.report : Operand → Json
  | .decimal _ (some x) => .num ⟨x.units,x.scale⟩
  | .decimal _ none => .null
  | .whole _ x => toJson x

def Operand.quotient (x y : Operand) : Except String (Option Int) :=
  match x, y with
  | .whole l a, .whole r b => CompositeArithmetic.divide l r a b
  | _, _ => divide x.value y.value

def Operand.step (fresh : Bool) (n : Int) : Operand → Except String Operand
  | .whole w x =>
    (if fresh then convert w (some n) else increment w x n).map (.whole w)
  | .decimal f x =>
    let zero : Decimal := ⟨0, f.scaleAt 0⟩
    let start := if fresh then some zero else x
    (assign f (start.map (·.addInt n))).map (.decimal f)

theorem Operand.update_success (f : Format) (x : Decimal) (n : Int) :
    step false n (.decimal f (some x)) = .ok y ↔
    f.fits (x.addInt n) ∧ y = .decimal f (some (x.addInt n)) := by
  by_cases h : f.fits (x.addInt n)
  · simp [step,assign,h,Except.map]
    exact eq_comm
  · simp [step,assign,h,Except.map]

inductive Cell where
  | number (operand : Operand)
  | extra (value : CompositeTransfer.Cell)

def Cell.report : Cell → Json
  | .number a => a.report
  | .extra v => v.report

def Cell.isNull : Cell → Bool
  | .number a => a.value.isNone
  | .extra v => v.isNull

def format? : List Nat → Option Format
  | [] => some .free
  | [p] => if 0 < p && p ≤ 38 then some (.fixed p 0) else none
  | [p,s] => if 0 < p && p ≤ 38 && s ≤ 38 then some (.fixed p s) else none
  | _ => none

def cell? (ty : ScalarType) (x : Json) : Option Cell := do
  if let .numeric mods := ty then
    let f ← format? mods
    if x == .null then return .number (.decimal f none)
    let .num n := x | none
    return .number (.decimal f (some (← read? f n)))
  match ← CompositeTransfer.cell? ty x with
  | .number w v => return .number (.whole w v)
  | other => return .extra other

abbrev Row := List (Name × Cell)

def allNull (row : Row) := row.all fun c => c.2.isNull

theorem allNull_iff (row : Row) :
    allNull row ↔ ∀ name v, (name,v) ∈ row → v.isNull := by
  simp [allNull,List.all_eq_true]

def store (row : Row) (a b : Name) (x y : Operand) : Row :=
  row.map fun (k,v) => (k, if k == a then .number x else if k == b then .number y else v)

theorem store_order (row : Row) (a b : Name) (x y : Operand) :
    (store row a b x y).map Prod.fst = row.map Prod.fst := by
  simp [store,List.map_map,Function.comp_def]

theorem store_preserves (h : (key,v) ∈ row) (ha : key ≠ a) (hb : key ≠ b) :
    (key,v) ∈ store row a b x y := by
  exact List.mem_map.mpr ⟨(key,v),h,by simp [ha,hb]⟩

inductive Result where
  | state (value : Option Row)
  | number (value : Option Int)
  | predicate (value : Option Bool)

abbrev Outcome := Except String Result

def accumulate (row : Row) (a b : Name) (x y : Operand) (n : Option Int) : Outcome := do
  let some z := n | return .state none
  let u ← x.step (allNull row) z
  let v ← y.step (allNull row) 1
  return .state (some (store row a b u v))

theorem accumulate_null : accumulate row a b x y none = .ok (.state none) := rfl

theorem accumulate_failure (h : x.step (allNull row) z = .error code) :
    accumulate row a b x y (some z) = .error code := by
  simp [accumulate,h,bind,Except.bind]

def greater (x : Operand) (k : Nat) : Option Bool :=
  x.value.map (fun d => decide (Int.ofNat k * d.factor < d.units))

inductive Execution : Plan → Row → Option Int → Outcome → Prop where
  | transition (first : row.lookup a = some (.number x))
      (second : row.lookup b = some (.number y)) :
      Execution (.state ty (.transition a b)) row n (accumulate row a b x y n)
  | divide (first : row.lookup a = some (.number x))
      (second : row.lookup b = some (.number y)) :
      Execution (.state ty (.finish a (some b))) row none ((x.quotient y).map Result.number)
  | narrow (first : row.lookup a = some (.number x)) :
      Execution (.state ty (.finish a none)) row none
        ((CompositeNumeric.narrow x.value).map Result.number)
  | compare (first : row.lookup a = some (.number x)) :
      Execution (.predicate ty a k) row none (.ok (.predicate (greater x k)))

def evaluate (p : Plan) (row : Row) (n : Option Int) : Option Outcome := do
  match p, n with
  | .state _ (.transition a b), _ =>
    let some (.number x) := row.lookup a | none
    let some (.number y) := row.lookup b | none
    return accumulate row a b x y n
  | .state _ (.finish a (some b)), none =>
    let some (.number x) := row.lookup a | none
    let some (.number y) := row.lookup b | none
    return (x.quotient y).map Result.number
  | .state _ (.finish a none), none =>
    let some (.number x) := row.lookup a | none
    return (narrow x.value).map Result.number
  | .predicate _ a k, none =>
    let some (.number x) := row.lookup a | none
    return .ok (.predicate (greater x k))
  | _, _ => none

theorem Execution.exact (h : Execution p row v result) : evaluate p row v = some result := by
  cases h <;> simp [evaluate, *]

theorem evaluate_iff : evaluate p row v = some out ↔ Execution p row v out := by
  refine ⟨?_,Execution.exact⟩
  intro h
  unfold evaluate at h
  split at h <;> repeat' first | contradiction | split at h
  all_goals
    cases h
    constructor <;> assumption

def hasDecimal (row : Row) : Bool :=
  row.any fun c => c.2 matches .number (.decimal ..)

def inputs? (catalog : Catalog) (r : Routine) (p : Plan) (doc : Json) :
    Option (Row × Option Int) := do
  let call ← CompositeTransfer.inputsBy? cell? catalog r p doc
  guard (hasDecimal call.1)
  return call

structure Call (catalog : Catalog) {r : Routine} (p : CompositeTransfer.Projection r) (doc : Json) where
  row : Row
  argument : Option Int
  inputs : inputs? catalog r p.plan doc = some (row,argument)
  outcome : Outcome
  proof : Execution p.plan row argument outcome

theorem Call.has_decimal (c : Call catalog p doc) : hasDecimal c.row := by
  have h := c.inputs
  simp [inputs?,guard,Option.bind_eq_some_iff] at h
  exact h.2

theorem Call.unique (a b : Call catalog p doc) : a.outcome = b.outcome := by
  obtain ⟨row,v,ha,x,hx⟩ := a
  obtain ⟨row',v',hb,y,hy⟩ := b
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans hb))
  exact Option.some.inj (hx.exact.symm.trans hy.exact)

def bind? (catalog : Catalog) (r : Routine) (projection : CompositeTransfer.Projection r) (doc : Json) :
    Option (Call catalog projection doc) :=
  match inputs : inputs? catalog r projection.plan doc with
  | none => none
  | some (row,arg) =>
    match h : evaluate projection.plan row arg with
    | none => none
    | some out => some ⟨row,arg,inputs,out,evaluate_iff.mp h⟩

theorem bind_iff :
    (bind? catalog r p doc).isSome ↔ Nonempty (Call catalog p doc) := by
  constructor
  · intro has
    exact ⟨(bind? catalog r p doc).get has⟩
  · rintro ⟨⟨row,n,inputs,out,proof⟩⟩
    unfold bind?
    split
    · simp_all
    · split
      · simp_all [proof.exact]
      · rfl

def Call.report {p : CompositeTransfer.Projection r} (c : Call catalog p doc) : Json :=
  let p := p.plan
  let fields := [("type",toJson p.target),("operation",toJson p.label),
    ("columns",toJson (c.row.map Prod.fst))]
  let outcome := match c.outcome with
    | .error code => [("sqlstate",toJson code)]
    | .ok v =>
      let value := match v with
        | .predicate x => toJson x
        | .number x => toJson x
        | .state none => Json.null
        | .state (some fields) => Json.mkObj (fields.map fun (name,cell) => (name,cell.report))
      [("sqlstate",toJson "00000"),("result",value)]
  Json.mkObj (fields ++ outcome)

def conditions : List String :=
  ["The installed function uses the unique visible composite descriptor and evaluated positional arguments. Each unconstrained NUMERIC input has its supplied decimal scale.",
   "Stock PostgreSQL 16 integer and NUMERIC arithmetic, field access, row_to_json and casts apply. NOTICE formatting succeeds. Registration and argument evaluation are separate."]

end SQLean.PLpgSQL.CompositeNumeric
