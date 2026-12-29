import SQLean.RoutineContract.UnknownArguments
import SQLean.SelectContract.LiteralInput

/-! Closed actuals of named and mixed polymorphic calls. Type selection
happens before matching formals. An unknown string inside ARRAY can use
a known text type. A bare string needs a later check of the caller conversion. -/
namespace SQLean.RoutineContract.NamedArguments
open Advanced SelectContract UnknownArguments

structure Value where
  type : Option ScalarType
  isNull : Bool
  deriving Inhabited, DecidableEq

namespace Literal

private def target? (target : DataType) : Option ScalarType := do
  guard (target.modifiers.isEmpty && decide (DataTypeWellFormed target))
  let t ← routineType target
  guard (elementTypes.contains t.unmodified && readType? (label t.unmodified) == some t.unmodified)
  return t.unmodified

/-- The sign on a bare integral token participates in choosing int4 or
int8. For -n::int2 the cast itself must also accept the positive operand. -/
def signed? : Advanced.Expr → Option Int
  | .literal (.int n) | .unary .pos (.literal (.int n)) => some n
  | .unary .neg (.literal (.int n)) => some (-n)
  | _ => none

def fits (n : Int) : ScalarType → Bool
  | .smallInt => -32768 ≤ n && n ≤ 32767
  | .int32 => -2147483648 ≤ n && n ≤ 2147483647
  | .int64 | .numeric [] => -9223372036854775808 ≤ n && n ≤ 9223372036854775807
  | _ => false

/-- Exact value of a numeric token as a numerator and a power-of-ten
denominator. Bound both the token and exponent before exponentiation.
These bounds keep the value well inside PostgreSQL's unconstrained
NUMERIC precision and scale, without binary rounding. -/
private def decimal? (raw : String) : Option (Int × Nat) := do
  guard (raw.utf8ByteSize ≤ 512 && decimalLexeme raw)
  let (mantissa,exponent) ← match raw.toLower.splitOn "e" with
    | [m] => some (m,0)
    | [m,e] => do
      let k ← (e.dropPrefix "+").toString.toInt?
      guard (k.natAbs ≤ 512)
      pure (m,k)
    | _ => none
  let n ← (mantissa.replace "." "").toNat?
  let scale := ((mantissa.splitOn ".")[1]?.getD "").length
  let shift := exponent - Int.ofNat scale
  return (Int.ofNat n * 10 ^ shift.toNat, 10 ^ (-shift).toNat)

def numeric? : Advanced.Expr → Option (Int × Nat)
  | .decimal s | .unary .pos (.decimal s) => decimal? s
  | .unary .neg (.decimal s) => do
    let (n,d) ← decimal? s
    return (-n,d)
  | e => do
    let n ← signed? e
    guard (fits n .int64)
    return (n,1)

private def numericEndpoint? : Advanced.Expr → Option (Int × Nat)
  | .cast arg target => do
    guard ((← target? target) == .numeric [])
    numeric? arg
  | e => numeric? e

def numericInterval? (e : Advanced.Expr) : Option (Int × Int) := do
  let .call path [a,b] := e | none
  guard (builtinName path == some "numrange")
  let (n,d) ← numericEndpoint? a
  let (m,k) ← numericEndpoint? b
  let lower := n * Int.ofNat k
  let upper := m * Int.ofNat d
  guard (lower ≤ upper)
  return (lower,upper)

theorem numeric_ordered (h : numericInterval? e = some bounds) :
    bounds.1 ≤ bounds.2 := by
  unfold numericInterval? at h
  split at h <;> try contradiction
  simp [guard,Option.bind_eq_some_iff,Alternative.failure] at h
  obtain ⟨_,_,_,_,_,_,_,guarded,rfl⟩ := h
  exact guarded

private def typed? (e : Advanced.Expr) (t : ScalarType) : Option Value := do
  match e with
  | .null => return ⟨some t,true⟩
  | .literal (.text s) =>
    guard (!s.contains '\x00')
    guard (t == .text || t == .varchar [])
  | .literal (.bool _) => guard (t == .bool)
  | _ =>
    if t == .numeric [] then guard (numeric? e).isSome
    else guard (fits (← signed? e) t)
  return ⟨some t,false⟩

/-- Integer endpoints in the two-argument stock range constructors.
A cast must fit its operand, and an int4range cannot narrow bigint
even if the value happens to fit int4. -/
private def endpoint? (wide : Bool) (expr : Advanced.Expr) : Option Int := do
  let (n,t) ← match expr with
    | .cast arg target => do
      let a ← signed? arg
      let t ← target? target
      guard (fits a t)
      pure (a,t)
    | e => do
      let a ← signed? e
      guard (fits a .int64)
      pure (a,if fits a .int32 then ScalarType.int32 else .int64)
  guard (t == .smallInt || t == .int32 || wide && t == .int64)
  return n

def interval? (wide : Bool) (e : Advanced.Expr) : Option (Int × Int) := do
  let .call path [a,b] := e | none
  guard (builtinName path == some (if wide then "int8range" else "int4range"))
  let lo ← endpoint? wide a
  let hi ← endpoint? wide b
  guard (lo ≤ hi)
  return (lo,hi)

theorem interval_ordered (h : interval? wide e = some bounds) :
    bounds.1 ≤ bounds.2 := by
  unfold interval? at h
  split at h <;> try contradiction
  simp [guard,Option.bind_eq_some_iff,Alternative.failure] at h
  obtain ⟨_,_,_,_,_,guarded,rfl⟩ := h
  exact guarded

/-- The generic multirange(anyrange) constructor has exactly one
argument. Its result is the multirange associated with that range OID. -/
def multirange? (e : Advanced.Expr) : Option Value := do
  if (interval? false e).isSome then return ⟨some (.catalogAtom .int4multirange),false⟩
  if (interval? true e).isSome then return ⟨some (.catalogAtom .int8multirange),false⟩
  guard (numericInterval? e).isSome
  return ⟨some (.catalogAtom .nummultirange),false⟩

theorem multirange_ordered (h : multirange? e = some v) :
    v.isNull = false ∧ ∃ b : Int × Int, b.1 ≤ b.2 ∧
      ((interval? false e = some b ∧ v.type = some (.catalogAtom .int4multirange)) ∨
       (interval? true e = some b ∧ v.type = some (.catalogAtom .int8multirange)) ∨
       (numericInterval? e = some b ∧ v.type = some (.catalogAtom .nummultirange))) := by
  unfold multirange? at h
  cases lo : interval? false e with
  | some b =>
    simp [lo] at h
    subst v
    exact ⟨rfl,b,interval_ordered lo,.inl ⟨rfl,rfl⟩⟩
  | none =>
    cases hi : interval? true e with
    | some b =>
      simp [lo,hi] at h
      subst v
      exact ⟨rfl,b,interval_ordered hi,.inr (.inl ⟨rfl,rfl⟩)⟩
    | none =>
      cases num : numericInterval? e with
      | none => simp [lo,hi,num,guard,Alternative.failure] at h
      | some b =>
        simp [lo,hi,num,guard] at h
        subst v
        exact ⟨rfl,b,numeric_ordered num,.inr (.inr ⟨rfl,rfl⟩)⟩

/-- A bounded rational lies inside the normal binary64 range or is
zero. PostgreSQL can coerce both numeric arguments to float8 for point. -/
def coordinate (e : Advanced.Expr) : Bool :=
  (numeric? e).any fun (n,d) => n.natAbs ≤ 10 ^ 100 && d ≤ 10 ^ 100

/-- Fixed-width AD dates on which YYYYMMDD and the compact ISO date
input agree. A zero month, day or year requires separate format rules. -/
def compactDate (s mask : String) : Bool :=
  mask.toUpper == "YYYYMMDD" && s.length == 8 && s.toList.all Char.isDigit &&
  !s.startsWith "0" && decide (LiteralInput.classify .date s = .accepted)

theorem date_accepted (h : compactDate s mask = true) :
    s.length = 8 ∧ LiteralInput.classify .date s = .accepted := by
  simp [compactDate] at h
  exact ⟨h.1.1.1.2,h.2⟩

/-- The component type of a multirange fixes the signature of
every supplied range. The constructors never return SQL NULL. -/
private def constructed? (path : List Name) (args : List Advanced.Expr) : Option Value := do
  let name ← builtinName path
  -- The one-argument type-name coercion int4range(int4range(...))
  -- preserves the OID. The interval reader checks the inner name too.
  let range := match args with
    | [arg] => arg
    | _ => Advanced.Expr.call path args
  match name with
  | "point" =>
    guard (path == ["pg_catalog","point"])
    let [x,y] := args | none
    guard (coordinate x && coordinate y)
    return ⟨some (.catalogAtom .point),false⟩
  | "to_date" =>
    guard (path == ["pg_catalog","to_date"])
    let [.literal (.text s), .literal (.text mask)] := args | none
    guard (compactDate s mask)
    return ⟨some .date,false⟩
  | "multirange" =>
    let [e] := args | none
    multirange? e
  | "numrange" =>
    let _ ← numericInterval? range
    return ⟨some (.catalogAtom .numrange),false⟩
  | "nummultirange" =>
    guard (!args.isEmpty && args.length ≤ 100 && args.all (fun a => (numericInterval? a).isSome))
    return ⟨some (.catalogAtom .nummultirange),false⟩
  | "int4range" | "int8range" =>
    let wide := name == "int8range"
    let _ ← interval? wide range
    return ⟨some (.catalogAtom (if wide then .int8range else .int4range)),false⟩
  | "int4multirange" | "int8multirange" =>
    let wide := name == "int8multirange"
    guard (!args.isEmpty && args.length ≤ 100 && args.all (fun a => (interval? wide a).isSome))
    return ⟨some (.catalogAtom (if wide then .int8multirange else .int4multirange)),false⟩
  | _ => none

def scalar? (e : Advanced.Expr) : Option Value := do
  match e with
  | .null => return ⟨none,true⟩
  | .literal (.text s) =>
    guard (!s.contains '\x00')
    return ⟨none,false⟩
  | .literal (.bool _) => return ⟨some .bool,false⟩
  | .call path args => constructed? path args
  | .cast arg target => typed? arg (← target? target)
  | .unary .neg (.cast arg target) =>
    let t ← target? target
    if t == .numeric [] then guard (numeric? arg).isSome
    else
      let n ← signed? arg
      guard (fits n t && fits (-n) t)
    return ⟨some t,false⟩
  | .decimal _ | .unary .neg (.decimal _) | .unary .pos (.decimal _) =>
    guard (numeric? e).isSome
    return ⟨some (.numeric []),false⟩
  | _ =>
    let n ← signed? e
    guard (fits n .int64)
    return ⟨some (if fits n .int32 then .int32 else .int64),false⟩

private def cell? (e : Advanced.Expr) : Option (Option ScalarType) := do
  let v ← scalar? e
  guard (!v.type.any (·.isArray))
  return v.type

def element? (types : List (Option ScalarType)) : Option DataType → Option ScalarType
  | none => do
    guard (!types.isEmpty)
    conditionalBase ((types.filterMap id).map fun t => .known ⟨t,true⟩)
  | some target => do
    let .array t ← target? target | none
    return t

/-- Check every conversion separately. In particular ARRAY['bad',1]
does not acquire an integer[] certificate by ignoring the unknown. -/
def converts (t : ScalarType) (e : Advanced.Expr) : Bool :=
  match e with
  | .null => true
  | .literal (.text _) => t == .text || t == .varchar []
  | _ => match signed? e with
    | some n => fits n t
    | none => (cell? e).join.any fun s => s == t ||
        ([.smallInt,.int32,.int64,.numeric []].contains s &&
         [.int32,.int64,.numeric []].contains t && implicitCast s t) ||
        ([.text,.varchar []].contains s && [.text,.varchar []].contains t)

def constructor (cells : List Advanced.Expr) : Option DataType → Advanced.Expr
  | none => .array cells
  | some target => .cast (.array cells) target

structure ArrayTyping (cells : List Advanced.Expr) (target : Option DataType) (t : ScalarType) : Prop where
  selection : ∃ types, cells.mapM cell? = some types ∧ element? types target = some t
  supported : scalarElements.contains t = true
  convertsAll : ∀ e ∈ cells, converts t e = true

theorem ArrayTyping.unique (p : ArrayTyping cells target t) (q : ArrayTyping cells target u) : t = u := by
  obtain ⟨a,ha,h⟩ := p.selection
  obtain ⟨b,hb,k⟩ := q.selection
  have eq := Option.some.inj (ha.symm.trans hb)
  subst b
  exact Option.some.inj (h.symm.trans k)

private def selection? (cells : List Advanced.Expr) (target : Option DataType) :
    Option {t : ScalarType // ArrayTyping cells target t} := do
  match hs : cells.mapM cell? with
  | none => none
  | some types =>
    match ht : element? types target with
    | none => none
    | some t =>
      if supported : scalarElements.contains t then
        if ok : cells.all (converts t) then
          return ⟨t,⟨⟨types,hs,ht⟩,supported,List.all_eq_true.mp ok⟩⟩
      none

/-- A matrix is a rectangular stack of array constructors. PostgreSQL
keeps the same array OID at both ranks. A typed NULL inside a row is
permitted, whereas a whole NULL row cannot be stacked. -/
inductive Row : Advanced.Expr → ScalarType → Nat → Prop where
  | array (p : ArrayTyping cells target t) : Row (constructor cells target) t cells.length

private def row? : Advanced.Expr → Option (ScalarType × Nat)
  | .array cells => (selection? cells none).map fun t => (t.val,cells.length)
  | .cast (.array cells) target => (selection? cells (some target)).map fun t => (t.val,cells.length)
  | _ => none

theorem row_sound (h : row? e = some (t,n)) : Row e t n := by
  unfold row? at h
  split at h
  · obtain ⟨a,_,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact .array (target := none) a.property
  · obtain ⟨a,_,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact .array (target := some _) a.property
  · contradiction

inductive HasValue : Advanced.Expr → Value → Prop where
  | scalar (known : scalar? e = some v) : HasValue e v
  | array (proof : ArrayTyping cells target t) :
      HasValue (constructor cells target) ⟨some (.array t),false⟩
  | matrix (nonempty : rows ≠ []) (width : 0 < n)
      (typed : ∀ row ∈ rows, Row row t n) : HasValue (.array rows) ⟨some (.array t),false⟩

theorem HasValue.arrayNonNull {cells : List Advanced.Expr} (h : HasValue (.array cells) v) :
    v.isNull = false := by
  generalize eq : Advanced.Expr.array cells = e at h
  cases h with
  | scalar known => subst e; simp [scalar?,signed?] at known
  | @array _ target _ _ => cases target <;> rfl
  | matrix _ _ _ => rfl

private def array? (cells : List Advanced.Expr) (target : Option DataType) :
    Option {v : Value // HasValue (constructor cells target) v} := do
  let t ← selection? cells target
  return ⟨_,.array t.property⟩

private def matrix? (rows : List Advanced.Expr) :
    Option {v : Value // HasValue (.array rows) v} := do
  if ne : rows ≠ [] then
    let (t,n) ← row? (rows.head ne)
    if width : 0 < n then
      if same : rows.all (fun row => decide (row? row = some (t,n))) then
        return ⟨_,.matrix (t := t) ne width
          (fun row mem => row_sound (of_decide_eq_true (List.all_eq_true.mp same row mem)))⟩
  none

def derive? (e : Advanced.Expr) : Option {v : Value // HasValue e v} :=
  match e with
  | .array cells => (array? cells none).orElse fun _ => matrix? cells
  | .cast (.array cells) target => array? cells (some target)
  | arg => match proof : scalar? arg with
    | some v => some ⟨v,.scalar proof⟩
    | none => none

def value? (e : Advanced.Expr) := (derive? e).map Subtype.val

theorem sound (h : value? e = some v) : HasValue e v := by
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact a.property

end Literal
end SQLean.RoutineContract.NamedArguments
