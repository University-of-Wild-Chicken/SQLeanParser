import SQLean.AdvancedParser
import Lean.Data.Json

/-!
Conditional value derivations for bodies that cannot be entered in the
fresh database. None of the name-resolution premises below is discharged
by recognizing a declaration. A supplied catalog is still required for a
concrete registration or invocation.
-/
namespace SQLean.PLpgSQL.BodyTransfer
open Advanced

private def localName (n : Name) := !n.isEmpty && !n.startsWith "$" && n != "found"
private def ref (n : Name) := Advanced.Expr.column none n none
private def named (n : Name) : DataType := ⟨.named none n,[]⟩
private def integer : DataType := ⟨.int,[]⟩
private def input (i : Nat) := Advanced.Expr.parameter (.numbered i)
private def tableQuery (name : Name) (items : List Advanced.SelectItem) : Advanced.Query :=
  {body := .select {items,source := some (.table name none [] none)}}

/-- Each iteration contributes exactly its input row. This relation is
polymorphic in row representation, so no live or dropped field is inspected. -/
inductive Copies {α : Type} : List α → List α → Prop where
  | nil : Copies [] []
  | cons (tail : Copies xs ys) : Copies (x::xs) (x::ys)

theorem copies_iff {α : Type} (xs ys : List α) : Copies xs ys ↔ xs = ys := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons _ ih => rw [ih]
  · intro h
    subst ys
    induction xs with
    | nil => exact .nil
    | cons _ _ ih => exact .cons ih

/-- The two queries need not use the same row order or snapshot. -/
inductive Emits {α : Type} : List (List α) → List α → Prop where
  | nil : Emits [] []
  | scan (copied : Copies xs ys) (later : Emits scans rest) : Emits (xs::scans) (ys ++ rest)

theorem emits_exact {α : Type} (scans : List (List α)) :
    Emits scans scans.flatten ∧ ∀ rows, Emits scans rows → rows = scans.flatten := by
  constructor
  · induction scans with
    | nil => exact .nil
    | cons xs _ ih => exact .scan ((copies_iff xs xs).mpr rfl) ih
  · intro rows h
    induction h with
    | nil => rfl
    | scan copied _ ih => rw [← (copies_iff _ _).mp copied,ih]; rfl

structure Scan where
  relation : Name
  twice : Bool

def scan? (r : Routine) : Option Scan := do
  guard r.arguments.isEmpty
  let .setOf ⟨.named none t,[]⟩ := r.result | none
  let .plpgsql p := r.body | none
  let star := tableQuery t [.all none none]
  match p with
  | .declared [d] (.forQuery none [n] q (.returnNext value .done) last) .done =>
    guard (localName n && (d == .recordVar n || d == .rowType n none t) &&
      q == star && value == ref n && (last == .done || last == .returnVoid .done))
    return ⟨t,false⟩
  | .returnRows q (.executeSQL (.template (.query dynamicQuery)) [] .returnRows .done) =>
    guard (q == star && dynamicQuery == star)
    return ⟨t,true⟩
  | _ => none

structure ScanProof (r : Routine) where
  plan : Scan
  extracted : scan? r = some plan
  transfer : ∀ (α : Type) (rows : List (List α)), rows.length = (if plan.twice then 2 else 1) →
    Emits rows rows.flatten ∧ ∀ output, Emits rows output → output = rows.flatten

def scanProof? (r : Routine) : Option (ScanProof r) :=
  match h : scan? r with
  | some plan => some ⟨plan,h,fun _ _ _ => emits_exact _⟩
  | none => none

/-- Two declared bigint fields. Resolution happens before the scan, so
an ambiguous name fails even with an empty input. -/
structure Conflict where
  relation : Name
  first : Name
  second : Name
  value : Nat
  mode : PLConflict

abbrev BigRow := Option Int × Option Int

inductive Resolves (p : Conflict) (rows : List BigRow) : Except String (List BigRow) → Prop where
  | ambiguous (m : p.mode = .error) : Resolves p rows (.error "42702")
  | column (m : p.mode = .useColumn) : Resolves p rows (.ok rows)
  | variableFirst (m : p.mode = .useVariable) :
      Resolves p rows (.ok (rows.map fun row => (some (Int.ofNat p.value), row.2)))

def Conflict.resolve (p : Conflict) (rows : List BigRow) : Except String (List BigRow) :=
  match p.mode with
  | .error => .error "42702"
  | .useColumn => .ok rows
  | .useVariable => .ok (rows.map fun row => (some (Int.ofNat p.value), row.2))

theorem Conflict.correct (p : Conflict) (rows : List BigRow) : Resolves p rows (p.resolve rows) := by
  unfold resolve
  cases h : p.mode with
  | error => exact .ambiguous h
  | useVariable => exact .variableFirst h
  | useColumn => exact .column h

def conflict? (r : Routine) : Option Conflict := do
  guard r.arguments.isEmpty
  let .setOf ⟨.named none t,[]⟩ := r.result | none
  let .plpgsql p := r.body | none
  let (mode,body) ← match p with
    | .configured [.variableConflict mode] inner => some (mode,inner)
    | .configured .. => none
    | other => some (PLConflict.error,other)
  let .declared [.recordVar n,.scalar ⟨a,⟨.bigInt,[]⟩,false,false,some (.literal (.int k))⟩]
    (.forQuery none [dest] q (.returnNext value .done) .done) .done := body | none
  let .select sel := q.body | none
  let [_,.expression (.column none b none) none] := sel.items | none
  guard (localName n && localName a && localName b && n != a && n != b && a != b &&
    n == dest && value == ref n && k ≤ 2147483647 &&
    q == tableQuery t [.expression (ref a) none,.expression (ref b) none])
  return ⟨t,a,b,k,mode⟩

structure ConflictProof (r : Routine) where
  plan : Conflict
  extracted : conflict? r = some plan
  transfer : ∀ rows, Resolves plan rows (plan.resolve rows)

def conflictProof? (r : Routine) : Option (ConflictProof r) :=
  match h : conflict? r with
  | some plan => some ⟨plan,h,plan.correct⟩
  | none => none

private def scanReport? (r : Routine) : Option Lean.Json := do
  let w ← scanProof? r
  return Lean.Json.mkObj [("stage", "on-entry"),("relation", Lean.toJson w.plan.relation),
    ("scans", Lean.toJson (if w.plan.twice then 2 else 1 : Nat)),
    ("scope","If each query reads the declared table row type, concatenate the individual row streams unchanged in scan order.")]

private def conflictReport? (r : Routine) : Option Lean.Json := do
  let w ← conflictProof? r
  let mode := match w.plan.mode with
    | .error => "error"
    | .useVariable => "variable"
    | .useColumn => "column"
  return Lean.Json.mkObj [("stage","on-entry"),("relation",Lean.toJson w.plan.relation),
    ("fields",Lean.toJson [w.plan.first,w.plan.second]),("local",Lean.toJson w.plan.value),
    ("resolution",Lean.toJson mode),
    ("scope","If the table row type has exactly these two bigint fields in order, resolve the first field under the indicated conflict policy. The default policy is error.")]

/- The bare string in an anonymous record has unknown type. A named
assignment or explicit cast can coerce it to varchar before RETURN. -/
structure PairValue where
  number : Nat
  label : String
  deriving Lean.ToJson

inductive PairPlan where
  | typed (row : PairValue)
  | unknown (row : PairValue)
  | scalar (row : PairValue)
  | loop (count : Nat) (first last : PairValue)
  | overflow (x y : Nat) (left : x ≤ 2147483647) (right : y ≤ 2147483647)
      (exceeds : 2147483647 < x + y)

abbrev PairRows := List (Option PairValue)

inductive PairResult : PairPlan → Except String PairRows → Prop where
  | returned : PairResult (.typed row) (.ok [some row])
  | mismatch : PairResult (.unknown row) (.error "42804")
  | parseRecord : PairResult (.scalar row) (.error "22P02")
  | many : PairResult (.loop count first last)
      (.ok (List.replicate count (some first) ++ [none,some last]))
  | overflow : PairResult (.overflow x y left right exceeds) (.error "22003")

def PairPlan.run : PairPlan → Except String PairRows
  | .typed row => .ok [some row]
  | .unknown _ => .error "42804"
  | .scalar _ => .error "22P02"
  | .loop count first last => .ok (List.replicate count (some first) ++ [none,some last])
  | .overflow .. => .error "22003"

theorem PairPlan.correct (plan : PairPlan) :
    PairResult plan plan.run ∧ ∀ result, PairResult plan result → result = plan.run := by
  constructor
  · cases plan with
    | typed => exact .returned
    | unknown => exact .mismatch
    | scalar => exact .parseRecord
    | loop => exact .many
    | overflow => exact .overflow
  · intro result h
    cases h <;> rfl

/-- Closed nonnegative int4 expressions in the first field of a row.
Both operands are natural literals, so a bounded sum also bounds them. -/
inductive IntegerField : Advanced.Expr → Nat → Prop where
  | literal (fits : n ≤ 2147483647) : IntegerField (.literal (.int n)) n
  | add (fits : x + y ≤ 2147483647) :
      IntegerField (.binary .add (.literal (.int x)) (.literal (.int y))) (x + y)

theorem IntegerField.unique {e : Advanced.Expr} {m n : Nat}
    (a : IntegerField e m) (b : IntegerField e n) : m = n := by
  cases a <;> cases b <;> rfl

def integerField? : (e : Advanced.Expr) → Option {n : Nat // IntegerField e n}
  | .literal (.int n) =>
    if h : n ≤ 2147483647 then some ⟨n,.literal h⟩ else none
  | .binary .add (.literal (.int x)) (.literal (.int y)) =>
    if h : x + y ≤ 2147483647 then some ⟨x + y,.add h⟩ else none
  | _ => none

theorem integerField_iff (e : Advanced.Expr) (n : Nat) :
    (integerField? e).map Subtype.val = some n ↔ IntegerField e n := by
  constructor
  · intro h
    obtain ⟨⟨_,derived⟩,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact derived
  · intro h
    cases h with
    | literal fits => simp [integerField?, fits]
    | add fits => simp [integerField?, fits]

private def pair? (e : Advanced.Expr) : Option (PairValue × Bool) := do
  let .row [first,label] := e | none
  let ⟨number,_⟩ ← integerField? first
  match label with
  | .literal (.text text) => return (⟨number,text⟩,false)
  | .cast (.literal (.text text)) ⟨.varchar,[]⟩ => return (⟨number,text⟩,true)
  | _ => none

private def directPair? (t : Name) (e : Advanced.Expr) : Option PairPlan := do
  -- This direct, fully typed ROW evaluates int4 addition before any
  -- descriptor conversion. Larger literals would select another operator.
  if let .row [.binary .add (.literal (.int x)) (.literal (.int y)),
      .cast (.literal (.text _)) ⟨.varchar,[]⟩] := e then
    if h : x ≤ 2147483647 ∧ y ≤ 2147483647 ∧ 2147483647 < x + y then
      return .overflow x y h.1 h.2.1 h.2.2
  if let .cast value target := e then
    guard (target == named t)
    return .typed (← pair? value).1
  let (row,typed) ← pair? e
  return if typed then .typed row else .unknown row

def pairs? (r : Routine) : Option (Name × PairPlan) := do
  guard r.arguments.isEmpty
  let .plpgsql p := r.body | none
  match r.result,p with
  | .scalar ⟨.named none t,[]⟩, .returnValue value .done => return (t,← directPair? t value)
  | .scalar target, .declared [d] (.assign n value (.returnValue x .done)) .done =>
    guard (localName n && x == ref n)
    let (row,typed) ← pair? value
    match d with
    | .recordVar dest =>
      let ⟨.named none t,[]⟩ := target | none
      guard (n == dest && typed)
      return (t,.typed row)
    | .scalar ⟨dest,⟨.named none t,[]⟩,false,false,none⟩ =>
      guard (n == dest && (target == named t || target == integer))
      return (t,if target == integer then .scalar row else .typed row)
    | _ => none
  | .setOf ⟨.named none t,[]⟩,
      .forRange none n false (.literal (.int start)) (.literal (.int stop)) none
        (.returnNext first .done)
        (.returnNext (.cast .null nullTarget) (.returnNext (.cast last lastTarget) .done)) =>
    -- The reporting bound keeps the JSON witness finite and small.
    guard (localName n && nullTarget == named t && lastTarget == named t &&
      start ≤ stop && stop ≤ 2147483647 && stop - start < 64)
    let (v,true) ← pair? first | none
    return (t,.loop (stop - start + 1) v (← pair? last).1)
  | _,_ => none

structure PairProof (r : Routine) where
  target : Name
  plan : PairPlan
  extracted : pairs? r = some (target,plan)
  execution : PairResult plan plan.run
  unique : ∀ result, PairResult plan result → result = plan.run

def pairProof? (r : Routine) : Option (PairProof r) :=
  match h : pairs? r with
  | some (t,p) => some ⟨t,p,h,p.correct.1,p.correct.2⟩
  | none => none

private def pairReport? (r : Routine) : Option Lean.Json := do
  let w ← pairProof? r
  if let .overflow x y .. := w.plan then
    return Lean.Json.mkObj [("stage","on-entry"), ("requiresComposite",Lean.toJson w.target),
      ("columns",Lean.toJson ["integer","varchar"]), ("overflowOperands",Lean.toJson [x,y]),
      ("sqlstate","22003"), ("scope","Adding these two int4 values overflows before the row is returned.")]
  let result := match w.plan.run with
    | .ok rows => ("rows",Lean.toJson rows)
    | .error state => ("sqlstate",Lean.toJson state)
  return Lean.Json.mkObj [("stage","on-entry"), ("requiresComposite",Lean.toJson w.target),
    ("columns",Lean.toJson ["integer","varchar"]),result,
    ("scope","If the indicated named composite has only these two unconstrained fields in order and stock coercions, derive the emitted rows or first conversion failure.")]

/- The branch handles two NULLs before evaluating either cast. On the
other path SQL equality is strict unless COALESCE supplies a replacement. -/
structure Comparison where
  target : Name
  bothNull : Bool
  fallback : Option Nat

def Comparison.eq (p : Comparison) (x y : Option Int) : Option Bool := do
  if x.isNone && y.isNone then return p.bothNull
  let left ← x.orElse (fun _ => p.fallback.map Int.ofNat)
  let right ← y.orElse (fun _ => p.fallback.map Int.ofNat)
  return left == right

inductive CompareResult (p : Comparison) : Option Int → Option Int → Option Bool → Prop where
  | both : CompareResult p none none (some p.bothNull)
  | leftMissing (strict : p.fallback = none) : CompareResult p none (some y) none
  | rightMissing (strict : p.fallback = none) : CompareResult p (some x) none none
  | leftDefault (replacement : p.fallback = some n) :
      CompareResult p none (some y) (some (Int.ofNat n == y))
  | rightDefault (replacement : p.fallback = some n) :
      CompareResult p (some x) none (some (x == Int.ofNat n))
  | bothPresent : CompareResult p (some x) (some y) (some (x == y))

theorem Comparison.correct (p : Comparison) (x y : Option Int) : CompareResult p x y (p.eq x y) := by
  cases x <;> cases y
  · exact .both
  · cases h : p.fallback with
    | none => simpa [eq,h] using (CompareResult.leftMissing (p := p) h (y := _))
    | some n => simpa [eq,h] using (CompareResult.leftDefault (p := p) h (y := _))
  · cases h : p.fallback with
    | none => simpa [eq,h] using (CompareResult.rightMissing (p := p) h (x := _))
    | some n => simpa [eq,h] using (CompareResult.rightDefault (p := p) h (x := _))
  · exact .bothPresent

def comparison? (r : Routine) : Option Comparison := do
  let [⟨none,⟨.named none t,[]⟩,.input⟩,⟨none,other,.input⟩] := r.arguments | none
  let .scalar output := r.result | none
  guard (other == named t && (output == ⟨.bool,[]⟩ || output == named "bool"))
  let .plpgsql (.branch (.binary .and (.isNull a false) (.isNull b false))
    (.returnValue (.literal (.bool bothNull)) .done)
    (.returnValue (.binary .eq left right) .done) .done) := r.body | none
  guard (a == input 1 && b == input 2)
  let x := Advanced.Expr.cast a integer
  let y := Advanced.Expr.cast b integer
  if left == x && right == y then return ⟨t,bothNull,none⟩
  let .coalesce [v,.literal (.int k)] := left | none
  guard (v == x && k ≤ 2147483647 && right == .coalesce [y,.literal (.int k)])
  return ⟨t,bothNull,some k⟩

structure ComparisonProof (r : Routine) where
  plan : Comparison
  extracted : comparison? r = some plan
  transfer : ∀ x y, CompareResult plan x y (plan.eq x y)

def comparisonProof? (r : Routine) : Option (ComparisonProof r) :=
  match h : comparison? r with
  | some p => some ⟨p,h,p.correct⟩
  | none => none

private def comparisonReport? (r : Routine) : Option Lean.Json := do
  let w ← comparisonProof? r
  return Lean.Json.mkObj [("stage","on-entry"),("requiresBinaryInt4",Lean.toJson w.plan.target),
    ("bothNull",Lean.toJson w.plan.bothNull),("fallback", Lean.toJson w.plan.fallback),
    ("scope","For two ordinary scalar inputs with binary casts to integer, return the indicated Boolean on two NULLs. Otherwise compare as integers with the indicated optional NULL replacement.")]

/- Domain checks on declaration, assignment and RETURN are separate.
For a positive int4 input each nonnegative int4 decrement of a positive
value still fits int4, including a negative result rejected by the CHECK. -/
inductive PositivePlan where
  | implicitNull
  | zero
  | decrement (first second : Nat)

def PositivePlan.run (p : PositivePlan) (x : Nat) : Except String Nat :=
  match p with
  | .implicitNull => .error "23502"
  | .zero => .error "23514"
  | .decrement a b =>
    if x ≤ a then .error "23514"
    else if x - a ≤ b then .error "23514"
    else .ok (x - a - b)

def PositivePlan.prediction (p : PositivePlan) (x : Nat) : Except String Nat :=
  match p with
  | .implicitNull => .error "23502"
  | .zero => .error "23514"
  | .decrement a b => if x ≤ a + b then .error "23514" else .ok (x - (a + b))

theorem PositivePlan.correct (p : PositivePlan) (x : Nat) :
    p.run x = p.prediction x := by
  cases p with
  | implicitNull | zero => rfl
  | decrement a b =>
    simp only [run,prediction,Nat.sub_sub]
    split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)

def positive? (r : Routine) : Option (Name × PositivePlan) := do
  let [⟨some arg,⟨.named none t,[]⟩,.input⟩] := r.arguments | none
  let .scalar target := r.result | none
  let .plpgsql (.declared [.scalar ⟨n,ty,false,false,init⟩] body .done) := r.body | none
  guard (localName n && localName arg && n != arg && target == named t && ty == target)
  if body == .returnValue (ref arg) .done then
    match init with
    | none => return (t,.implicitNull)
    | some (.literal (.int 0)) => return (t,.zero)
    | _ => none
  let some (.literal (.int start)) := init | none
  let .assign dest (.binary .sub x (.literal (.int a)))
    (.returnValue (.binary .sub y (.literal (.int b))) .done) := body | none
  guard (start > 0 && start ≤ 2147483647 && n == dest && x == ref arg && y == ref n &&
    a ≤ 2147483647 && b ≤ 2147483647)
  return (t,.decrement a b)

structure PositiveProof (r : Routine) where
  target : Name
  plan : PositivePlan
  extracted : positive? r = some (target,plan)
  transfer : ∀ x, plan.run x = plan.prediction x

def positiveProof? (r : Routine) : Option (PositiveProof r) :=
  match h : positive? r with
  | some (t,p) => some ⟨t,p,h,p.correct⟩
  | none => none

private def positiveReport? (r : Routine) : Option Lean.Json := do
  let w ← positiveProof? r
  let outcome := match w.plan with
    | .implicitNull => ("sqlstate",Lean.toJson "23502")
    | .zero => ("sqlstate",Lean.toJson "23514")
    | .decrement a b => ("subtract",Lean.toJson (a + b))
  return Lean.Json.mkObj [("stage","on-entry"),("requiresPositiveInt4",Lean.toJson w.target),outcome,
    ("scope","For a positive non-NULL argument of an integer domain with only NOT NULL and CHECK (VALUE > 0), initialization fails as shown or the input is reduced by the indicated amount. A nonpositive result fails with 23514.")]

/-- Literal arrays have lower bound one. For a domain over integer[]
with CHECK (VALUE[1] < VALUE[2]), a NULL operand yields UNKNOWN and
passes the constraint. Both the initial and final arrays must pass. -/
def ordered (x y : Option Int) : Bool :=
  match x,y with
  | some a,some b => decide (a < b)
  | _,_ => true

def replace (x y z : Option Int) : Except String (List (Option Int)) := do
  unless ordered x y do throw "23514"
  unless ordered x z do throw "23514"
  return [x,z]

theorem replace_exact (x y z : Option Int) :
    replace x y z = if ordered x y && ordered x z then .ok [x,z] else .error "23514" := by
  cases h : ordered x y <;> cases g : ordered x z <;> simp [replace,h,g] <;> rfl

inductive DomainPlan where
  | text
  | integer
  | integerPair
  | numericCell
  | orderedCell
  | orderedPair

private def locals? (t : Name) (n : Name) (args : List RoutineArgument)
    (target : DataType) (init : Option Advanced.Expr) (body : PLProgram) : Option DomainPlan := do
  guard (localName n && args.all (fun a => a.mode == .input && a.name != some n))
  match args,body with
  | [a],.assign dest x (.returnValue y .done) =>
    guard (n == dest && y == ref n && init.isNone && a.name.isNone && a.type == integer &&
      target == named t && (x == input 1 || x == .cast (input 1) target))
    return .integer
  | [a,b],.assign dest (.array [x,y]) (.returnValue z .done) =>
    guard (n == dest && z == ref n && init.isNone && target == named t &&
      a.name.isNone && b.name.isNone && a.type == integer && b.type == integer &&
      x == input 1 && y == input 2)
    return .integerPair
  | [a], .assignSubscript dest none [.index (.literal (.int i))] x
      (.returnValue (.subscript y [.index (.literal (.int j))]) .done) =>
    guard (n == dest && a.name.isNone && a.type == target && x == input 1 && y == ref n && i == j)
    if i == 1 && init.isNone && target == ⟨.numeric,[]⟩ then return .numericCell
    guard (i == 2 && init == some (.literal (.text "{1,2}")) && target == integer)
    return .orderedCell
  | [⟨some a,i,_⟩,⟨some b,j,_⟩,⟨some c,k,_⟩], .assign dest (.array [x,y])
      (.assignSubscript dest' none [.index (.literal (.int 2))] z (.returnValue value .done)) =>
    guard (dest == n && dest' == n && init.isNone && target == named t && value == ref n &&
      i == integer && j == integer && k == integer && [a,b,c].all localName &&
      [a,b,c].eraseDups.length == 3 && x == ref a && y == ref b && z == ref c)
    return .orderedPair
  | _,_ => none

def domain? (r : Routine) : Option (Name × DomainPlan) := do
  let .scalar target := r.result | none
  let .plpgsql block := r.body | none
  match block with
  | .returnValue (.cast (.parameter (.numbered 1)) ⟨.named none t,[]⟩) .done =>
    guard (target == named t && r.arguments == [⟨none,⟨.text,[]⟩,.input⟩])
    return (t,.text)
  | .declared [.scalar ⟨n,⟨.named none t,[]⟩,false,false,init⟩] body .done =>
    return (t,← locals? t n r.arguments target init body)
  | _ => none

/-- Assignment to a numeric array may first round or reject the value
through a domain typmod. The read observes the coerced cell. -/
def writeRead {α : Type} (coerce : Option α → Except String (Option α)) (v : Option α) :
    Except String (Option α) := do
  let x ← coerce v
  return ([x][0]?).join

theorem writeRead_exact {α : Type} (coerce : Option α → Except String (Option α)) (v : Option α) :
    writeRead coerce v = coerce v := by
  unfold writeRead
  cases coerce v <;> rfl

def DomainPlan.Law : DomainPlan → Prop
  | .orderedCell => ∀ z, replace (some 1) (some 2) z =
      if ordered (some 1) z then .ok [some 1,z] else .error "23514"
  | .orderedPair => ∀ x y z, replace x y z =
      if ordered x y && ordered x z then .ok [x,z] else .error "23514"
  | .numericCell => ∀ (α : Type) (coerce : Option α → Except String (Option α)) (v : Option α),
      writeRead coerce v = coerce v
  | .integerPair => ∀ x y : Option Int, ([x,y][0]?).join = x ∧ ([x,y][1]?).join = y
  | .text | .integer => ∀ (α : Type) (v : Option α), writeRead Except.ok v = .ok v

theorem DomainPlan.correct (p : DomainPlan) : p.Law := by
  cases p with
  | text | integer => exact fun _ _ => rfl
  | integerPair => exact fun _ _ => ⟨rfl,rfl⟩
  | numericCell => exact fun _ _ _ => writeRead_exact _ _
  | orderedCell =>
    intro z
    simpa [show ordered (some 1) (some 2) = true by decide] using replace_exact (some 1) (some 2) z
  | orderedPair => exact replace_exact

structure DomainProof (r : Routine) where
  target : Name
  plan : DomainPlan
  extracted : domain? r = some (target,plan)
  transfer : plan.Law

def domainProof? (r : Routine) : Option (DomainProof r) :=
  match h : domain? r with
  | some (t,p) => some ⟨t,p,h,p.correct⟩
  | none => none

private def domainReport? (r : Routine) : Option Lean.Json := do
  let w ← domainProof? r
  let (base,action) := match w.plan with
    | .text => ("text","Return the first argument unchanged.")
    | .integer => ("integer","Return the first argument unchanged.")
    | .integerPair => ("integer[]","Return an array of the two arguments in order.")
    | .numericCell => ("numeric[]","Return the first cell after any successful numeric typmod coercion.")
    | .orderedCell => ("integer[]","Replace the second cell of {1,2} with the argument and return it.")
    | .orderedPair => ("integer[]","Build the pair from inputs one and two, then replace cell two with input three.")
  let orderCheck := match w.plan with
    | .orderedCell | .orderedPair => true
    | _ => false
  return Lean.Json.mkObj [("stage","on-entry"),("requiresDomain",Lean.toJson w.target),
    ("base",Lean.toJson base),("ordered",Lean.toJson orderCheck),("action",Lean.toJson action),
    ("scope","Requires a nullable domain of the indicated base with no other constraints. Ordered pairs check VALUE[1] < VALUE[2] at each write and only a false comparison fails with 23514.")]

/-- INLINE assignment observations. A single NOT NULL requirement
would be stronger than the nullable CHECKs considered here. -/
inductive InlinePlan where
  | into (widths : List Nat)
  | positive (array : Bool) (tested : List Nat)
  | hstore (key value : String)

private def intLiteral : Advanced.Expr → Bool
  | .literal (.int x) => decide (x ≤ 2147483647)
  | _ => false

private def inlinePlan? (p : PLProgram) : Option (Name × InlinePlan) := do
  let .declared [.scalar ⟨n,⟨.named none t,[]⟩,false,false,init⟩] body .done := p | none
  guard (localName n)
  match init,body with
  | none,.selectInto values false [dest] none tail =>
    guard (dest == n && !values.isEmpty && values.all intLiteral)
    match tail with
    | .done => return (t,.into [values.length])
    | .raiseMessage .notice msg [] (.selectInto more false [dest'] none .done) =>
      guard (!msg.contains '%' && dest' == n && !more.isEmpty && more.all intLiteral)
      return (t,.into [values.length,more.length])
    | _ => none
  | none,.assign dest (.literal (.int x)) .done =>
    guard (dest == n && x ≤ 2147483647)
    return (t,.positive false [x])
  | some (.literal (.int start)),.assign dest (.literal (.int x)) .done =>
    guard (dest == n && x ≤ 2147483647 && start ≤ 2147483647)
    return (t,.positive false [start,x])
  | none,.assign dest (.array [.literal (.int start)])
      (.assign dest' (.concat v (.literal (.int last))) .done) =>
    guard (dest == n && dest' == n && v == ref n && start ≤ 2147483647 && last ≤ 2147483647)
    return (t,.positive true [start,start])
  | some (.array [.literal (.int start)]),.assign dest (.concat (.literal (.int first)) v) .done =>
    guard (dest == n && v == ref n && start ≤ 2147483647 && first ≤ 2147483647)
    return (t,.positive true [start,first])
  | none,.assignSubscript dest none [.index (.literal (.text key))] (.literal (.text value))
      (.raiseMessage .notice msg [x,.subscript y [.index (.literal (.text k))]] .done) =>
    guard (t == "hstore" && dest == n && x == ref n && y == ref n && k == key &&
      msg.toList.filter (· == '%') == ['%','%'] && !msg.contains "%%")
    return (t,.hstore key value)
  | _,_ => none

/-- Fail on the first failed comparison. No later write can restore
success, even if it would have satisfied the constraint. -/
def writeChecks (ok : Nat → Bool) : List Nat → Bool
  | [] => true
  | x::xs => if ok x then writeChecks ok xs else false

theorem checks_iff (ok : Nat → Bool) (xs : List Nat) :
    writeChecks ok xs = true ↔ ∀ x ∈ xs, ok x = true := by
  induction xs with
  | nil => simp [writeChecks]
  | cons x xs ih => cases h : ok x <;> simp [writeChecks,h,ih]

def InlinePlan.Law : InlinePlan → Prop
  | .into widths => ∀ live,
      writeChecks (· == live) widths = true ↔ ∀ w ∈ widths, w = live
  | .positive _ tests => writeChecks (· != 0) tests = true ↔ ∀ v ∈ tests, v ≠ 0
  | .hstore key value => [(key,value)].lookup key = some value

theorem InlinePlan.correct (p : InlinePlan) : p.Law := by
  cases p with
  | into widths =>
    intro live
    simpa using checks_iff (· == live) widths
  | positive _ tests => simpa [Law] using checks_iff (· != 0) tests
  | hstore key value => simp [Law,List.lookup]

structure InlineProof (p : PLProgram) where
  target : Name
  plan : InlinePlan
  extracted : inlinePlan? p = some (target,plan)
  transfer : plan.Law

def inlineProof? (p : PLProgram) : Option (InlineProof p) :=
  match h : inlinePlan? p with
  | some (t,plan) => some ⟨t,plan,h,plan.correct⟩
  | none => none

def inlineReport? (p : PLProgram) : Option Lean.Json := do
  let w ← inlineProof? p
  let fields : List (String × Lean.Json) := match w.plan with
    | .into widths => [("selectWidths",Lean.toJson widths),
      ("scope","Given an integer row type and plpgsql.extra_errors including strict_multi_assignment, the first width unequal to its live column count fails with 42804.")]
    | .positive array tests => [("array",Lean.toJson array),("checkedValues",Lean.toJson tests),
      ("scope","Given a nullable integer or integer array domain checking only positivity of the scalar or first cell, the first zero fails with 23514.")]
    | .hstore key value => [("key",Lean.toJson key),("value",Lean.toJson value),
      ("scope","Given the stock hstore subscript handler, assigning to this key of an initially NULL map stores one entry. The subsequent lookup reads that value.")]
  return Lean.Json.mkObj ([("stage",Lean.toJson "inline-entry"),("requiresType",Lean.toJson w.target)] ++ fields)

def report? (r : Routine) : Option Lean.Json := do
  guard (r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    r.result != .procedure && r.arguments.all (fun a => a.mode == .input) &&
    (r.properties matches [] | [.volatility "volatile"] | [.volatility "stable"] | [.volatility "immutable"]))
  scanReport? r <|> conflictReport? r <|> pairReport? r <|> comparisonReport? r <|>
    positiveReport? r <|> domainReport? r

end SQLean.PLpgSQL.BodyTransfer
