import SQLean.PLpgSQL.DomainArrays
import SQLean.PLpgSQL.ValueEntry
import SQLean.PLpgSQL.InvocationFlow
import SQLean.AdvancedParser

/-! Stock, exception-free CHECK expressions over a single domain VALUE.
The parser is used only for supplied, already installed constraint expressions.
Projection precedes evaluation, including for arms bypassed by SQL AND or OR. -/
namespace SQLean.PLpgSQL.DomainChecks
open Advanced ValueEntry
open InvocationFlow.Store (conjunction disjunction conjunction_spec)

/-- A subscript always refers to an integer vector, even if the SQL value
is NULL. A cell outside its one-based extent reads as SQL NULL. -/
inductive Vector : Form → Type where
  | pair : Vector .pair
  | overwrite : Vector .overwrite

def Vector.read : Vector f → f.Value → Option (List (Option Int))
  | .pair, x => x
  | .overwrite, x => x

/-- These operations have a common integer result type. In this
exception-free fragment we can type every operand before selecting a
value. PostgreSQL ignores nulls in both extrema. -/
inductive Choice where
  | first
  | greatest
  | least

def Choice.pick : Choice → Option Int → Option Int → Option Int
  | _, none, y => y
  | _, some x, none => some x
  | .first, some x, some _ => some x
  | .greatest, some x, some y => some (max x y)
  | .least, some x, some y => some (min x y)

theorem Choice.allNull (mode : Choice) (start : Option Int) (xs : List (Option Int)) :
    xs.foldl mode.pick start = none ↔ start = none ∧ ∀ x ∈ xs, x = none := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    cases start <;> cases x <;> cases mode <;> simp [pick]

theorem Choice.coalesce (start : Option Int) (xs : List (Option Int)) :
    xs.foldl Choice.first.pick start = start.or (xs.findSome? id) := by
  have first (x : Int) (ys : List (Option Int)) :
      ys.foldl Choice.first.pick (some x) = some x := by
    induction ys with
    | nil => rfl
    | cons y _ ih => cases y <;> exact ih
  cases start with
  | some x => exact first x xs
  | none =>
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases x with
      | none => exact ih
      | some y => exact first y xs

/-- A bound on an extremum covers precisely the non-null operands. -/
theorem Choice.extrema (start : Option Int) (xs : List (Option Int)) (limit : Int) :
    ((xs.foldl Choice.greatest.pick start).all (· ≤ limit) =
      ((start :: xs).all fun x => x.all (· ≤ limit))) ∧
    ((xs.foldl Choice.least.pick start).all (limit ≤ ·) =
      ((start :: xs).all fun x => x.all (limit ≤ ·))) := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, (ih _).1, (ih _).2]
    cases start <;> cases x <;> simp [pick,Int.max_le,Int.le_min,Bool.and_assoc]

inductive Number : Form → Type where
  | literal (n : Int) : Number f
  | null : Number f
  | value : Number .integer
  | width (octets : Bool) : Number .text
  | cell (a : Vector f) (i : Int) : Number f
  | position (a : Vector f) (needle : Number f) (start : Int) : Number f
  | count (a : Vector f) (dimension : Bool) : Number f
  | oneIfNonempty (a : Vector f) : Number f
  | choose (mode : Choice) (left right : Number f) : Number f
  | nullIf (left right : Number f) : Number f

def Number.eval : Number f → f.Value → Option Int
  | .literal n, _ => some n
  | .null, _ => none
  | .value, x => x
  | .width bytes, x => x.map fun s : String => Int.ofNat (if bytes then s.utf8ByteSize else s.length)
  | .cell a i, v => do
    let xs ← a.read v
    guard (i > 0)
    (xs[i.toNat - 1]?).join
  | .position a n start, v => do
    let xs ← a.read v
    DomainArrays.positionFrom (n.eval v) start xs
  | .count a dimension, v => do
    let xs ← a.read v
    guard (!dimension || !xs.isEmpty)
    return Int.ofNat xs.length
  | .oneIfNonempty a, v => do
    guard (!(← a.read v).isEmpty)
    return 1
  | .choose mode x y, v => mode.pick (x.eval v) (y.eval v)
  | .nullIf x y, v => do
    let n ← x.eval v
    guard (y.eval v != some n)
    return n

theorem Number.nullIf_result (x y : Number f) (v : f.Value) (n : Int) :
    (Number.nullIf x y).eval v = some n ↔ x.eval v = some n ∧ y.eval v ≠ some n := by
  cases hx : x.eval v <;> cases hy : y.eval v <;> simp [eval,hx,hy,guard]
  split <;> simp_all [failure] <;> omega

theorem Number.choices (mode : Choice) (x : Number f) (xs : List (Number f)) (v : f.Value) :
    (xs.foldl (Number.choose mode) x).eval v =
      (xs.map (fun e => e.eval v)).foldl mode.pick (x.eval v) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [List.foldl_cons, List.map_cons, ih, eval]

def isNull : (f : Form) → f.Value → Bool
  | .text, x => Option.isNone (α := String) x
  | .integer, x => Option.isNone (α := Int) x
  | .pair, x => Option.isNone (α := List (Option Int)) x
  | .overwrite, x => Option.isNone (α := List (Option Int)) x

/-- Constructors evaluate every element as int4. Only an integer-array
domain (including its installed helper parameter) can be read as a vector. -/
inductive ArrayTerm : Form → Type where
  | input (a : Vector f) : ArrayTerm f
  | elements (items : List (Number f)) : ArrayTerm f
  | positions (a : ArrayTerm f) (needle : Number f) : ArrayTerm f
  | remove (a : ArrayTerm f) (needle : Number f) : ArrayTerm f
  | replace (a : ArrayTerm f) (needle replacement : Number f) : ArrayTerm f
  | extend (front : Bool) (a : ArrayTerm f) (cell : Number f) : ArrayTerm f
  | null : ArrayTerm f

def ArrayTerm.eval : ArrayTerm f → f.Value → DomainArrays.Datum
  | .input a, v => a.read v
  | .elements ns, v => some (ns.map (·.eval v))
  | .positions a n, v => (a.eval v).map (DomainArrays.positions (n.eval v))
  | .remove a n, v =>
    let needle := n.eval v
    (a.eval v).map (fun xs => xs.filter (· != needle))
  | .replace a n x, v =>
    let needle := n.eval v
    let replacement := x.eval v
    (a.eval v).map (fun xs => xs.map (fun y => if y == needle then replacement else y))
  | .extend front a x, v =>
    let xs := (a.eval v).getD []
    some (if front then x.eval v :: xs else xs ++ [x.eval v])
  | .null, _ => none

inductive Test : Form → Type where
  | arrays (op : DomainArrays.Operator) (a b : ArrayTerm f) : Test f
  | distinctArrays (a b : ArrayTerm f) : Test f
  | quantified (op : ComparisonOp) (q : ArrayQuantifier) (n : Number f) (a : ArrayTerm f) : Test f
  | nullValue : Test f
  | nullNumber (n : Number f) : Test f
  | textEq (s : String) : Test .text
  | compare (op : ComparisonOp) (x y : Number f) : Test f
  | distinct (x y : Number f) : Test f
  | constant (b : Option Bool) : Test f
  | ifTrue (condition yes no : Test f) : Test f
  | fallback (x y : Test f) : Test f
  | nullIf (x y : Test f) : Test f
  | strict (p : Test f) : Test f
  | truth (p : Test f) (expected : Option Bool) : Test f
  | neg (p : Test f) : Test f
  | both (p q : Test f) : Test f
  | either (p q : Test f) : Test f

def compareInt : ComparisonOp → Int → Int → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .le, a, b => a ≤ b
  | .lt, a, b => a < b
  | .ge, a, b => a ≥ b
  | .gt, a, b => a > b

def compareNullable (op : ComparisonOp) (x y : Option Int) : Option Bool := do
  return compareInt op (← x) (← y)

def Test.eval : Test f → f.Value → Option Bool
  | .arrays op a b, v => op.eval (a.eval v) (b.eval v)
  | .distinctArrays a b, v => some (a.eval v != b.eval v)
  | .quantified op q n a, v => do
    let xs ← a.eval v
    let x := n.eval v
    DomainArrays.quantified q (compareNullable op x) xs
  | .nullValue, v => some (isNull _ v)
  | .nullNumber n, v => some (n.eval v).isNone
  | .textEq s, v => Option.map (fun t : String => t == s) v
  | .compare op x y, v => do return compareInt op (← x.eval v) (← y.eval v)
  | .distinct x y, v => some (x.eval v != y.eval v)
  | .constant b, _ => b
  | .ifTrue c x y, v => if c.eval v == some true then x.eval v else y.eval v
  | .fallback x y, v => (x.eval v).or (y.eval v)
  | .nullIf x y, v => do
    let b ← x.eval v
    guard (y.eval v != some b)
    return b
  | .strict p, v => if isNull _ v then none else p.eval v
  | .truth p b, v => some (p.eval v == b)
  | .neg p, v => (p.eval v).map (!·)
  | .both p q, v => conjunction (p.eval v) (q.eval v)
  | .either p q, v => disjunction (p.eval v) (q.eval v)

def Test.searched (arms : List (Test f × Test f)) (other : Test f) : Test f :=
  arms.foldr (fun arm rest => .ifTrue arm.1 arm.2 rest) other

/-- SQL CASE selects the first true condition, including when that arm's
result is UNKNOWN. Later arms cannot replace a selected null result. -/
theorem Test.firstTrue (arms : List (Test f × Test f)) (other : Test f) (v : f.Value) :
    (searched arms other).eval v =
      match arms.find? (fun arm => arm.1.eval v == some true) with
      | some (_,result) => result.eval v
      | none => other.eval v := by
  unfold searched
  induction arms with
  | nil => rfl
  | cons arm arms ih =>
    simp only [List.foldr_cons, eval, List.find?_cons]
    cases h : (arm.1.eval v == some true) <;> simp [ih]

theorem Test.truth_result (t : Test f) (v : f.Value) (b : Option Bool) :
    (Test.truth t b).eval v = some true ↔ t.eval v = b := by
  simp [eval]

/-- Text equality propagates a NULL. A non-null text literal is distinct
from a NULL input even though ordinary inequality would be UNKNOWN. -/
theorem Test.text_distinct (s : String) (v : Option String) :
    (Test.neg (.truth (.textEq s) (some true))).eval v = some (v != some s) := by
  cases v <;> simp [eval, bne]

def check (nn : Bool) (tests : List (Test f)) (v : f.Value) : Option String :=
  if nn && isNull f v then some "23502"
  else if tests.any (fun t => t.eval v == some false) then some "23514"
  else none

/-- A strict helper returns UNKNOWN on a null input, so it cannot
reject an initial null assignment. A domain NOT NULL still takes precedence. -/
theorem strict_null (nn : Bool) (t : Test f) (ts : List (Test f)) (v : f.Value)
    (null : isNull f v = true) : check nn (.strict t :: ts) v = check nn ts v := by
  simp [check, Test.eval, null]

def Admitted (nn : Bool) (tests : List (Test f)) (v : f.Value) : Prop :=
  (nn = true → isNull f v = false) ∧ ∀ t ∈ tests, t.eval v ≠ some false

theorem check_iff (nn : Bool) (tests : List (Test f)) (v : f.Value) :
    check nn tests v = none ↔ Admitted nn tests v := by
  cases nn <;> cases h : isNull f v <;> simp [check,Admitted,h,List.any_eq_true]

/-- Under CHECK, ALL fails exactly on an actual counterexample. A
null array contributes no counterexamples. Null cells in a non-null
vector never invalidate the domain by themselves. -/
theorem admitted_all (nn : Bool) (ts : List (Test f)) (op : ComparisonOp)
    (x : Number f) (a : ArrayTerm f) (v : f.Value) :
    Admitted nn (.quantified op .all x a :: ts) v ↔
    Admitted nn ts v ∧ ∀ xs, a.eval v = some xs → ∀ y ∈ xs,
      compareNullable op (x.eval v) y ≠ some false := by
  cases h : a.eval v <;>
    simp [Admitted,Test.eval,h,(DomainArrays.all_spec _ _).1,and_left_comm,and_comm]

/-- ANY or SOME requires a non-false comparison for a non-null vector.
An empty vector fails even with a NULL needle. -/
theorem admitted_any (nn : Bool) (ts : List (Test f)) (op : ComparisonOp)
    (q : ArrayQuantifier) (notAll : q ≠ .all)
    (x : Number f) (a : ArrayTerm f) (v : f.Value) :
    Admitted nn (.quantified op q x a :: ts) v ↔
    Admitted nn ts v ∧ ∀ xs, a.eval v = some xs → ∃ y ∈ xs,
      compareNullable op (x.eval v) y ≠ some false := by
  cases h : a.eval v <;>
    simp [Admitted,Test.eval,h,(DomainArrays.any_spec _ notAll _ _).2,and_left_comm,and_comm]

/-- SQL UNKNOWN is accepted. In this exception-free fragment a single
conjunctive constraint has precisely the effect of two separate checks. -/
theorem split_and (nn : Bool) (p q : Test f) (tail : List (Test f)) (v : f.Value) :
    check nn (.both p q :: tail) v = check nn (p :: q :: tail) v := by
  unfold check
  simp [Test.eval, List.any_eq_true, (conjunction_spec _ _).1, or_assoc]

theorem returned (nn : Bool) (tests : List (Test f)) (args : f.Args) (result : f.Value) :
    run f (check nn tests) args = .ok result ↔
      (writes f args).2 = result ∧ ∀ v ∈ (writes f args).1 ++ [(writes f args).2], Admitted nn tests v := by
  simp only [run,assigned,check_iff]

/-- Every non-null cell in both intermediate pairs contributes to
the ALL check. A successful replacement cannot repair a failing first
pair, even when the rejected cell is absent from the returned value. -/
theorem overwrite_all (op : ComparisonOp) (n : Int) (x y z : Option Int) :
    run .overwrite (check false [.quantified op .all (.literal n) (.input .overwrite)]) (x,y,z) =
      .ok (some [x,z]) ↔ ∀ cell ∈ [x,y,z], ∀ k, cell = some k → compareInt op n k = true := by
  let ts : List (Test .overwrite) := [.quantified op .all (.literal n) (.input .overwrite)]
  apply Iff.trans (returned (f := .overwrite) false ts (x,y,z) (some [x,z]))
  change ((some [x,z] : DomainArrays.Datum) = some [x,z] ∧
    ∀ v ∈ ([none,some [x,y],some [x,z]] : List DomainArrays.Datum), Admitted false ts v) ↔ _
  simp only [ts,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,
    eq_self,true_and]
  cases x <;> cases y <;> cases z <;>
    simp [Admitted,Test.eval,Number.eval,ArrayTerm.eval,Vector.read,
      (DomainArrays.all_spec _ _).1,compareNullable,and_assoc,and_left_comm,and_comm]

theorem first_false (nn : Bool) (tests : List (Test f)) (last v : f.Value)
    (xs ys : List f.Value) (before : ∀ x ∈ xs, Admitted nn tests x)
    (nullable : nn = true → isNull f v = false)
    (refused : ∃ t ∈ tests, t.eval v = some false) :
    assign (check nn tests) last (xs ++ v :: ys) = .error "23514" := by
  apply firstFailure
  · exact fun x mem => (check_iff _ _ _).mpr (before x mem)
  · cases nn <;> simp_all [check,List.any_eq_true]

/-- Positions in a local trace can start at zero for the implicit
NULL initialization. Explicit writes start at one. -/
def firstRefusal (nn : Bool) (tests : List (Test f)) (pos : Nat) :
    List f.Value → Option (Nat × String)
  | [] => none
  | x :: xs => match check nn tests x with
    | none => firstRefusal nn tests (pos+1) xs
    | some code => some (pos,code)

theorem accepts_all (nn : Bool) (tests : List (Test f)) (pos : Nat) (vs : List f.Value) :
    firstRefusal nn tests pos vs = none ↔ ∀ v ∈ vs, Admitted nn tests v := by
  induction vs generalizing pos with
  | nil => simp [firstRefusal]
  | cons v vs ih =>
    cases h : check nn tests v <;> simp [firstRefusal,h,ih,← check_iff]

theorem refused_at (nn : Bool) (tests : List (Test f)) (pos : Nat)
    (xs ys : List f.Value) (v : f.Value)
    (before : ∀ x ∈ xs, Admitted nn tests x)
    (rejected : check nn tests v = some code) :
    firstRefusal nn tests pos (xs ++ v :: ys) = some (pos+xs.length,code) := by
  induction xs generalizing pos with
  | nil => simp [firstRefusal,rejected]
  | cons x xs ih =>
    have accepted := (check_iff _ _ _).mpr (before x (by simp))
    have rest := ih (pos+1) (fun y hy => before y (by simp [hy]))
    simp [firstRefusal,accepted,rest,show pos + 1 + xs.length = pos + (xs.length + 1) by omega]

/-- A catalog expression binds VALUE. A PL/pgSQL helper instead binds
its first parameter by name and by ordinal. -/
inductive Input where
  | domain
  | argument (name : Option Name)

def Input.references : Input → Advanced.Expr → Bool
  | .domain,.column none "value" none => true
  | .argument (some n),.column none x none => n == x
  | .argument _,.parameter (.numbered 1) => true
  | _,_ => false

/-- A derived CHECK can contain a cast inserted by pg_get_expr to
unwrap VALUE from its parent. Only the identical stock base is admissible. -/
private def Input.uses (input : Input) (f : Form) (e : Advanced.Expr) : Bool :=
  match input,e with
  | .domain,.cast x ⟨ty,[]⟩ =>
    input.references x && (match f with
      | .integer => ty == .int
      | .text => ty == .text
      | .pair | .overwrite => ty == .array .int)
  | _,_ => input.references e

private def literal? : Advanced.Expr → Option Int
  | .literal (.int n) => do guard (n ≤ 2147483647); return Int.ofNat n
  | .unary .neg (.literal (.int n)) => do guard (n ≤ 2147483648); return -Int.ofNat n
  | .cast (.literal (.text s)) ⟨.int,[]⟩ => do
    let n ← s.toInt?
    guard (toString n == s && !decide (InvocationFlow.OutOfRange n))
    return n
  | _ => none

private def vector? : (f : Form) → Option (Vector f)
  | .pair => some .pair
  | .overwrite => some .overwrite
  | _ => none

private def width? (bytes : Bool) : (f : Form) → Option (Number f)
  | .text => some (.width bytes)
  | _ => none

private def identity? : (f : Form) → Option (Number f)
  | .integer => some .value
  | _ => none

private def textEq? (s : String) : (f : Form) → Option (Test f)
  | .text => some (.textEq s)
  | _ => none

private def atom? (f : Form) (input : Input) (expr : Advanced.Expr) : Option (Number f) := do
  if let some n := literal? expr then return .literal n
  match expr with
  | .cast .null ⟨.int,[]⟩ => return .null
  | .subscript a [.index i] =>
    guard (input.uses f a)
    return .cell (← vector? f) (← literal? i)
  | .call fn args =>
    let name ← match fn with
      | [n] | ["pg_catalog",n] => some n
      | _ => none
    match name,args with
    | "cardinality",[a] =>
      guard (input.uses f a)
      return .count (← vector? f) false
    | "array_ndims",[a] =>
      guard (input.uses f a)
      return .oneIfNonempty (← vector? f)
    | _,[a,dim] =>
      guard (input.uses f a && ["array_length","array_lower","array_upper"].contains name)
      let vec ← vector? f
      if (← literal? dim) != 1 then return .null
      return if name == "array_lower" then .oneIfNonempty vec else .count vec true
    | _,[a] =>
      guard (input.uses f a && ["length","char_length","character_length","octet_length"].contains name)
      width? (name == "octet_length") f
    | _,_ => none
  | _ =>
    guard (input.uses f expr)
    identity? f

private def choose? (mode : Choice) : List (Number f) → Option (Number f)
  | [] => none
  | x :: xs => some (xs.foldl (Number.choose mode) x)

mutual
  private def number? (f : Form) (input : Input) (e : Advanced.Expr) : Option (Number f) :=
    match e with
    | .call fn [a,x] => do
      if fn == ["array_position"] || fn == ["pg_catalog","array_position"] then
        guard (input.uses f a)
        let n ← if x == .null then some Number.null else number? f input x
        return .position (← vector? f) n 1
      atom? f input e
    | .call fn [a,x,start] => do
      guard ((fn == ["array_position"] || fn == ["pg_catalog","array_position"]) && input.uses f a)
      let n ← if x == .null then some Number.null else number? f input x
      return .position (← vector? f) n (← literal? start)
    | .nullIf x y => do return .nullIf (← number? f input x) (← number? f input y)
    | .coalesce xs => do choose? .first (← numbers? f input xs)
    | .greatest xs => do choose? .greatest (← numbers? f input xs)
    | .least xs => do choose? .least (← numbers? f input xs)
    | _ => atom? f input e
  termination_by sizeOf e
  decreasing_by all_goals simp_all <;> omega

  private def numbers? (f : Form) (input : Input) (es : List Advanced.Expr) : Option (List (Number f)) :=
    match es with
    | [] => some []
    | e :: es => do return (← number? f input e) :: (← numbers? f input es)
  termination_by sizeOf es
  decreasing_by all_goals simp_all <;> omega
end

private def element? (f : Form) (input : Input) (e : Advanced.Expr) : Option (Number f) :=
  if e == .null then some .null else number? f input e

/-- Do not infer int4[] for ARRAY[] or an all-unknown constructor.
A catalog deparse annotates NULLs with their resolved element type. -/
private def arrayTerm? (f : Form) (input : Input) (expr : Advanced.Expr) : Option (ArrayTerm f) := do
  if input.uses f expr then return .input (← vector? f)
  match expr with
  | .cast .null ⟨.array .int,[]⟩ => return .null
  | .cast (.array []) ⟨.array .int,[]⟩ => return .elements []
  | .array exprs =>
    guard (exprs.any (· != .null))
    return .elements (← exprs.mapM (element? f input))
  | .call fn [a,x] =>
    let name ← match fn with
      | [n] | ["pg_catalog",n] => some n
      | _ => none
    match name with
    | "array_positions" => return .positions (← arrayTerm? f input a) (← element? f input x)
    | "array_remove" => return .remove (← arrayTerm? f input a) (← element? f input x)
    | "array_append" => return .extend false (← arrayTerm? f input a) (← element? f input x)
    | "array_prepend" => return .extend true (← arrayTerm? f input x) (← element? f input a)
    | _ => none
  | .call fn [a,x,y] =>
    guard (fn == ["array_replace"] || fn == ["pg_catalog","array_replace"])
    return .replace (← arrayTerm? f input a) (← element? f input x) (← element? f input y)
  | _ => none
termination_by sizeOf expr
decreasing_by all_goals simp_all <;> omega

private def textLiteral? : Advanced.Expr → Option String
  | .literal (.text s) | .cast (.literal (.text s)) ⟨.text,[]⟩ => do
    guard (!s.contains '\u0000')
    return s
  | _ => none

private def negate (neg : Bool) (t : Test f) := if neg then Test.neg t else t

private def comparison? (f : Form) (input : Input) (op : BinOp) (a b : Advanced.Expr) : Option (Test f) := do
  let cmp ← [ComparisonOp.eq,.ne,.lt,.le,.gt,.ge].find? (·.toBinOp == op)
  if let some x := number? f input a then return .compare cmp x (← number? f input b)
  guard (op == .eq || op == .ne)
  let s ← if input.uses f a then textLiteral? b else if input.uses f b then textLiteral? a else none
  return negate (op == .ne) (← textEq? s f)

private def binary? (f : Form) (input : Input) (op : BinOp) (a b : Advanced.Expr) : Option (Test f) := do
  if let some t := comparison? f input op a b then return t
  let cmp ← [ComparisonOp.eq,.ne,.lt,.le,.gt,.ge].find? (·.toBinOp == op)
  return .arrays (.compare cmp) (← arrayTerm? f input a) (← arrayTerm? f input b)

/-- PostgreSQL deparses ordinary IN and NOT IN lists as scalar-array
comparisons. Every comparison must be typed before combining their truth
values. A NULL element can leave the result UNKNOWN. -/
private def quantified? (f : Form) (input : Input) (op : ComparisonOp)
    (quantifier : ArrayQuantifier) (x : Advanced.Expr) (values : List Advanced.Expr) : Option (Test f) := do
  let head :: tail ← values.mapM (comparison? f input op.toBinOp x) | none
  return tail.foldl (if quantifier == .all then Test.both else Test.either) head

mutual
  def project? (f : Form) (input : Input) (expr : Advanced.Expr) : Option (Test f) :=
    match expr with
    | .literal (.bool b) => some (.constant (some b))
    | .cast .null ⟨.bool,[]⟩ => some (.constant none)
    | .caseExpr none arms other => do
      guard (!arms.isEmpty)
      let tests ← arms? f input arms
      let fallback ← match other with
        | none => some (Test.constant none)
        | some e => project? f input e
      return .searched tests fallback
    | .coalesce xs => do
      let x :: rest ← tests? f input xs | none
      return rest.foldl Test.fallback x
    | .nullIf x y => do return .nullIf (← project? f input x) (← project? f input y)
    | .pgScalar (.booleanTest expected neg) [p] => do
      return negate neg (.truth (← project? f input p) expected)
    | .unary .not a => do return .neg (← project? f input a)
    | .binary .and a b => do return .both (← project? f input a) (← project? f input b)
    | .binary .or a b => do return .either (← project? f input a) (← project? f input b)
    | .binary op a b => binary? f input op a b
    | .containment a b rev => do
      return .arrays (.contains rev) (← arrayTerm? f input a) (← arrayTerm? f input b)
    | .overlap a b => do
      return .arrays .overlap (← arrayTerm? f input a) (← arrayTerm? f input b)
    | .inList x values => quantified? f input .eq .any x values
    | .quantifiedComparison op q x a => do
      if let some term := arrayTerm? f input a then
        let n ← if x == .null then some Number.null else number? f input x
        return .quantified op q n term
      let .array values := a | none
      quantified? f input op q x values
    | .isNull x neg => do
      if input.uses f x then return negate neg .nullValue
      if let some n := number? f input x then return negate neg (.nullNumber n)
      return negate neg (.truth (← project? f input x) none)
    | .distinctFrom a b neg => do
      if a == .null && input.uses f b || b == .null && input.uses f a then return negate (!neg) .nullValue
      if let some x := number? f input a then return negate neg (.distinct x (← number? f input b))
      if let some x := arrayTerm? f input a then
        return negate neg (.distinctArrays x (← arrayTerm? f input b))
      let other ← if input.uses f a then some b else if input.uses f b then some a else none
      if f.baseOid == 25 && other == .cast .null ⟨.text,[]⟩ then return negate (!neg) .nullValue
      let eq ← textEq? (← textLiteral? other) f
      return negate (!neg) (.truth eq (some true))
    | .between a lo hi neg => do
      let x ← number? f input a
      return negate neg (.both (.compare .ge x (← number? f input lo)) (.compare .le x (← number? f input hi)))
    | _ => none
  termination_by sizeOf expr
  decreasing_by all_goals simp_all <;> omega

  private def tests? (f : Form) (input : Input) (es : List Advanced.Expr) : Option (List (Test f)) :=
    match es with
    | [] => some []
    | x :: xs => do return (← project? f input x) :: (← tests? f input xs)
  termination_by sizeOf es
  decreasing_by all_goals simp_all <;> omega

  private def arms? (f : Form) (input : Input) (arms : List (Advanced.Expr × Advanced.Expr)) :
      Option (List (Test f × Test f)) :=
    match arms with
    | [] => some []
    | (c,x) :: xs => do
      return (← project? f input c, ← project? f input x) :: (← arms? f input xs)
  termination_by sizeOf arms
  decreasing_by all_goals simp_all <;> omega
end

structure Helper where
  name : Name
  parameter : Option Name
  body : Advanced.Expr
  strict : Bool

/-- A supplied helper stands for one call on VALUE. It must take the
domain base as its sole input. Strictness applies to the complete datum,
so a null element cannot suppress a call on a non-null array. -/
def helper? (f : Form) (text : String) : Option Helper := do
  let base : TypeName := match f with
    | .text => .text
    | .integer => .int
    | .pair | .overwrite => .array .int
  let .routine pred ← (Advanced.parse text).toOption | none
  let [⟨name,t,.input⟩] := pred.arguments | none
  let props ← (RoutineContract.functionBehavior pred).toOption
  guard (pred.schema.all (· == "public") && pred.defaults.isEmpty && props.volatility == .immutable &&
    pred.properties.all (fun | .volatility _ | .strict _ => true | _ => false) &&
    RoutineContract.headerSupported pred && pred.result == .scalar ⟨.bool,[]⟩ &&
    name.all (fun n => n != "found" && !n.startsWith "$") && t == ⟨base,[]⟩)
  let .plpgsql (.returnValue e .done) := pred.body | none
  return ⟨pred.name,name,e,props.strict⟩

def expression? (f : Form) (text : String) : Option (Option Name × Test f) := do
  if let .ok e := Advanced.parseExpression text then
    return (none,← project? f .domain e)
  let helper ← helper? f text
  let test ← project? f (.argument helper.parameter) helper.body
  return (some helper.name, if helper.strict then .strict test else test)

def compile? (f : Form) (checks : List String) : Option (List (Test f)) := do
  let bound ← checks.mapM (expression? f)
  guard (bound.filterMap Prod.fst).Nodup
  return bound.map Prod.snd

end SQLean.PLpgSQL.DomainChecks
