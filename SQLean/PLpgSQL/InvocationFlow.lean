import SQLean.PLpgSQL.EntryFlow
import SQLean.CallContract.Json

/-! Value-dependent PL/pgSQL invocation judgments.

A declaration can compile and still reach the end of a scalar function.
A call has a fixed set of evaluated arguments. The input decoder distinguishes
an absent snapshot, a NULL array, an empty array, and a NULL element. Only
the selected call is judged. The universal return checker is unchanged. -/
namespace SQLean.PLpgSQL.InvocationFlow
open Advanced SelectContract

inductive Datum where
  | int (value : Option Int)
  | flag (value : Option Bool)
  | vector (value : Option (List (Option Int)))
  deriving Repr, DecidableEq, BEq

def Datum.isNull : Datum → Bool
  | .int n => n.isNone
  | .flag b => b.isNone
  | .vector a => a.isNone

def Datum.json : Datum → Lean.Json
  | .int n => Lean.toJson n
  | .flag b => Lean.toJson b
  | .vector a => Lean.toJson a

abbrev OutOfRange (x : Int) : Prop := x < -2147483648 ∨ 2147483647 < x

private def checked (x : Int) : Option Int :=
  if -2147483648 ≤ x ∧ x ≤ 2147483647 then some x else none

private theorem checked_outside (h : OutOfRange x) : checked x = none := by
  unfold OutOfRange at h
  unfold checked
  split <;> first | rfl | omega

private def int4 : Lean.Json → Option (Option Int)
  | .null => some none
  | .num ⟨n,0⟩ => (checked n).map some
  | _ => none

/-- Integer literals in the environment must already be int4 values.
There is no text coercion and no Boolean/integer interchange. -/
def decodeValue (type : DataType) (raw : Lean.Json) : Option Datum := do
  match type,raw with
  | ⟨.int,[]⟩,j => return .int (← int4 j)
  | ⟨.bool,[]⟩,.bool b => return .flag (some b)
  | ⟨.bool,[]⟩,.null => return .flag none
  | ⟨.array .int,[]⟩,.null => return .vector none
  | ⟨.array .int,[]⟩,.arr values =>
    guard (values.size ≤ 2147483647)
    return .vector (some (← values.toList.mapM int4))
  | _,_ => none

abbrev Parameters := List (Option Name × Datum)

def bind : List RoutineArgument → List Lean.Json → Option Parameters
  | [],[] => some []
  | ⟨name,t,.input⟩ :: args,v :: vs =>
    if name.all (fun n => n != "found" && !n.startsWith "$") then
      match decodeValue t v,bind args vs with
      | some x,some xs => some ((name,x) :: xs)
      | _,_ => none
    else none
  | _,_ => none

theorem bind_arity {args values params} (h : bind args values = some params) :
    args.length = values.length ∧ params.length = args.length := by
  induction args generalizing values params with
  | nil =>
    cases values with
    | nil => simp [bind] at h; simp [← h]
    | cons => simp [bind] at h
  | cons arg args ih =>
    cases values with
    | nil => simp [bind] at h
    | cons v vs =>
      obtain ⟨name,ty,mode⟩ := arg
      cases mode <;> simp [bind] at h
      obtain ⟨_,h⟩ := h
      split at h
      · rename_i x xs hx hxs
        have ⟨a,b⟩ := ih hxs
        cases h
        simp [a,b]
      · contradiction

structure Inputs where
  params : Parameters
  explicit : Bool

private def only (doc : Lean.Json) (fields : List String) : Bool := Id.run do
  let .ok obj := doc.getObj? | return false
  return obj.toList.all (fun (key,_) => fields.contains key)

def decode? (source : String) (args : List RoutineArgument) : Option Inputs := do
  let doc ← (Lean.Json.parse source).toOption
  let _ ← (doc.getObjVal? "tables" >>= Lean.Json.getArr?).toOption
  guard (only doc ["tables","routineInvocationArguments","routineInvocationNulls","routineRegistry"])
  let some raw := (doc.getObjVal? "routineInvocationArguments").toOption |
    if args.isEmpty && only doc ["tables"] then return ⟨[],false⟩ else none
  let actuals ← raw.getArr?.toOption
  let inputs ← bind args actuals.toList
  if let some flags := (doc.getObjVal? "routineInvocationNulls").toOption then
    guard (flags == Lean.toJson (inputs.map fun p => p.2.isNull))
  if let some reg ← (CallContract.decodeRegistry source).toOption then
    guard (!reg.definitions.any (fun r => ["array_length","cardinality"].contains r.name))
  return ⟨inputs,true⟩

structure LoopLocal where
  label : Option Name
  name : Name
  value : Datum
  constant : Bool
  required : Bool

structure Scope where
  function : Name
  params : Parameters
  locals : List LoopLocal := []

private def Scope.push (env : Scope) (label : Option Name) (name : Name) (v : Option Int) : Scope :=
  { env with locals := ⟨label,name,.int v,false,false⟩ :: env.locals }

private def ref? (env : Scope) : Advanced.Expr → Option Datum
  | .parameter (.numbered n) => do
    guard (0 < n)
    return (← env.params[n-1]?).2
  | .column owner name none => do
    if let some localVar := env.locals.find? (fun v => v.name == name && (owner.isNone || v.label == owner)) then
      return localVar.value
    guard (owner.all (· == env.function))
    return (← env.params.find? (·.1 == some name)).2
  | _ => none

private def array? (env : Scope) (expr : Advanced.Expr) : Option (Option (List (Option Int))) := do
  let .vector v ← ref? env expr | none
  return v

inductive Fault where
  | nullBound | nullArray | step | caseMissing | overflow | divisionByZero | noDataFound
  | raised (state : {s : String // s ≠ "22003" ∧ s ≠ "22012"})
  deriving Repr, BEq, DecidableEq

def Fault.sqlstate : Fault → String
  | .nullBound | .nullArray => "22004"
  | .step => "22023"
  | .caseMissing => "20000"
  | .noDataFound => "P0002"
  | .overflow => "22003"
  | .divisionByZero => "22012"
  | .raised code => code.val

/-- The two arithmetic codes retain their unique representatives. -/
def Fault.explicit (code : String) : Fault :=
  if h : code = "22003" then .overflow
  else if z : code = "22012" then .divisionByZero
  else .raised ⟨code,h,z⟩

theorem Fault.explicit_sqlstate (code : String) : (Fault.explicit code).sqlstate = code := by
  unfold Fault.explicit
  split
  · subst code; rfl
  split
  · subst code; rfl
  · rfl

def arithmeticOperator (op : BinOp) := [BinOp.add,.sub,.mul,.div,.mod].contains op

/-- The unbounded operation precedes the int4 range check. PostgreSQL
uses signed division truncated toward zero, with the remainder carrying
the dividend's sign. A zero divisor never yields a mathematical result. -/
def arithmetic (op : BinOp) (a b : Int) : Option Int :=
  match op with
  | .add => some (a+b)
  | .sub => some (a-b)
  | .mul => some (a*b)
  | .div => if b = 0 then none else some (a.tdiv b)
  | .mod => if b = 0 then none else some (a.tmod b)
  | _ => none

theorem quotient_remainder (div : arithmetic .div a b = some q)
    (rem : arithmetic .mod a b = some r) :
    b ≠ 0 ∧ q = a.tdiv b ∧ r = a.tmod b ∧ b * q + r = a := by
  by_cases z : b = 0
  · simp [arithmetic,z] at div
  · simp [arithmetic,z] at div rem
    exact ⟨z,div.symm,rem.symm,by rw [← div,← rem,Int.mul_tdiv_add_tmod]⟩

private def builtin (path : List Name) (n : Name) :=
  path == [n] || path == ["pg_catalog",n]

/-- Integer expressions over the already-bound values. An empty array has
cardinality zero, but no dimension from which to read array_length. -/
def integer? (env : Scope) : Advanced.Expr → Option (Option Int)
  | .null => some none
  | .literal (.int n) => (checked (Int.ofNat n)).map some
  | .unary .neg e => do
    let some x ← integer? env e | return none
    return some (← checked (-x))
  | .binary op x y => do
    guard (arithmeticOperator op)
    let a ← integer? env x
    let b ← integer? env y
    let (some m,some n) := (a,b) | return none
    return some (← checked (← arithmetic op m n))
  | .call path [expr] => do
    guard (builtin path "cardinality")
    return (← array? env expr).map (Int.ofNat ·.length)
  | .call path [expr,.literal (.int 1)] => do
    guard (builtin path "array_length")
    let some xs ← array? env expr | return none
    return if xs.isEmpty then none else some (Int.ofNat xs.length)
  | .subscript expr [.index index] => do
    let a ← array? env expr
    let i ← integer? env index
    let (some xs,some j) := (a,i) | return none
    if j ≤ 0 then return none
    return xs[j.toNat-1]?.join
  | e => do
    let .int v ← ref? env e | none
    return v

/-- A division fault requires a known, non-NULL dividend and a zero
divisor. Overflow instead requires an exact mathematical result outside
the int4 range. Neither fault can be propagated past an unresolved or
NULL sibling. This avoids choosing an order for two failing operands. -/
inductive IntegerFault (env : Scope) : Advanced.Expr → Fault → Prop where
  | negate (value : integer? env e = some (some a)) (outside : OutOfRange (-a)) :
      IntegerFault env (.unary .neg e) .overflow
  | calculate (supported : arithmeticOperator op = true)
      (lhs : integer? env x = some (some a)) (rhs : integer? env y = some (some b))
      (exact : arithmetic op a b = some result) (outside : OutOfRange result) :
      IntegerFault env (.binary op x y) .overflow
  | zero (opIs : op = .div ∨ op = .mod)
      (lhs : integer? env x = some (some a)) (rhs : integer? env y = some (some 0)) :
      IntegerFault env (.binary op x y) .divisionByZero
  | negated (child : IntegerFault env e why) :
      IntegerFault env (.unary .neg e) why
  | left (supported : arithmeticOperator op = true)
      (child : IntegerFault env x why) (rhs : integer? env y = some (some b)) :
      IntegerFault env (.binary op x y) why
  | right (supported : arithmeticOperator op = true)
      (lhs : integer? env x = some (some a)) (child : IntegerFault env y why) :
      IntegerFault env (.binary op x y) why

abbrev IntegerOverflow (env : Scope) (e : Advanced.Expr) := IntegerFault env e .overflow

theorem IntegerFault.no_value (h : IntegerFault env e why) : integer? env e = none := by
  induction h with
  | negate value outside => simp [integer?,value,checked_outside outside]
  | calculate supported lhs rhs exact outside =>
    simp [integer?,supported,lhs,rhs,exact,checked_outside outside]
  | zero opIs lhs rhs =>
    rcases opIs with rfl | rfl <;> simp [integer?,arithmeticOperator,arithmetic,lhs,rhs]
  | negated _ ih => simp [integer?,ih]
  | left supported _ _ ih => simp [integer?,supported,ih]
  | right supported lhs _ ih => simp [integer?,supported,lhs,ih]

def integerFault? (env : Scope) : (e : Advanced.Expr) → Option {why // IntegerFault env e why}
  | .unary .neg x =>
    match h : integer? env x with
    | some (some a) =>
      if bad : OutOfRange (-a) then some ⟨.overflow,.negate h bad⟩ else none
    | none => (integerFault? env x).map fun child => ⟨_,.negated child.property⟩
    | _ => none
  | .binary op x y =>
    if supported : arithmeticOperator op then
      match lhs : integer? env x, rhs : integer? env y with
      | some (some a),some (some b) =>
        match exact : arithmetic op a b with
        | some result =>
          if bad : OutOfRange result then some ⟨.overflow,.calculate supported lhs rhs exact bad⟩ else none
        | none =>
          if bad : b = 0 ∧ (op = .div ∨ op = .mod) then
            some ⟨.divisionByZero,.zero bad.2 lhs (by rw [← bad.1]; exact rhs)⟩
          else none
      | none,some (some _) =>
        (integerFault? env x).map fun child => ⟨_,.left supported child.property rhs⟩
      | some (some _),none =>
        (integerFault? env y).map fun child => ⟨_,.right supported lhs child.property⟩
      | _,_ => none
    else none
  | _ => none

/-- The evaluator recovers every fault admitted by the declarative
relation, even though it may refuse an ambiguous pair of failures. -/
theorem IntegerFault.computed (h : IntegerFault env e why) :
    (integerFault? env e).map Subtype.val = some why := by
  induction h with
  | negate value outside =>
    rw [integerFault?]
    split <;> grind
  | calculate supported lhs rhs exact outside =>
    rw [integerFault?,dite_eq_left supported]
    split <;> grind
  | zero opIs lhs rhs =>
    rcases opIs with rfl | rfl <;> rw [integerFault?,dite_eq_left (by decide)] <;>
      split <;> grind [arithmetic]
  | negated child ih =>
    rw [integerFault?]
    have := child.no_value
    split <;> first | rw [Option.map_map]; exact ih | grind
  | left supported child rhs ih =>
    rw [integerFault?,dite_eq_left supported]
    have := child.no_value
    split <;> first | rw [Option.map_map]; exact ih | grind
  | right supported lhs child ih =>
    rw [integerFault?,dite_eq_left supported]
    have := child.no_value
    split <;> first | rw [Option.map_map]; exact ih | grind

theorem IntegerFault.deterministic (x : IntegerFault env e a) (y : IntegerFault env e b) :
    a = b := Option.some.inj (x.computed.symm.trans y.computed)

def overflow? (env : Scope) (e : Advanced.Expr) : Option (PLift (IntegerOverflow env e)) := do
  let ⟨.overflow,proof⟩ ← integerFault? env e | none
  return ⟨proof⟩

def comparisonOperator (op : BinOp) := [BinOp.eq,.ne,.lt,.le,.gt,.ge].contains op

private def comparison (op : BinOp) (a b : Int) : Bool :=
  match op with
  | .eq => a == b
  | .ne => a != b
  | .lt => a < b
  | .le => a ≤ b
  | .gt => a > b
  | .ge => a ≥ b
  | _ => false

private def null? (env : Scope) (e : Advanced.Expr) : Option Bool :=
  match ref? env e with
  | some v => some v.isNull
  | none => (integer? env e).map Option.isNone

def boolean? (env : Scope) : Advanced.Expr → Option (Option Bool)
  | .null => some none
  | .literal (.bool b) => some (some b)
  | .unary .not e => do return (← boolean? env e).map (!·)
  | .isNull e negated => do return some ((← null? env e) != negated)
  | .binary op x y => do
    guard (comparisonOperator op)
    let a ← integer? env x
    let b ← integer? env y
    let (some m,some n) := (a,b) | return none
    return some (comparison op m n)
  | e => do
    let .flag v ← ref? env e | none
    return v

private def test? (env : Scope) (expr : Option Advanced.Expr) : Option Bool := do
  let some e := expr | return true
  return (← boolean? env e) == some true

/-- Strict integer comparisons can raise while evaluating a reached
condition. A NULL sibling or a Boolean expression outside this fragment
does not certify an arithmetic failure. -/
inductive TestFault (env : Scope) : Option Advanced.Expr → Fault → Prop where
  | negated (bad : TestFault env (some pred) why) : TestFault env (some (.unary .not pred)) why
  | isNull (bad : IntegerFault env e why) : TestFault env (some (.isNull e negated)) why
  | left (supported : comparisonOperator op = true)
      (child : IntegerFault env x why) (rhs : integer? env y = some (some b)) :
      TestFault env (some (.binary op x y)) why
  | right (supported : comparisonOperator op = true)
      (lhs : integer? env x = some (some a)) (child : IntegerFault env y why) :
      TestFault env (some (.binary op x y)) why

abbrev TestOverflow (env : Scope) (pred : Option Advanced.Expr) := TestFault env pred .overflow

theorem TestFault.no_choice (h : TestFault env pred why) : test? env pred = none := by
  induction h with
  | @negated pred _ _ ih =>
    cases b : boolean? env pred with
    | none => simp [test?,boolean?,b]
    | some v => simp [test?,b] at ih
  | isNull bad =>
    have absent := bad.no_value
    cases bad <;> simp [test?,boolean?,null?,ref?,absent]
  | left supported child _ => simp [test?,boolean?,supported,child.no_value]
  | right supported lhs child => simp [test?,boolean?,supported,lhs,child.no_value]

private def predicateFault? (env : Scope) : (e : Advanced.Expr) → Option {why // TestFault env (some e) why}
  | .unary .not e => (predicateFault? env e).map fun err => ⟨_,.negated err.property⟩
  | .isNull e _ => (integerFault? env e).map fun err => ⟨_,.isNull err.property⟩
  | .binary op x y =>
    if supported : comparisonOperator op then
      match lhs : integer? env x, rhs : integer? env y with
      | none,some (some _) =>
        (integerFault? env x).map fun child => ⟨_,.left supported child.property rhs⟩
      | some (some _),none =>
        (integerFault? env y).map fun child => ⟨_,.right supported lhs child.property⟩
      | _,_ => none
    else none
  | _ => none

private def testFault? (env : Scope) : (pred : Option Advanced.Expr) → Option {why // TestFault env pred why}
  | some e => predicateFault? env e
  | none => none

/-- A simple CASE applies ordinary nullable integer equality. A searched
CASE takes only a TRUE arm. The two NULL operands do not compare equal. -/
private def matchesArm? (env : Scope) (subject : Option (Option Int)) (tests : List Advanced.Expr) :
    Option Bool := do
  match subject,tests with
  | none,[expr] => test? env (some expr)
  | some value,items =>
    let values ← items.mapM (integer? env)
    return value.isSome && values.contains value
  | _,_ => none

def choose? (env : Scope) (value : Option (Option Int)) : PLCaseArms → Option (Option PLProgram)
  | .missing => some none
  | .elseArm body => some (some body)
  | .whenArm tests body rest => do
    if ← matchesArm? env value tests then return some body
    choose? env value rest

inductive Finish where
  | normal
  | returned (value : Option Int)
  | failed (why : Fault)
  | jump (continuing : Bool) (target : Option Name)
  deriving Repr, BEq, DecidableEq

def Finish.openJump : Finish → Bool
  | .jump .. => true
  | _ => false

def Finish.control : Finish → Outcome
  | .normal => .normal
  | .returned _ => .returned
  | .failed _ => .raised
  | .jump kind label => .jump kind label

def leave? (label : Option Name) (body : Finish) : Option Finish :=
  match leaveLoop? label body.control with
  | none => none
  | some .normal => some .normal
  | some _ => some body

/-- Taking an EXIT consumes the jump at its lexical target. A CONTINUE
at that same target requests another iteration. The concrete return value
and the particular runtime fault are preserved when they escape. -/
theorem transfer_agrees (label : Option Name) (body : Finish) :
    (leave? label body).map Finish.control = leaveLoop? label body.control := by
  cases body with
  | jump b t =>
    by_cases h : t = none ∨ t = label <;> cases b <;> simp [leave?,leaveLoop?,Finish.control,h]
  | _ => rfl

/-- Iteration over the supplied row-major sequence, or over an arithmetic
progression of int4 indices. The mathematical next value is tested against
the int4 stop before being bound. No host overflow or range materialization. -/
inductive Stream where
  | vector (xs : List (Option Int))
  | range (current last stride : Int)
  deriving Repr

def Stream.next : Stream → Option (Option Int × Stream)
  | .vector [] => none
  | .vector (x :: xs) => some (x,.vector xs)
  | .range i last step => if (step > 0 && i ≤ last) || (step < 0 && i ≥ last) then
      some (some i,.range (i+step) last step) else none

/-- Each integer FOR bound is evaluated and checked before the next.
In particular a NULL lower bound wins over an erroneous BY expression. -/
private def bound? (env : Scope) (e : Advanced.Expr) : ExceptT Fault Option Int :=
  ExceptT.mk <| match integer? env e with
    | some (some n) => some (.ok n)
    | some none => some (.error .nullBound)
    | none => (integerFault? env e).map fun why => .error why.val

private def range? (env : Scope) (reverse : Bool) (lo hi : Advanced.Expr)
    (byStep : Option Advanced.Expr) : Option (Except Fault Stream) :=
  ExceptT.run do
    let a ← bound? env lo
    let b ← bound? env hi
    let step ← bound? env (byStep.getD (.literal (.int 1)))
    if step ≤ 0 then throw .step
    return .range a b (if reverse then -step else step)

private def each? (env : Scope) (expr : Advanced.Expr) : Option (Except Fault Stream) := do
  let some xs ← array? env expr | return .error .nullArray
  return .ok (.vector xs)

private def case? (env : Scope) (subject : Option Advanced.Expr) (arms : PLCaseArms) := do
  let value ← subject.mapM (integer? env)
  choose? env value arms

/-- PL/pgSQL only examines WHEN arms up to the first match. For a
simple CASE an error in a single comparison term is decisive with a
non-NULL subject. Do not impose an order on a list of IN operands. -/
inductive ArmFault (env : Scope) (subject : Option (Option Int)) : PLCaseArms → Fault → Prop where
  | searched (kind : subject = none) (bad : TestFault env (some e) why) :
      ArmFault env subject (.whenArm [e] action rest) why
  | simple (kind : subject = some (some n)) (bad : IntegerFault env e why) :
      ArmFault env subject (.whenArm [e] action rest) why
  | later (skipped : matchesArm? env subject tests = some false)
      (bad : ArmFault env subject rest why) :
      ArmFault env subject (.whenArm tests action rest) why

theorem ArmFault.no_choice (bad : ArmFault env value arms why) : choose? env value arms = none := by
  induction bad with
  | searched kind test => simp [choose?,kind,matchesArm?,test.no_choice]
  | simple kind term => simp [choose?,kind,matchesArm?,term.no_value]
  | later skipped _ ih => simp [choose?,skipped,ih]

private def armFault? (env : Scope) (subject : Option (Option Int)) :
    (arms : PLCaseArms) → Option {why // ArmFault env subject arms why}
  | .whenArm tests _ rest =>
    match h : matchesArm? env subject tests with
    | some true => none
    | some false => (armFault? env subject rest).map fun err => ⟨_,.later h err.property⟩
    | none =>
      match tests with
      | [e] =>
        match subject with
        | none => (testFault? env (some e)).map fun err => ⟨_,.searched rfl err.property⟩
        | some (some _) => (integerFault? env e).map fun err => ⟨_,.simple rfl err.property⟩
        | some none => none
      | _ => none
  | _ => none

inductive CaseFault (env : Scope) : Option Advanced.Expr → PLCaseArms → Fault → Prop where
  | subjectFault (bad : IntegerFault env e why) : CaseFault env (some e) arms why
  | test (result : subject.mapM (integer? env) = some value) (bad : ArmFault env value arms why) :
      CaseFault env subject arms why

theorem CaseFault.no_choice (bad : CaseFault env subject arms why) : case? env subject arms = none := by
  cases bad with
  | subjectFault term => simp [case?,term.no_value]
  | test result arm => simp [case?,result,arm.no_choice]

private def caseFault? (env : Scope) (subject : Option Advanced.Expr) (arms : PLCaseArms) :
    Option {why // CaseFault env subject arms why} :=
  match result : subject.mapM (integer? env) with
  | some v => (armFault? env v arms).map fun err => ⟨_,.test result err.property⟩
  | none =>
    match subject with
    | some e => (integerFault? env e).map fun err => ⟨_,.subjectFault err.property⟩
    | none => none

/-- A scalar FOREACH target remains a local of its declaring block.
A FOR index instead belongs to the loop and can use its loop label. -/
structure Binder where
  name : Name
  label : Option Name
  index : Bool

def Binder.push (slot : Binder) (env : Scope) (value : Option Int) :=
  env.push (if slot.index then slot.label else none) slot.name value

private def usable (name : Name) : Bool :=
  localNameValid name && name != "found" && !name.startsWith "$"

/-! The supported fragment observes no mutable table, clock, transaction
or cursor state. Local loop bindings shadow outer names. Each successful
trace justifies exactly the substatements reached. In particular an
unbounded loop does not fall through merely because it was entered. -/
mutual
  inductive Runs : Scope → PLProgram → Finish → Prop where
    | done : Runs env .done .normal
    | skip (tail : Runs env next out) : Runs env (.skip next) out
    | value (eval : integer? env e = some v) : Runs env (.returnValue e .done) (.returned v)
    | valueFault (fault : IntegerFault env e why) :
        Runs env (.returnValue e .done) (.failed why)
    | branchFault (fault : TestFault env (some pred) why) :
        Runs env (.branch pred yes no next) (.failed why)
    | transferFault (fault : TestFault env pred why) :
        Runs env (.transfer kind target pred next) (.failed why)
    | loopFault (fault : TestFault env pred why) :
        Runs env (.loopStmt label pred body next) (.failed why)
    | branch (test : test? env (some pred) = some b) (taken : Runs env (if b then yes else no) before)
        (tail : After env before next out) : Runs env (.branch pred yes no next) out
    | caseFault (bad : CaseFault env subject arms why) :
        Runs env (.caseStmt subject arms next) (.failed why)
    | chosen (choice : case? env subject arms = some (some action))
        (taken : Runs env action before) (tail : After env before next out) :
        Runs env (.caseStmt subject arms next) out
    | missing (choice : case? env subject arms = some none) :
        Runs env (.caseStmt subject arms next) (.failed .caseMissing)
    | jump (test : test? env pred = some true) :
        Runs env (.transfer kind target pred next) (.jump kind target)
    | stay (test : test? env pred = some false) (tail : Runs env next out) :
        Runs env (.transfer kind target pred next) out
    | zero (test : test? env pred = some false) (rest : Runs env next out) :
        Runs env (.loopStmt label pred body next) out
    | loop (test : test? env pred = some true) (taken : Runs env body before)
        (exit : leave? label before = some result) (tail : After env result next out) :
        Runs env (.loopStmt label pred body next) out
    | range (name : usable i = true) (bounds : range? env rev lo hi step = some values)
        (steps : Traverses env ⟨i,label,true⟩ body values out) :
        Runs env (.forRange label i rev lo hi step body .done) out
    | each (name : usable n = true) (fresh : (env.params.all (fun arg => arg.1 != some n)) = true)
        (array : each? env e = some values) (steps : Traverses env ⟨n,label,false⟩ body values out) :
        Runs env (.declared [.scalar ⟨n,⟨.int,[]⟩,false,false,none⟩]
          (.forEach label n 0 e body .done []) .done) out

  inductive After : Scope → Finish → PLProgram → Finish → Prop where
    | next (rest : Runs env next out) : After env .normal next out
    | abrupt (h : out ≠ .normal) : After env out next out

  inductive Traverses : Scope → Binder → PLProgram → Except Fault Stream → Finish → Prop where
    | fault : Traverses env slot body (.error err) (.failed err)
    | exhausted (endOfStream : stream.next = none) : Traverses env slot body (.ok stream) .normal
    | stopped (element : stream.next = some (x,xs)) (taken : Runs (slot.push env x) body before)
        (exit : leave? slot.label before = some out) : Traverses env slot body (.ok stream) out
    | further (element : stream.next = some (x,xs)) (taken : Runs (slot.push env x) body before)
        (repeatStep : leave? slot.label before = none) (rest : Traverses env slot body (.ok xs) out) :
        Traverses env slot body (.ok stream) out
end

theorem return_fault_iff :
    Runs env (.returnValue e .done) (.failed why) ↔ IntegerFault env e why := by
  constructor
  · intro run
    cases run with
    | valueFault fault => exact fault
  · exact Runs.valueFault

theorem return_overflow_iff :
    Runs env (.returnValue e .done) (.failed .overflow) ↔ IntegerOverflow env e :=
  return_fault_iff

theorem Runs.valueOverflow (fault : IntegerOverflow env e) :
    Runs env (.returnValue e .done) (.failed .overflow) := .valueFault fault

/-! Fuel only bounds proof search. Exhausting fuel gives no derivation,
including on a pure CONTINUE cycle. -/
mutual
  def execute : Nat → (env : Scope) → (p : PLProgram) → Option {o // Runs env p o}
    | 0,_,_ => none
    | _+1,_,.done => some ⟨.normal,.done⟩
    | k+1,env,.skip next => do
      let a ← execute k env next
      return ⟨a.val,.skip a.property⟩
    | _+1,env,.returnValue e .done =>
      match h : integer? env e with
      | some v => some ⟨.returned v,.value h⟩
      | none => (integerFault? env e).map fun fault => ⟨.failed fault.val,.valueFault fault.property⟩
    | k+1,env,.branch pred yes no next => do
      match h : test? env (some pred) with
      | some b =>
        let a ← execute k env (if b then yes else no)
        let z ← resume k env a.val next
        return ⟨z.val,.branch h a.property z.property⟩
      | none => (testFault? env (some pred)).map fun fault => ⟨.failed fault.val,.branchFault fault.property⟩
    | k+1,env,.caseStmt subject arms next => do
      match h : case? env subject arms with
      | some (some action) =>
        let a ← execute k env action
        let z ← resume k env a.val next
        return ⟨z.val,.chosen h a.property z.property⟩
      | some none => return ⟨.failed .caseMissing,.missing h⟩
      | none => (caseFault? env subject arms).map fun err => ⟨.failed err.val,.caseFault err.property⟩
    | k+1,env,.transfer kind target pred next => do
      match h : test? env pred with
      | some true => return ⟨.jump kind target,.jump h⟩
      | some false =>
        let a ← execute k env next
        return ⟨a.val,.stay h a.property⟩
      | none => (testFault? env pred).map fun fault => ⟨.failed fault.val,.transferFault fault.property⟩
    | k+1,env,.loopStmt label pred body next => do
      match h : test? env pred with
      | some false =>
        let z ← execute k env next
        return ⟨z.val,.zero h z.property⟩
      | some true =>
        let a ← execute k env body
        match left : leave? label a.val with
        | some out =>
          let z ← resume k env out next
          return ⟨z.val,.loop h a.property left z.property⟩
        | none => none
      | none => (testFault? env pred).map fun fault => ⟨.failed fault.val,.loopFault fault.property⟩
    | k+1,env,.forRange label i rev lo hi step body .done => do
      if ok : usable i = true then
        match h : range? env rev lo hi step with
        | some values =>
          let a ← traverse k env ⟨i,label,true⟩ body values
          return ⟨a.val,.range ok h a.property⟩
        | none => none
      else none
    | k+1,env,.declared [.scalar ⟨n,⟨.int,[]⟩,false,false,none⟩] (.forEach label name 0 e body .done []) .done => do
      if ok : usable n = true ∧ env.params.all (fun arg => arg.1 != some n) = true ∧ name = n then
        match h : each? env e with
        | some values =>
          let a ← traverse k env ⟨n,label,false⟩ body values
          return ⟨a.val,by rw [ok.2.2]; exact .each ok.1 ok.2.1 h a.property⟩
        | none => none
      else none
    | _,_,_ => none

  def resume : Nat → (env : Scope) → (prior : Finish) → (next : PLProgram) →
      Option {o // After env prior next o}
    | 0,_,_,_ => none
    | k+1,env,prior,next => do
      if h : prior = .normal then
        let a ← execute k env next
        return ⟨a.val,by rw [h]; exact .next a.property⟩
      else return ⟨prior,.abrupt h⟩

  def traverse : Nat → (env : Scope) → (slot : Binder) → (body : PLProgram) →
      (values : Except Fault Stream) → Option {o // Traverses env slot body values o}
    | 0,_,_,_,_ => none
    | _+1,_,_,_,.error err => some ⟨.failed err,.fault⟩
    | k+1,env,slot,body,.ok values => do
      match h : values.next with
      | none => return ⟨.normal,.exhausted h⟩
      | some (x,xs) =>
        let a ← execute k (slot.push env x) body
        match left : leave? slot.label a.val with
        | some out => return ⟨out,.stopped h a.property left⟩
        | none =>
          let rest ← traverse k env slot body (.ok xs)
          return ⟨rest.val,.further h a.property left rest.property⟩
end

/-- FOUND is initialized false in the implicit function frame. A local
of that name shadows it. A standalone PERFORM of an integer literal
processes exactly one row and sets the implicit variable true. -/
private def whenFound (k : Nat) : PLProgram :=
  .branch (.column none "found" none) (.returnValue (.literal (.int k)) .done) .done .done

inductive KnownFound : PLProgram → Nat → Prop where
  | localTrue (bound : k ≤ 2147483647) :
      KnownFound (.declared [.scalar ⟨"found",⟨.bool,[]⟩,false,false,some (.literal (.bool true))⟩]
        (whenFound k) .done) k
  | performed (distinct : usable n = true) (one : v ≤ 2147483647) (bound : k ≤ 2147483647) :
      KnownFound (.declared [.scalar ⟨n,⟨.int,[]⟩,false,false,none⟩]
        (.perform (.literal (.int v)) (whenFound k)) .done) k

private def knownFound? : (p : PLProgram) → Option {k // KnownFound p k}
  | .declared [.scalar ⟨"found",⟨.bool,[]⟩,false,false,some (.literal (.bool true))⟩]
      (.branch (.column none "found" none) (.returnValue (.literal (.int k)) .done) .done .done) .done =>
    if h : k ≤ 2147483647 then some ⟨k,.localTrue h⟩ else none
  | .declared [.scalar ⟨n,⟨.int,[]⟩,false,false,none⟩] (.perform (.literal (.int v))
      (.branch (.column none "found" none) (.returnValue (.literal (.int k)) .done) .done .done)) .done =>
    if h : usable n = true ∧ v ≤ 2147483647 ∧ k ≤ 2147483647 then
      some ⟨k,.performed h.1 h.2.1 h.2.2⟩
    else none
  | _ => none

private def oldFinish : EntryFlow.Value → Finish
  | .returned v => .returned v
  | .noReturn => .normal
  | .nullBound => .failed .nullBound
  | .nullArray => .failed .nullArray

/-- Specialize the earlier parametric model at the *actual* argument,
without substituting a witness used to demonstrate a possible bad call. -/
def specialize : EntryFlow.Route → Parameters → Option Finish
  | .test loop name k v,[(some n,.int x)] =>
    if n == name then some (oldFinish ((EntryFlow.Route.test loop name k v).run x)) else none
  | .range name k,[(some n,.int x)] =>
    if n == name then some (oldFinish ((EntryFlow.Route.range name k).run x)) else none
  | .each,[(none,.vector xs)] => some (oldFinish (EntryFlow.Route.each.run xs))
  | _,_ => none

def prior? (p : PLProgram) (params : Parameters) : Option Finish := do
  let route ← EntryFlow.read? p
  specialize route.val params

def header (r : Routine) : Bool :=
  RoutineContract.headerSupported r && r.properties.isEmpty && r.defaults.isEmpty &&
    r.schema.all (· == "public") && r.result == .scalar ⟨.int,[]⟩

/-! Mutable int4 and Boolean locals and argument slots. A counted loop has its own
index slot and keeps its pending progression outside the store. FOREACH
writes the caller's existing slot. Both loops set FOUND only on exit.
The continuation stack records the lexical scope to pop and the next
statement to visit, so an assignment survives an IF, EXIT or CONTINUE. -/
namespace Store

def putLocal (n : Name) (v : Datum) : List LoopLocal → Option (List LoopLocal)
  | [] => none
  | h :: t =>
    if h.name == n then some ({h with value := v} :: t)
    else (putLocal n v t).map (h :: ·)

def putArgument (n : Name) (v : Datum) : Parameters → Option Parameters
  | [] => none
  | h :: t =>
    if h.1 == some n then some ((some n,v) :: t)
    else (putArgument n v t).map (h :: ·)

/-- The nearest local is changed in place. Neither its label nor a
shadowed slot in the remaining scope can be changed by the assignment. -/
theorem putLocal_first (ok : putLocal n v xs = some ys) :
    ∃ pre slot post, xs = pre ++ slot :: post ∧ slot.name = n ∧
      (∀ a ∈ pre, a.name ≠ n) ∧ ys = pre ++ {slot with value := v} :: post := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons h t ih =>
    by_cases hname : h.name = n
    · simp [putLocal,hname] at ok
      exact ⟨[],h,t,rfl,hname,by simp,by simpa [hname] using ok.symm⟩
    · cases e : putLocal n v t with
      | none => simp [putLocal,hname,e] at ok
      | some s =>
        obtain ⟨pre,slot,post,eq,name,first,new⟩ := ih e
        simp [putLocal,hname,e] at ok
        exact ⟨h :: pre,slot,post,by simp [eq],name,List.forall_mem_cons.mpr ⟨hname,first⟩,by simp [← ok,new]⟩

/-- An assignment to a named parameter changes its positional alias at
the same position. All other arguments keep their identities and values. -/
theorem putArgument_slot (ok : putArgument n v xs = some ys) :
    ∃ pre old post, xs = pre ++ (some n,old) :: post ∧
      ys = pre ++ (some n,v) :: post ∧
      (∀ a ∈ pre, a.1 ≠ some n) ∧ ys[pre.length]? = some (some n,v) := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons h t ih =>
    rcases h with ⟨key,val⟩
    by_cases name : key = some n
    · subst key
      simp [putArgument] at ok
      exact ⟨[],val,t,rfl,ok.symm,by simp,by simp [← ok]⟩
    · cases e : putArgument n v t with
      | none => simp [putArgument,name,e] at ok
      | some s =>
        obtain ⟨pre,old,post,eq,new,first,pos⟩ := ih e
        simp [putArgument,name,e] at ok
        exact ⟨(key,val) :: pre,old,post,by simp [eq],by simp [← ok,new],
          List.forall_mem_cons.mpr ⟨name,first⟩,by simp [← ok,pos]⟩

private def sameScalar : Datum → Datum → Bool
  | .int _,.int _ | .flag _,.flag _ => true
  | _,_ => false

def writeScalar? (env : Scope) (n : Name) (v : Datum) : Option Scope := do
  guard (usable n)
  guard ((env.locals.find? (·.name == n)).all fun slot => !slot.constant && (!slot.required || !v.isNull))
  guard (sameScalar (← ref? env (.column none n none)) v)
  match putLocal n v env.locals with
  | some ls => return {env with locals := ls}
  | none => return {env with params := ← putArgument n v env.params}

def write? (env : Scope) (n : Name) (v : Option Int) := writeScalar? env n (.int v)

theorem constant_preserved {slot : LoopLocal}
    (nearest : env.locals.find? (·.name == n) = some slot) (fixed : slot.constant = true) :
    writeScalar? env n v = none := by
  unfold writeScalar?
  by_cases ok : usable n = true <;> simp [ok,nearest,fixed,guard]

theorem required_preserved {slot : LoopLocal}
    (nearest : env.locals.find? (·.name == n) = some slot) (required : slot.required = true)
    (empty : v.isNull = true) : writeScalar? env n v = none := by
  unfold writeScalar?
  by_cases ok : usable n = true <;> simp [ok,nearest,required,empty,guard]

/-- Counted-loop bounds and the FOREACH array are each evaluated once
on entry. The Boolean records whether at least one iteration ran. -/
inductive Work where
  | statement (p : PLProgram)
  | declare (ds : List PLDeclaration) (bound : Nat) (body : PLProgram)
      (handlers : Option PLHandlers) (next : PLProgram)
  | scan (slot : Binder) (items : Stream) (entered : Bool) (body next : PLProgram)
  | signal (out : Finish)

inductive Frame where
  | tail (pop : Nat) (next : PLProgram)
  | protect (handlers : PLHandlers)
  | handling (why : Fault)
  | cycle (label : Option Name) (pop : Nat) (setsFound : Bool) (again : Work) (next : PLProgram)

structure Cursor where
  env : Scope
  found : Bool
  task : Work
  stack : List Frame

inductive State where
  | active (c : Cursor)
  | stop (out : Finish)

def start (env : Scope) (p : PLProgram) : State := .active ⟨env,false,.statement p,[]⟩

private def pop (env : Scope) (count : Nat) := {env with locals := env.locals.drop count}

/-- Once both values have been established, FALSE dominates AND and
TRUE dominates OR. Otherwise a NULL operand propagates. -/
def conjunction : Option Bool → Option Bool → Option Bool
  | some false,_ | _,some false => some false
  | some true,some true => some true
  | _,_ => none

def disjunction : Option Bool → Option Bool → Option Bool
  | some true,_ | _,some true => some true
  | some false,some false => some false
  | _,_ => none

theorem conjunction_spec (x y : Option Bool) :
    (conjunction x y = some false ↔ x = some false ∨ y = some false) ∧
    (conjunction x y = some true ↔ x = some true ∧ y = some true) := by
  rcases x with _|(_|_) <;> rcases y with _|(_|_) <;> decide

theorem disjunction_spec (x y : Option Bool) :
    (disjunction x y = some true ↔ x = some true ∨ y = some true) ∧
    (disjunction x y = some false ↔ x = some false ∧ y = some false) := by
  rcases x with _|(_|_) <;> rcases y with _|(_|_) <;> decide

/-- The outer Option records incomplete evaluation. SQL NULL is an
evaluated value. No Boolean connective chooses between a fault and a
possible short circuit. PostgreSQL can reorder subexpressions. -/
def truth? (env : Scope) (found : Bool) : Advanced.Expr → Option (Option Bool)
  | .column none "found" none => some (some found)
  | .unary .not e => do return (← truth? env found e).map (!·)
  | .isNull e negated => do
    if let some v := null? env e then return some (v != negated)
    return some ((← truth? env found e).isNone != negated)
  | .binary .and a b => do return conjunction (← truth? env found a) (← truth? env found b)
  | .binary .or a b => do return disjunction (← truth? env found a) (← truth? env found b)
  | .binary op a b => do
    guard (comparisonOperator op)
    if let some v := boolean? env (.binary op a b) then return v
    let x ← truth? env found a
    let y ← truth? env found b
    let (some l,some r) := (x,y) | return none
    return some (comparison op (if l then 1 else 0) (if r then 1 else 0))
  | e => boolean? env e

/-- A fault in an evaluated Boolean expression can escape a strict
comparison with a known non-null Boolean. AND, OR and competing errors
have no propagation rule. -/
inductive FlagFault (env : Scope) (found : Bool) : Advanced.Expr → Fault → Prop where
  | direct (bad : TestFault env (some e) why) : FlagFault env found e why
  | negated (bad : FlagFault env found e why) : FlagFault env found (.unary .not e) why
  | isNull (bad : FlagFault env found e why) : FlagFault env found (.isNull e negated) why
  | left (opOk : comparisonOperator op = true)
      (bad : FlagFault env found x why) (rhs : truth? env found y = some (some b)) :
      FlagFault env found (.binary op x y) why
  | right (opOk : comparisonOperator op = true)
      (lhs : truth? env found x = some (some b)) (bad : FlagFault env found y why) :
      FlagFault env found (.binary op x y) why

private def flagFault? (env : Scope) (found : Bool) :
    (e : Advanced.Expr) → Option {why // FlagFault env found e why}
  | .unary .not a => (flagFault? env found a).map fun bad => ⟨_,.negated bad.property⟩
  | .isNull a negated => do
    if let some bad := predicateFault? env (.isNull a negated) then
      return ⟨bad.val,.direct bad.property⟩
    let bad ← flagFault? env found a
    return ⟨bad.val,.isNull bad.property⟩
  | .binary op a b => do
    if let some bad := predicateFault? env (.binary op a b) then
      return ⟨bad.val,.direct bad.property⟩
    if supported : comparisonOperator op then
      match lhs : truth? env found a, rhs : truth? env found b with
      | none,some (some _) =>
        let bad ← flagFault? env found a
        return ⟨bad.val,.left supported bad.property rhs⟩
      | some (some _),none =>
        let bad ← flagFault? env found b
        return ⟨bad.val,.right supported lhs bad.property⟩
      | _,_ => none
    else none
  | _ => none

private def flag? (env : Scope) (found : Bool) (e : Advanced.Expr) : Option (Except Fault (Option Bool)) := do
  if let some b := truth? env found e then return .ok b
  return .error (← flagFault? env found e).val

private def guard? (env : Scope) (found : Bool) (pred : Option Advanced.Expr) :
    Option (Except Fault Bool) := do
  let some e := pred | return .ok true
  return (← flag? env found e).map (· == some true)

theorem branch_true_iff (env : Scope) (found : Bool) (e : Advanced.Expr) :
    guard? env found (some e) = some (.ok true) ↔ truth? env found e = some (some true) := by
  cases val : truth? env found e with
  | none =>
    cases fault : flagFault? env found e <;> simp [guard?,flag?,val,fault,Except.map]
  | some b => rcases b with _|(_|_) <;> simp [guard?,flag?,val,Except.map]

/-- Searched CASE advances only on FALSE or NULL. A simple Boolean CASE
evaluates its subject once. NULL never matches, even another NULL. -/
private def flagCase? (env : Scope) (found : Bool) (subject : Option (Option Bool)) :
    PLCaseArms → Option (Except Fault PLProgram)
  | .missing => some (.error .caseMissing)
  | .elseArm body => some (.ok body)
  | .whenArm tests body rest => do
    match subject with
    | none =>
      let [e] := tests | none
      match ← guard? env found (some e) with
      | .error why => return .error why
      | .ok true => return .ok body
      | .ok false => flagCase? env found subject rest
    | some v =>
      -- A singleton test is evaluated even for a NULL subject. With
      -- multiple alternatives PostgreSQL can choose an evaluation order.
      if let [e] := tests then
        match ← flag? env found e with
        | .error why => return .error why
        | .ok value =>
          if v.isSome && v == value then return .ok body
          flagCase? env found subject rest
      else
        let choices ← tests.mapM (truth? env found)
        if v.isSome && choices.contains v then return .ok body
        flagCase? env found subject rest

private def selectCase? (env : Scope) (found : Bool) (subject : Option Advanced.Expr)
    (arms : PLCaseArms) : Option (Except Fault PLProgram) := do
  let some e := subject | flagCase? env found none arms
  match case? env subject arms with
  | some (some body) => return .ok body
  | some none => return .error .caseMissing
  | none =>
    if let some bad := caseFault? env subject arms then return .error bad.val
    match ← flag? env found e with
    | .ok b => flagCase? env found (some b) arms
    | .error why => return .error why

private def value? (env : Scope) (e : Advanced.Expr) : Option (Except Fault (Option Int)) := do
  if let some v := integer? env e then return .ok v
  return .error (← integerFault? env e).val

private def scalar? (env : Scope) (found : Bool) (e : Advanced.Expr) : Datum → Option (Except Fault Datum)
  | .int _ => do return (← value? env e).map Datum.int
  | .flag _ => do return (← flag? env found e).map Datum.flag
  | _ => none

/-- A relation-free SELECT has at most one row. WHERE is tested against
the old store, including the old FOUND. A rejected row clears a nullable
target unless STRICT requests no_data_found. If both expressions can
fail, or a skipped projection can fail, planner order is left open. -/
def selected? (strict : Bool) (predicate : Except Fault Bool) (projection : Except Fault Datum) :
    Option (Except Fault (Bool × Datum)) :=
  match predicate,projection with
  | .ok true,.ok v => some (.ok (true,v))
  | .ok true,.error why | .error why,.ok _ => some (.error why)
  | .ok false,.ok v =>
    if strict then some (.error .noDataFound)
    else match v with
      | .int _ => some (.ok (false,.int none))
      | .flag _ => some (.ok (false,.flag none))
      | _ => none
  | _,_ => none

theorem selected_found (h : selected? strict predicate projection = some (.ok (found,v))) :
    predicate = .ok found ∧ (found = false → v.isNull = true) ∧
      (found = true → projection = .ok v) := by
  unfold selected? at h
  split at h <;> try simp at h
  · simp [h.1,h.2]
  · split at h <;> try simp at h
    split at h <;> simp at h <;> simp [h.1,← h.2,Datum.isNull]

theorem selected_strict (predicate : Bool) (v : Datum) :
    selected? true (.ok predicate) (.ok v) = some (.error .noDataFound) ↔ predicate = false := by
  cases predicate <;> simp [selected?]

private def perform? (env : Scope) (found : Bool) (expr : Advanced.Expr) : Option (Except Fault Unit) := do
  if let some result := value? env expr then return result.map (fun _ => ())
  return (← flag? env found expr).map (fun _ => ())

/-- A handler can run only at the first matching alternative. The
absence of a choice proves that every condition missed. -/
theorem chooses_iff (code : String) (hs : PLHandlers) (action : PLProgram) :
    (Initial.choose code hs).map (·.action) = some action ↔ Selects code hs action := by
  constructor
  · cases selected : Initial.choose code hs with
    | none => simp
    | some a => intro eq; cases Option.some.inj eq; exact a.selected
  · intro matchesAction
    induction matchesAction with
    | last hit => simp [Initial.choose,hit]
    | first hit => simp [Initial.choose,hit]
    | later miss _ ih =>
      simp [Initial.choose,miss]
      cases selected : Initial.choose _ _ <;> simp [selected] at ih ⊢
      exact ih

/-- All state changes in this fragment affect PL/pgSQL variables.
Rolling back a protected block does not roll back the local store.
The handler itself is outside the scope of these alternatives. -/
def recover (env : Scope) (found : Bool) (why : Fault) (hs : PLHandlers) (outer : List Frame) : State :=
  match Initial.choose why.sqlstate hs with
  | some selected => .active ⟨env,found,.statement selected.action,.handling why :: outer⟩
  | none => .active ⟨env,found,.signal (.failed why),outer⟩

theorem recover_selected (h : Selects why.sqlstate hs action) :
    recover env found why hs outer = .active ⟨env,found,.statement action,.handling why :: outer⟩ := by
  have chosen := (chooses_iff _ _ _).mpr h
  unfold recover
  split <;> rename_i e <;> simp [e] at chosen
  rw [chosen]

theorem recover_unmatched (miss : ∀ action, ¬ Selects why.sqlstate hs action) :
    recover env found why hs outer = .active ⟨env,found,.signal (.failed why),outer⟩ := by
  unfold recover
  split
  · rename_i pick _
    exact False.elim (miss _ pick.selected)
  · rfl

private def caught : List Frame → Option Fault
  | [] => none
  | .handling why :: _ => some why
  | _ :: rest => caught rest

private def unwind (env : Scope) (found : Bool) (out : Finish) : List Frame → State
  | [] => .stop out
  | .tail count next :: rest =>
    .active ⟨pop env count,found,if out == .normal then .statement next else .signal out,rest⟩
  | .handling _ :: rest => .active ⟨env,found,.signal out,rest⟩
  | .protect hs :: rest =>
    match out with
    | .failed why => recover env found why hs rest
    | _ => .active ⟨env,found,.signal out,rest⟩
  | .cycle label count setsFound again next :: rest =>
    -- A fault skips FOR/FOREACH's final assignment to FOUND.
    if let .failed why := out then
      .active ⟨pop env count,found,.signal (.failed why),rest⟩
    else match leave? label out with
    | none => .active ⟨pop env count,found,again,rest⟩
    | some result =>
      .active ⟨pop env count,setsFound || found,
        if result == .normal then .statement next else .signal result,rest⟩

/-- Without a protected block an error is terminal, even at the
last available step. This preserves the earlier direct failure rule. -/
private def failAt (env : Scope) (found : Bool) (why : Fault) (stack : List Frame) : State :=
  if stack.any (· matches .protect _) then unwind env found (.failed why) stack
  else .stop (.failed why)

theorem failAt_terminal {stack : List Frame} (none : stack.any (· matches .protect _) = false) :
    failAt env found why stack = .stop (.failed why) := by simp [failAt,none]

/-- RAISE evaluates placeholders in order. Their display strings have
no effect on the scalar state or on handler selection. -/
private def format? (env : Scope) (found : Bool) :
    List Advanced.Expr → Option (Except Fault Unit)
  | [] => some (.ok ())
  | .literal (.text _) :: rest => format? env found rest
  | expr :: rest => do
    match ← perform? env found expr with
    | .error why => return .error why
    | .ok _ => format? env found rest

/-- The compiler already validated the condition, format arity, and
option uniqueness. Evaluate only options whose conversion is literal. -/
private def raised? (form : PLRaiseForm) (options : List (PLRaiseOption × Advanced.Expr)) :
    Option Fault := do
  let mut code ← match form with
    | .named n => conditionCodes.lookup n
    | .sqlstate state => some state
    | .format .. | .optionsOnly => some "00000"
  for (key,value) in options do
    if key == .errcode then code ← optionCode? value
    else guard (value matches .literal (.text _) | .literal (.int _))
  return Fault.explicit (if code == "00000" then "P0001" else code)

private def raiseAt? (env : Scope) (found : Bool) (stack : List Frame) (level : PLSeverity)
    (form : PLRaiseForm) (options : List (PLRaiseOption × Advanced.Expr)) (next : PLProgram) :
    Option State := do
  if let .format _ args := form then
    if let .error why ← format? env found args then return failAt env found why stack
  let why ← raised? form options
  if level == .exception then return failAt env found why stack
  return .active ⟨env,found,.statement next,stack⟩

private def condition? (env : Scope) (found : Bool) (stack : List Frame) (e : Advanced.Expr) :
    Option (Except Fault Bool) := do
  match e with
  | .binary op (.column none "sqlstate" none) (.literal (.text value))
  | .binary op (.literal (.text value)) (.column none "sqlstate" none) =>
    guard (validState value && (op == .eq || op == .ne) && (ref? env (.column none "sqlstate" none)).isNone)
    let why ← caught stack
    return .ok ((why.sqlstate == value) == (op == .eq))
  | _ => guard? env found (some e)

private def enter (env : Scope) (found : Bool) (stack : List Frame) (slot : Binder)
    (body next : PLProgram) : Except Fault Stream → State
  | .error why => failAt env found why stack
  | .ok stream => .active ⟨env,found,.scan slot stream false body next,stack⟩

private def command? (env : Scope) (found : Bool) (stack : List Frame) :
    PLProgram → Option State
  | .done => some (unwind env found .normal stack)
  | .skip next => some (.active ⟨env,found,.statement next,stack⟩)
  | .block body next => some (.active ⟨env,found,.statement body,.tail 0 next :: stack⟩)
  | .declared ds body next =>
    some (.active ⟨env,found,.declare ds 0 body none next,stack⟩)
  | .handled ds body hs next =>
    some (.active ⟨env,found,.declare ds 0 body (some hs) next,stack⟩)
  | .rethrow _ => do
    return failAt env found (← caught stack) stack
  | .raiseMessage level msg args next => raiseAt? env found stack level (.format msg args) [] next
  | .raiseStructured level form opts next => raiseAt? env found stack level form opts next
  | .perform expr next => do
    match ← perform? env found expr with
    | .ok _ => return .active ⟨env,true,.statement next,stack⟩
    | .error why => return failAt env found why stack
  | .selectInto [e] strict [n] pred next => do
    let target ← ref? env (.column none n none)
    let condition ← guard? env found pred
    let projected ← scalar? env found e target
    match ← selected? strict condition projected with
    | .ok (row,v) => return .active ⟨← writeScalar? env n v,row,.statement next,stack⟩
    | .error why =>
      let _ ← writeScalar? env n target
      -- STRICT observes zero rows and clears FOUND before raising.
      return failAt env (if why == .noDataFound then false else found) why stack
  | .assign n e next => do
    let target ← ref? env (.column none n none)
    match ← scalar? env found e target with
    | .ok v => return .active ⟨← writeScalar? env n v,found,.statement next,stack⟩
    | .error why =>
      let _ ← writeScalar? env n target
      return failAt env found why stack
  | .returnValue e _ => do
    match ← value? env e with
    | .ok v => return .stop (.returned v)
    | .error why => return failAt env found why stack
  | .branch pred yes no next => do
    match ← condition? env found stack pred with
    | .error why => return failAt env found why stack
    | .ok b => return .active ⟨env,found,.statement (if b then yes else no),.tail 0 next :: stack⟩
  | .caseStmt subject arms next => do
    match ← selectCase? env found subject arms with
    | .ok body => return .active ⟨env,found,.statement body,.tail 0 next :: stack⟩
    | .error why => return failAt env found why stack
  | .transfer continuing label pred next => do
    match ← guard? env found pred with
    | .error why => return failAt env found why stack
    | .ok true => return unwind env found (.jump continuing label) stack
    | .ok false => return .active ⟨env,found,.statement next,stack⟩
  | .loopStmt label pred body next => do
    match ← guard? env found pred with
    | .error why => return failAt env found why stack
    | .ok false => return .active ⟨env,found,.statement next,stack⟩
    | .ok true =>
      let again := Work.statement (.loopStmt label pred body next)
      return .active ⟨env,found,.statement body,.cycle label 0 false again next :: stack⟩
  | .forRange label i rev lo hi byStep body next => do
    guard (usable i)
    return enter env found stack ⟨i,label,true⟩ body next (← range? env rev lo hi byStep)
  | .forEach label n 0 e body next [] => do
    let _ ← write? env n none
    return enter env found stack ⟨n,label,false⟩ body next (← each? env e)
  | _ => none

/-- A step is undefined when the currently reached operation needs facts
outside the scalar store. An absent step never means normal completion. -/
def step? (c : Cursor) : Option State := do
  let ⟨env,found,task,stack⟩ := c
  match task with
  | .statement p => command? env found stack p
  | .signal out => return unwind env found out stack
  | .declare [] bound body handlers next =>
    -- A declaration initializer executes before the block installs its
    -- handlers. Keep successfully initialized locals until the arm exits.
    let outer := Frame.tail bound next :: stack
    if let some hs := handlers then
      guard (["sqlstate","sqlerrm"].all fun name => (ref? env (.column none name none)).isNone)
      return .active ⟨env,found,.statement body,.protect hs :: outer⟩
    return .active ⟨env,found,.statement body,outer⟩
  | .declare (.scalar ⟨n,t,constant,required,init⟩ :: ds) bound body handlers next =>
    guard (usable n && !env.locals.any (·.name == n) && !env.params.any (·.1 == some n))
    let target ← decodeValue t .null
    match ← scalar? env found (init.getD .null) target with
    | .ok v =>
      guard (!required || !v.isNull)
      let base := {env with locals := ⟨none,n,v,constant,required⟩ :: env.locals}
      return .active ⟨base,found,.declare ds (bound+1) body handlers next,stack⟩
    | .error why => return failAt (pop env bound) found why stack
  | .declare .. => none
  | .scan slot stream entered body next =>
    match stream.next with
    | none => return .active ⟨env,entered,.statement next,stack⟩
    | some (v,rest) =>
      let updated ← if slot.index then some (slot.push env v) else write? env slot.name v
      let again := Work.scan slot rest true body next
      let frame := Frame.cycle slot.label (if slot.index then 1 else 0) true again next
      return .active ⟨updated,found,.statement body,frame :: stack⟩

/-- When an error exits a loop, its own bindings disappear, while the
last value of FOUND is unchanged, even for a counted loop. -/
theorem aborted_loop :
    step? ⟨env,found,.signal (.failed why),.cycle lbl n writes again next :: rest⟩ =
      some (.active ⟨{env with locals := env.locals.drop n},found,.signal (.failed why),rest⟩) := rfl

/-- Propagating out of a handler does not reconsider any sibling arm. -/
theorem handler_exit :
    step? ⟨env,found,.signal out,.handling old :: rest⟩ =
      some (.active ⟨env,found,.signal out,rest⟩) := rfl

/-- Reaching a matching block transfers to its selected handler with
the *current* local store, before dropping the block's declarations. -/
theorem signal_selected (h : Selects why.sqlstate hs action) :
    step? ⟨env,found,.signal (.failed why),.protect hs :: rest⟩ =
      some (.active ⟨env,found,.statement action,.handling why :: rest⟩) :=
  congrArg some (recover_selected h)

theorem signal_unmatched (miss : ∀ action, ¬ Selects why.sqlstate hs action) :
    step? ⟨env,found,.signal (.failed why),.protect hs :: rest⟩ =
      some (.active ⟨env,found,.signal (.failed why),rest⟩) :=
  congrArg some (recover_unmatched miss)

/-- Ordinary lexical and loop frames cannot change the diagnostic
that a bare RAISE rethrows. The nearest active arm shadows outer arms. -/
theorem caught_nearest {intervening : List Frame}
    (plain : intervening.all (fun f => !(f matches .handling _)) = true) :
    caught (intervening ++ .handling why :: rest) = some why := by
  induction intervening with
  | nil => rfl
  | cons f fs ih =>
    cases f <;> simp [caught] at plain ih ⊢ <;> exact ih plain

theorem rethrow_nearest {intervening : List Frame}
    (plain : intervening.all (fun f => !(f matches .handling _)) = true) :
    step? ⟨env,found,.statement (.rethrow next),intervening ++ .handling why :: rest⟩ =
      some (failAt env found why (intervening ++ .handling why :: rest)) := by
  simp only [step?,command?,caught_nearest plain]
  rfl

/-- Finite derivations contain exactly the visits to reached statements,
their lexical continuations and the eventual terminal outcome. -/
inductive Terminates : State → Finish → Prop where
  | halt : Terminates (.stop out) out
  | next (edge : step? c = some s) (rest : Terminates s out) : Terminates (.active c) out

theorem Terminates.unique (left : Terminates s x) (right : Terminates s y) : x = y := by
  induction left generalizing y with
  | halt => cases right; rfl
  | next edge _ ih =>
    cases right with
    | next edge' rest =>
      rw [Option.some.inj (edge'.symm.trans edge)] at rest
      exact ih rest

def run : Nat → (s : State) → Option {out // Terminates s out}
  | 0,_ => none
  | _ + 1,.stop out => some ⟨out,.halt⟩
  | k + 1,.active c => do
    match h : step? c with
    | none => none
    | some t =>
      let result ← run k t
      return ⟨result.val,.next h result.property⟩

/-- Every finite derivation can be recovered with enough fuel, and all
larger budgets preserve the answer. -/
theorem Terminates.recover (h : Terminates s out) :
    ∃ k, ∀ m ≥ k, (run m s).map Subtype.val = some out := by
  induction h with
  | halt =>
    refine ⟨1,?_⟩
    intro m hm
    cases m with
    | zero => omega
    | succ m => rfl
  | @next c t out edge rest ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k+1,?_⟩
    intro m hm
    cases m with
    | zero => omega
    | succ m =>
      have found := hk m (by omega)
      cases e : run m t with
      | none => simp [e] at found
      | some a =>
        rw [run]
        split
        · rename_i bad
          rw [edge] at bad
          contradiction
        · rename_i b step
          have same := Option.some.inj (step.symm.trans edge)
          subst b
          rw [e] at found ⊢
          exact found

/-- A write to the innermost loop index changes what is read in the body.
Discarding the loop's index restores the original scope, including any
outer local or argument of the same name. -/
theorem index_write {env : Scope} (label : Option Name) (old v : Option Int)
    (name : usable n = true) :
    write? (env.push label n old) n v = some (env.push label n v) ∧
    integer? (env.push label n v) (.column none n none) = some v ∧
    pop (env.push label n v) 1 = env := by
  refine ⟨?_,?_,rfl⟩
  · simp [write?,writeScalar?,ref?,sameScalar,name,Scope.push,putLocal,guard]
  · simp [integer?,ref?,Scope.push]

/-- Exhaustion writes the loop's visited flag, independently of FOUND
before entry or from a nested loop. -/
theorem scan_done {stream : Stream} (exhausted : stream.next = none) :
    step? ⟨env,prior,.scan slot stream entered body next,stack⟩ =
      some (.active ⟨env,entered,.statement next,stack⟩) := by
  simp [step?,exhausted]

/-- Proof search yields an outcome for some finite budget exactly when
there is a finite trace to that outcome. -/
theorem run_iff : (∃ k, (run k s).map Subtype.val = some out) ↔ Terminates s out := by
  constructor
  · rintro ⟨k,h⟩
    cases got : run k s with
    | none => simp [got] at h
    | some val =>
      have eq : val.val = out := by simpa [got] using h
      exact eq ▸ val.property
  · intro h
    obtain ⟨k,large⟩ := h.recover
    exact ⟨k,large k (Nat.le_refl k)⟩

end Store

inductive Evaluated (r : Routine) (args : Inputs) (p : PLProgram) : Finish → Prop where
  | inputs (present : r.arguments.isEmpty = false) (supplied : args.explicit = true)
      (trace : Runs ⟨r.name,args.params,[]⟩ p out) : Evaluated r args p out
  | store (present : r.arguments.isEmpty = false) (supplied : args.explicit = true)
      (old : execute 512 ⟨r.name,args.params,[]⟩ p = none)
      (trace : Store.Terminates (Store.start ⟨r.name,args.params,[]⟩ p) out) :
      Evaluated r args p out
  | closedStore (closed : r.arguments.isEmpty = true) (supplied : args.explicit = true)
      (old : knownFound? p = none)
      (trace : Store.Terminates (Store.start ⟨r.name,args.params,[]⟩ p) out) :
      Evaluated r args p out
  | found (closed : r.arguments.isEmpty = true) (trace : KnownFound p k) :
      Evaluated r args p (.returned (some (Int.ofNat k)))

private def evaluate? (r : Routine) (args : Inputs) (p : PLProgram) :
    Option {o // Evaluated r args p o} := do
  if h : r.arguments.isEmpty = true then
    match old : knownFound? p with
    | some a => return ⟨_,.found h a.property⟩
    | none =>
      if supplied : args.explicit = true then
        let a ← Store.run 2048 (Store.start ⟨r.name,args.params,[]⟩ p)
        return ⟨a.val,.closedStore h supplied old a.property⟩
      else none
  if ok : r.arguments.isEmpty = false ∧ args.explicit = true then
    match old : execute 512 ⟨r.name,args.params,[]⟩ p with
    | some a => return ⟨a.val,.inputs ok.1 ok.2 a.property⟩
    | none =>
      let a ← Store.run 2048 (Store.start ⟨r.name,args.params,[]⟩ p)
      return ⟨a.val,.store ok.1 ok.2 old a.property⟩
  else none

structure Certificate (r : Routine) (schema : String) (cat : Catalog) (caller : Caller) where
  signature : header r = true
  args : Inputs
  inputs : decode? schema r.arguments = some args
  block : PLProgram
  language : r.body = .plpgsql block
  context : Context
  bound : RoutineContract.plContext? r cat caller = some context
  statements : Compiled .basicV37 context context.entryLocals block
  result : Finish
  execution : Evaluated r args block result
  closed : result.openJump = false
  compatible : prior? block args.params = none ∨ prior? block args.params = some result

theorem Certificate.recovers {r schema cat caller} (c : Certificate r schema cat caller) {expected}
    (old : prior? c.block c.args.params = some expected) : c.result = expected := by
  rcases c.compatible with h | h
  · rw [h] at old; contradiction
  · exact Option.some.inj (h.symm.trans old)

def check? (r : Routine) (schema : String) (cat : Catalog) (caller : Caller) :
    Option (Certificate r schema cat caller) := do
  if ok : header r = true then
    match inputs : decode? schema r.arguments, lang : r.body, bound : RoutineContract.plContext? r cat caller with
    | some args,.plpgsql p,some ctx =>
      let ⟨compiled⟩ ← (checkCompiled .basicV37 ctx 1024 ctx.entryLocals p).toOption
      let run ← evaluate? r args p
      if h : run.val.openJump = false ∧
          (prior? p args.params = none ∨ prior? p args.params = some run.val) then
        return ⟨ok,args,inputs,p,lang,ctx,bound,compiled,run.val,run.property,h.1,h.2⟩
      else none
    | _,_,_ => none
  else none

def Finish.issue : Finish → Option Diagnostic
  | .normal => some ⟨"postgresql.2F005","This call reaches the end of the function without RETURN"⟩
  | .failed (.raised code) => some ⟨"postgresql." ++ code.val,"An explicit RAISE escaped the block"⟩
  | .failed .nullBound => some ⟨"postgresql.22004","A FOR bound or BY expression is NULL"⟩
  | .failed .nullArray => some ⟨"postgresql.22004","The FOREACH array expression is NULL"⟩
  | .failed .step => some ⟨"postgresql.22023","The BY value must be positive"⟩
  | .failed .divisionByZero => some ⟨"postgresql.22012","Division by zero in a reached int4 expression"⟩
  | .failed .overflow => some ⟨"postgresql.22003","Integer out of range in a reached int4 expression"⟩
  | .failed .noDataFound => some ⟨"postgresql.P0002","SELECT INTO STRICT found no rows"⟩
  | .failed .caseMissing => some ⟨"postgresql.20000","No CASE arm matched and ELSE is absent"⟩
  | .returned _ | .jump .. => none

theorem overflow_issue_iff (o : Finish) :
    o.issue.map (·.code) = some "postgresql.22003" ↔ o = .failed .overflow := by
  cases o with
  | normal => decide
  | failed why =>
    cases why <;> first | decide | skip
    rename_i code
    have ne : "postgresql." ++ code.val ≠ "postgresql." ++ "22003" :=
      fun eq => code.property.1 ((String.append_right_inj _).mp eq)
    simp [Finish.issue]
    exact ne
  | _ => simp [Finish.issue]

theorem division_issue_iff (o : Finish) :
    o.issue.map (·.code) = some "postgresql.22012" ↔ o = .failed .divisionByZero := by
  cases o with
  | normal => decide
  | failed why =>
    cases why <;> first | decide | skip
    rename_i code
    have ne : "postgresql." ++ code.val ≠ "postgresql." ++ "22012" :=
      fun eq => code.property.2 ((String.append_right_inj _).mp eq)
    simp [Finish.issue]
    exact ne
  | _ => simp [Finish.issue]

/-- Successful invocation certifies an explicit scalar RETURN, including
RETURN of a null value. A transfer can never masquerade as success. -/
theorem Certificate.success_iff {r schema cat caller} (c : Certificate r schema cat caller) :
    c.result.issue = none ↔ ∃ value, c.result = .returned value := by
  have closed := c.closed
  cases result : c.result with
  | failed err => cases err <;> simp [Finish.issue]
  | jump continuing label => rw [result] at closed; contradiction
  | _ => simp [Finish.issue]

private def rule : PLProgram → String
  | .handled .. => "exception-block"
  | .perform .. => "perform-found"
  | .selectInto .. => "select-into"
  | .declared _ (.forEach ..) _ => "foreach"
  | .declared _ (.perform ..) _ => "perform-found"
  | .declared [.scalar ⟨"found",_,_,_,_⟩] .. => "local-found"
  | .declared (.scalar ⟨_,⟨.bool,[]⟩,_,_,_⟩ :: _) .. => "local-boolean"
  | .declared .. => "local-integer"
  | .forRange .. => "integer-range"
  | .caseStmt .. => "case"
  | .loopStmt _ none .. => "loop"
  | .loopStmt .. => "while"
  | .branch .. => "if"
  | _ => "scalar"

def Certificate.fields {r schema cat caller} (c : Certificate r schema cat caller) : List (String × Lean.Json) :=
  let args := c.args.params.map (fun a => a.2.json)
  let facts := [("rule",Lean.toJson (rule c.block)),("arguments",Lean.toJson args),
    ("entryFlowCompared",Lean.toJson (prior? c.block c.args.params).isSome)]
  let result : List (String × Lean.Json) := match c.result with
    | .returned n => [("outcome","returned"),("value",Lean.toJson n)]
    | .normal => [("outcome","fallthrough"),("sqlstate","2F005")]
    | .failed why => [("outcome","error"),("sqlstate",Lean.toJson why.sqlstate)]
    | .jump .. => []
  [("controlStage","function-invocation"),("invocationFlow",Lean.Json.mkObj (facts ++ result))]

def conditions := [
  "The selected zero- or fixed-input scalar function is installed successfully. The supplied positional values are the already evaluated invocation arguments, with empty or one-dimensional int4 arrays in order and lower bound one for nonempty arrays.",
  "Stock PostgreSQL 16.15 PL/pgSQL, default name resolution, unshadowed built-ins, no hooks, sufficient resources and privileges. This result describes only the indicated call."]
end SQLean.PLpgSQL.InvocationFlow
