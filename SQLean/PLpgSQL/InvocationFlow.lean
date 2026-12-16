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

private def checked (x : Int) : Option Int := do
  guard (-2147483648 ≤ x && x ≤ 2147483647)
  return x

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
  value : Option Int

structure Scope where
  function : Name
  params : Parameters
  locals : List LoopLocal := []

private def Scope.push (env : Scope) (label : Option Name) (name : Name) (v : Option Int) : Scope :=
  { env with locals := ⟨label,name,v⟩ :: env.locals }

private def ref? (env : Scope) : Advanced.Expr → Option Datum
  | .parameter (.numbered n) => do
    guard (0 < n)
    return (← env.params[n-1]?).2
  | .column owner name none => do
    if let some localVar := env.locals.find? (fun v => v.name == name && (owner.isNone || v.label == owner)) then
      return .int localVar.value
    guard (owner.all (· == env.function))
    return (← env.params.find? (·.1 == some name)).2
  | _ => none

private def array? (env : Scope) (expr : Advanced.Expr) : Option (Option (List (Option Int))) := do
  let .vector v ← ref? env expr | none
  return v

private def arithmetic (op : BinOp) (a b : Int) : Option Int := do
  match op with
  | .add => checked (a+b)
  | .sub => checked (a-b)
  | .mul => checked (a*b)
  | _ => none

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
    guard ([BinOp.add,.sub,.mul].contains op)
    let a ← integer? env x
    let b ← integer? env y
    let (some m,some n) := (a,b) | return none
    return some (← arithmetic op m n)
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
    guard ([BinOp.eq,.ne,.lt,.le,.gt,.ge].contains op)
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

inductive Fault where
  | nullBound | nullArray | step | caseMissing
  deriving Repr, BEq, DecidableEq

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

private def range? (env : Scope) (reverse : Bool) (lo hi : Advanced.Expr)
    (byStep : Option Advanced.Expr) : Option (Except Fault Stream) := do
  let some a ← integer? env lo | return .error .nullBound
  let some b ← integer? env hi | return .error .nullBound
  let some step ← integer? env (byStep.getD (.literal (.int 1))) | return .error .nullBound
  if step ≤ 0 then return .error .step
  return .ok (.range a b (if reverse then -step else step))

private def each? (env : Scope) (expr : Advanced.Expr) : Option (Except Fault Stream) := do
  let some xs ← array? env expr | return .error .nullArray
  return .ok (.vector xs)

private def case? (env : Scope) (subject : Option Advanced.Expr) (arms : PLCaseArms) := do
  let value ← subject.mapM (integer? env)
  choose? env value arms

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
    | branch (test : test? env (some pred) = some b) (taken : Runs env (if b then yes else no) before)
        (tail : After env before next out) : Runs env (.branch pred yes no next) out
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
      | none => none
    | k+1,env,.branch pred yes no next => do
      match h : test? env (some pred) with
      | some b =>
        let a ← execute k env (if b then yes else no)
        let z ← resume k env a.val next
        return ⟨z.val,.branch h a.property z.property⟩
      | none => none
    | k+1,env,.caseStmt subject arms next => do
      match h : case? env subject arms with
      | some (some action) =>
        let a ← execute k env action
        let z ← resume k env a.val next
        return ⟨z.val,.chosen h a.property z.property⟩
      | some none => return ⟨.failed .caseMissing,.missing h⟩
      | none => none
    | k+1,env,.transfer kind target pred next => do
      match h : test? env pred with
      | some true => return ⟨.jump kind target,.jump h⟩
      | some false =>
        let a ← execute k env next
        return ⟨a.val,.stay h a.property⟩
      | none => none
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
      | none => none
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

inductive Evaluated (r : Routine) (args : Inputs) (p : PLProgram) : Finish → Prop where
  | inputs (present : r.arguments.isEmpty = false) (supplied : args.explicit = true)
      (trace : Runs ⟨r.name,args.params,[]⟩ p out) : Evaluated r args p out
  | found (closed : r.arguments.isEmpty = true) (trace : KnownFound p k) :
      Evaluated r args p (.returned (some (Int.ofNat k)))

private def evaluate? (r : Routine) (args : Inputs) (p : PLProgram) :
    Option {o // Evaluated r args p o} := do
  if h : r.arguments.isEmpty = true then
    let a ← knownFound? p
    return ⟨_,.found h a.property⟩
  if ok : r.arguments.isEmpty = false ∧ args.explicit = true then
    let a ← execute 512 ⟨r.name,args.params,[]⟩ p
    return ⟨a.val,.inputs ok.1 ok.2 a.property⟩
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

def Fault.sqlstate : Fault → String
  | .nullBound | .nullArray => "22004"
  | .step => "22023"
  | .caseMissing => "20000"

def Finish.issue : Finish → Option Diagnostic
  | .normal => some ⟨"postgresql.2F005","This call reaches the end of the function without RETURN"⟩
  | .failed .nullBound => some ⟨"postgresql.22004","A FOR bound or BY expression is NULL"⟩
  | .failed .nullArray => some ⟨"postgresql.22004","The FOREACH array expression is NULL"⟩
  | .failed .step => some ⟨"postgresql.22023","The BY value must be positive"⟩
  | .failed .caseMissing => some ⟨"postgresql.20000","No CASE arm matched and ELSE is absent"⟩
  | .returned _ | .jump .. => none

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
  | .declared _ (.forEach ..) _ => "foreach"
  | .declared _ (.perform ..) _ => "perform-found"
  | .declared .. => "local-found"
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
