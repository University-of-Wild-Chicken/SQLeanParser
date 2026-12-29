import SQLean.PLpgSQL.CommandArguments

/-! First use of a protected dynamic SELECT or VALUES with scalar INTO.
A command may raise before cardinality is known. Only a completed last
command can supply the INTO target. A strict cardinality failure leaves
the target's old value available to the selected exception handler. -/
namespace SQLean.PLpgSQL.DynamicInto

open Advanced SelectContract
open Lean (Json toJson)

abbrev Cell := Option Int
abbrev E := Advanced.Expr

inductive Stage where
  | format | command | parse | parameter | binding | planning | evaluation | cardinality
  | assertion (assigned : Cell)
  deriving Repr, DecidableEq

def Stage.name : Stage → String
  | .format => "format" | .command => "command" | .parse => "parse"
  | .binding => "binding" | .planning => "planning"
  | .parameter => "parameter" | .evaluation => "evaluation" | .cardinality => "cardinality"
  | .assertion _ => "assertion"

structure Failure where
  stage : Stage
  state : String
  deriving DecidableEq, Repr

/-- An empty list and a list containing SQL NULL have different counts.
The outer option is absent only when the scan order matters but is not known. -/
structure Rows where
  count : Nat
  first : Option Cell
  deriving Repr, DecidableEq

inductive Result where
  | failed (issue : Failure)
  | rows (data : Rows)
  deriving DecidableEq, Repr

def assign (strict : Bool) : Result → Result
  | .failed problem => .failed problem
  | .rows rows =>
    if !strict || rows.count == 1 then .rows rows
    else if rows.count == 0 then .failed ⟨.cardinality,"P0002"⟩
    else .failed ⟨.cardinality,"P0003"⟩

theorem strict_one : assign true (.rows xs) = .rows xs ↔ xs.count = 1 := by
  unfold assign
  split <;> simp_all
  split <;> simp_all

theorem failure_first (strict : Bool) (f : Failure) : assign strict (.failed f) = .failed f := rfl

structure Order where
  desc : Bool
  nullsFirst : Bool

def Order.before (o : Order) : Cell → Cell → Bool
  | none,none => true
  | none,_ => o.nullsFirst
  | _,none => !o.nullsFirst
  | some x,some y => if o.desc then x ≥ y else x ≤ y

def ordered (ord : Option Order) (xs : List Cell) :=
  match ord with
  | none => xs
  | some o => xs.mergeSort o.before

theorem ordered_perm (ord : Option Order) (xs : List Cell) : (ordered ord xs).Perm xs := by
  cases ord
  · exact List.Perm.refl _
  · exact List.mergeSort_perm _ _

private theorem Order.trans (o : Order) (a b c : Cell) :
    o.before a b → o.before b c → o.before a c := by
  cases a <;> cases b <;> cases c <;> cases d : o.desc <;> cases n : o.nullsFirst <;>
    simp [Order.before,d,n] <;> omega

private theorem Order.total (o : Order) (a b : Cell) : o.before a b || o.before b a := by
  cases a <;> cases b <;> cases d : o.desc <;> cases n : o.nullsFirst <;>
    simp [Order.before,d,n] <;> omega

private theorem Order.antisymm (o : Order) (a b : Cell) :
    o.before a b → o.before b a → a = b := by
  cases a <;> cases b <;> cases d : o.desc <;> cases n : o.nullsFirst <;>
    simp [Order.before,d,n] <;> omega

private theorem Order.sorted_unique (o : Order) {xs ys : List Cell}
    (h : xs.Perm ys) (left : xs.Pairwise (fun a b => o.before a b)) (right : ys.Pairwise (fun a b => o.before a b)) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact h.symm.eq_nil.symm
  | cons a xs ih =>
    cases ys with
    | nil => exact h.eq_nil
    | cons b ys =>
      have eq : a = b := by
        by_cases same : a = b
        · exact same
        · have ab := h.mem_iff.mpr (List.mem_cons_self (a := b) (l := ys))
          have ba := h.mem_iff.mp (List.mem_cons_self (a := a) (l := xs))
          exact o.antisymm a b
            (List.rel_of_pairwise_cons left ((List.mem_cons.mp ab).resolve_left (Ne.symm same)))
            (List.rel_of_pairwise_cons right ((List.mem_cons.mp ba).resolve_left same))
      subst b
      exact congrArg (List.cons a) (ih h.cons_inv (List.pairwise_cons.mp left).2 (List.pairwise_cons.mp right).2)

/-- Sorting a nullable int4 column removes any dependence on the input
scan order, including when the first row is selected after OFFSET. -/
theorem ordered_unique {xs ys : List Cell} (perm : xs.Perm ys) (o : Order) :
    ordered (some o) xs = ordered (some o) ys :=
  o.sorted_unique ((ordered_perm _ xs).trans (perm.trans (ordered_perm _ ys).symm))
    (List.pairwise_mergeSort o.trans o.total xs)
    (List.pairwise_mergeSort o.trans o.total ys)

def window (ord : Option Order) (offset limit : Nat) (xs : List Cell) : Rows :=
  let selected := ((ordered ord xs).drop offset).take limit
  let first := if selected.isEmpty then some none
    else if ord.isSome || xs.all (· == xs.head?.join) then selected.head?
    else none
  ⟨selected.length,first⟩

theorem ordered_window {xs ys : List Cell} (perm : xs.Perm ys) (o : Order) (off lim : Nat) :
    window (some o) off lim xs = window (some o) off lim ys := by
  simp [window,ordered_unique perm o]

theorem window_count (ord : Option Order) (off lim : Nat) (xs : List Cell) :
    (window ord off lim xs).count = min lim (xs.length - off) := by
  simp [window,(ordered_perm ord xs).length_eq]

theorem cardinality_independent {xs ys : List Cell} (perm : xs.Perm ys) (off lim : Nat)
    (a b : Option Order) :
    (window a off lim xs).count = (window b off lim ys).count := by
  rw [window_count,window_count,perm.length_eq]

private def amount? (fallback : Nat) : Option E → Option Nat
  | none => some fallback
  | some (.literal (.int n)) => do guard (n ≤ 2147483647); return n
  | _ => none

private def order? : List Advanced.OrderBy → Option (Option Order)
  | [] => some none
  | [⟨.literal (.int 1),.basic desc,nf⟩] => some (some ⟨desc,nf.getD desc⟩)
  | _ => none

/-- The integer environment for a dynamic command consists only of
the USING values. PL variables are deliberately absent. -/
def scope (values : List Cell) : InvocationFlow.Scope :=
  ⟨"",values.map fun n => (none,.int n),[]⟩

theorem using_position {values : List Cell} {i : Nat} (found : values[i]? = some v) :
    (scope values).params[i]? = some (none,InvocationFlow.Datum.int v) := by
  simp [scope,found]

structure Atom where
  expr : E
  missing : Bool

/-- Only integer-valued atoms have a closed OID. A typed NULL has already
had its type fixed before it becomes an untyped internal datum. -/
private def atom? (arity : Nat) : E → Option Atom
  | .parameter (.numbered n) => do
    guard (n ≤ 2147483647)
    return ⟨.parameter (.numbered n),n == 0 || n > arity⟩
  | .cast .null ⟨.int,[]⟩ => some ⟨.null,false⟩
  | e@(.literal (.int n)) | e@(.unary .neg (.literal (.int n))) => do
    guard (n ≤ 2147483647)
    return ⟨e,false⟩
  | _ => none

/-- Normalize every int4 subtree before evaluation. Missing parameter
references anywhere in the tree must win over arithmetic failures.
IntegerFault only classifies a nested failure when the other branch is
a known nonnull value. Competing or nullable failures remain open. -/
private def arithmetic? (arity : Nat) : E → Option Atom
  | .binary op a b => do
    guard (InvocationFlow.arithmeticOperator op)
    let x ← arithmetic? arity a
    let y ← arithmetic? arity b
    return ⟨.binary op x.expr y.expr,x.missing || y.missing⟩
  | .unary .neg e => do
    let x ← arithmetic? arity e
    return ⟨.unary .neg x.expr,x.missing⟩
  | e => atom? arity e

private def predicate? (arity : Nat) : Option E → Option Atom
  | none => some ⟨.literal (.bool true),false⟩
  | some e@(.literal (.bool _)) => some ⟨e,false⟩
  | some (.isNull e neg) => do
    let x ← atom? arity e
    return ⟨.isNull x.expr neg,x.missing⟩
  | some (.binary op a b) => do
    guard (InvocationFlow.comparisonOperator op)
    let x ← atom? arity a
    let y ← atom? arity b
    return ⟨.binary op x.expr y.expr,x.missing || y.missing⟩
  | _ => none

/-- A single SELECT or VALUES can feed an INTO destination or a set
receiver. Both share the same parameter and integer evaluation rules. -/
structure Selection where
  ord : Option Order
  offset : Nat
  limit : Nat
  cells : List Cell
  /-- INTO and FOR assign the first attribute and allow assignment
  coercion. A SETOF integer tuple receiver needs the exact descriptor. -/
  exactInt4 : Bool

def Selection.summary (s : Selection) : Rows :=
  window s.ord s.offset s.limit s.cells

def Selection.selected (s : Selection) : List Cell :=
  ((ordered s.ord s.cells).drop s.offset).take s.limit

theorem Selection.count (s : Selection) : s.selected.length = s.summary.count := rfl

private def missing : Except Failure Selection := .error ⟨.parameter,"42P02"⟩

def selection? (values : List Cell) (q : Advanced.Query) : Option (Except Failure Selection) := do
  guard (q.ctes.isEmpty && !q.recursive && q.locking.isEmpty)
  let ord ← order? q.orderBy
  let off ← amount? 0 q.offset
  let lim ← amount? 2147483647 q.limit
  let env := scope values
  let arity := values.length
  match q.body with
  | .values rows =>
    guard (!rows.isEmpty)
    let atoms ← rows.mapM fun row => do
      let [e] := row | none
      atom? arity e
    if atoms.any (·.missing) then return missing
    let vs ← atoms.mapM fun a => InvocationFlow.integer? env a.expr
    return .ok ⟨ord,off,lim,vs,true⟩
  | .select s =>
    let Advanced.SelectItem.expression e _ :: rest := s.items | none
    guard (s == {items := s.items,whereClause := s.whereClause})
    -- Dynamic SQL has no implicit range table for PL input or local names.
    if e matches .column none _ none then
      guard (rest.isEmpty && s.whereClause.all (fun t => t matches .literal (.bool _)))
      return .error ⟨.binding,"42703"⟩
    -- An int4 value widened to int8 or rendered as stock decimal text
    -- round trips exactly through assignment back to an int4 variable.
    let (source,unchanged) := match e with
      | .cast x ⟨.bigInt,[]⟩ | .cast x ⟨.text,[]⟩ => (x,false)
      | .cast x ⟨.int,[]⟩ => if x == Advanced.Expr.null then (e,true) else (x,true)
      | _ => (e,true)
    let x ← arithmetic? arity source
    let extra ← rest.mapM fun item => do
      let Advanced.SelectItem.expression other _ := item | none
      arithmetic? arity other
    let p ← predicate? arity s.whereClause
    if x.missing || extra.any (·.missing) || p.missing then return missing
    -- Ignored columns are still evaluated. Require each to be total.
    guard (extra.all fun a => (InvocationFlow.integer? env a.expr).isSome)
    let passes := (← InvocationFlow.boolean? env p.expr) == some true
    let exactInt4 := unchanged && rest.isEmpty
    if let some v := InvocationFlow.integer? env x.expr then
      return .ok ⟨ord,off,lim,if passes then [v] else [],exactInt4⟩
    let fault ← InvocationFlow.integerFault? env x.expr
    -- A constant int4 tree is folded before LIMIT, OFFSET and one-time
    -- filters. With parameters and a suppressed row we defer the fault.
    if !passes || lim == 0 || off != 0 || !exactInt4 then
      guard (!(← arithmetic? 0 source).missing)
      return .error ⟨.planning,fault.val.sqlstate⟩
    return .error ⟨.evaluation,fault.val.sqlstate⟩
  | _ => none

private def query? (values : List Cell) (q : Advanced.Query) : Option Result := do
  match ← selection? values q with
  | .ok s => return .rows s.summary
  | .error f => return .failed f

/-- Scalar assignment uses the first attribute of the selected rows.
The descriptor restriction for SETOF integer does not apply here. -/
theorem assignment_rows (select : selection? values q = some (.ok s)) :
    query? values q = some (.rows s.summary) := by
  simp [query?,select]

/-- Discard intermediate row counts. A failing statement takes priority
over both the remaining statements and the last-command INTO check. -/
def batch? (values : List Cell) (last : Advanced.Query) : List WithBody → Option Result
  | [] => query? values last
  | .query q :: rest => do
    match ← query? values q with
    | .failed f => return .failed f
    | .rows _ => batch? values last rest
  | _ => none

theorem batch_failed (earlier : query? values first = some (.failed f)) :
    batch? values last (.query first :: rest) = some (.failed f) := by
  simp [batch?,earlier]

theorem batch_rows (earlier : query? values first = some (.rows rows)) :
    batch? values last (.query first :: rest) = batch? values last rest := by
  simp [batch?,earlier]

def execute? (values : List Cell) (text : String) : Option Result := do
  guard (text.utf8ByteSize ≤ 4096 && !text.contains (Char.ofNat 0))
  if let some state := PostgresGrammar.routineBodyError? text then
    return .failed ⟨.parse,state⟩
  if emptyDynamicText text then return .failed ⟨.parse,"42601"⟩
  match ← CommandBinding.template text with
  | .template (.query q) => query? values q
  | .batch first mid (.query last) => batch? values last (first :: mid)
  | _ => none

/-- A command reaching an exception handler leaves the initialized
target untouched. A successful zero-row assignment writes SQL NULL. -/
structure Frame where
  env : CommandArguments.Env
  source : E
  operand : List E
  strict : Bool
  target : Name
  initial : Cell
  texts : List Name
  returns : Option TypeName
  normal : PLProgram
  handlers : PLHandlers

private def simpleLocal : PLDeclaration → Bool
  | .scalar d => !d.notNull && !d.constant &&
    (d.type == ⟨.int,[]⟩ || d.type == ⟨.text,[]⟩)
  | _ => false

private def body? (arguments : CommandArguments.Env) (returns : Option TypeName)
    (program : PLProgram) : Option Frame := do
  let .handled ds body handlers .done := program | none
  guard (knownHandlers handlers && ds.all simpleLocal)
  let .executeSQL (.runtime source) args (.into strict [target]) tail := body | none
  let env ← ds.foldlM CommandArguments.localDecl arguments
  let locals := env.filter (!·.formal)
  let [x] := locals.filter (·.name == some target) | none
  let .integer initial := x.value | none
  let texts := locals.filterMap fun item => if item.value matches .text _ then item.name else none
  return ⟨env,source,args,strict,target,initial,texts,returns,tail,handlers⟩

def frame? (routine : Routine) (schema : String) : Option Frame := do
  guard (RoutineContract.headerSupported routine && routine.properties.isEmpty &&
    !routine.arguments.isEmpty && routine.defaults.isEmpty &&
    routine.arguments.all (fun a => a.type == ⟨.int,[]⟩ || a.type == ⟨.text,[]⟩))
  let .scalar ⟨returns,[]⟩ := routine.result | none
  guard (returns == .int || returns == .text || returns == .bool)
  let .plpgsql program := routine.body | none
  let arguments ← CommandArguments.arguments routine.arguments schema
  body? arguments (some returns) program

private def inlineAction : PLProgram → Bool
  | .done | .skip .done | .returnVoid .done | .rethrow .done
  | .assertion _ none .done => true
  | .raiseMessage .exception text [] .done => !text.contains '%'
  | _ => false

def inlineFrame? (program : PLProgram) (schema : String) : Option Frame := do
  guard ((Json.parse schema).toOption == some (Json.mkObj [("tables",.arr #[])]))
  let f ← body? [] none program
  guard (inlineAction f.normal && (actions f.handlers).all inlineAction)
  let .column none q none := f.source | none
  guard (f.texts.contains q)
  return f

def argument? (env : CommandArguments.Env) (e : E) : Option Cell := do
  match e with
  | .cast .null ⟨.int,[]⟩ => return none
  | .unary .neg (.literal (.int n)) =>
    guard (n ≤ 2147483648)
    return some (-(Int.ofNat n))
  | _ =>
    let .integer n ← CommandArguments.read env e | none
    return n

/-- Failure while building the command or a NULL command occurs
before USING evaluation. An unsupported expression is not a failure. -/
def run? (f : Frame) : Option Result := do
  if let some (.error problem) := CommandArguments.formatted f.env f.source then
    return .failed ⟨.format,(problem.issue.code.drop "postgresql.".length).toString⟩
  let some text ← CommandArguments.evaluate f.env f.source |
    return .failed ⟨.command,"22004"⟩
  let values ← f.operand.mapM (argument? f.env)
  execute? values text

inductive Finish where
  | completed
  | returned (value : Option String)
  | rejected (state : String)
  deriving Repr, DecidableEq

/-- An index is zero based and identifies the first matching arm even
if two different arms have the same action. -/
def select (state : String) : PLHandlers → Option (Nat × PLProgram)
  | .last cs act => if cs.any (conditionMatches state) then some (0,act) else none
  | .more cs act rest =>
    if cs.any (conditionMatches state) then some (0,act)
    else (select state rest).map fun (i,p) => (i+1,p)

private def current? (f : Frame) : Result → Option Cell
  | .rows rows => rows.first
  | .failed ⟨.assertion cell,_⟩ => some cell
  | .failed _ => some f.initial

private def check? (f : Frame) (r : Result) : E → Option Bool
  | .isNull (.column none n none) neg => do
    guard (f.target == n)
    return (← current? f r).isNone != neg
  | .binary .eq (.column none n none) (.literal (.int k)) => do
    guard (f.target == n && k ≤ 2147483647)
    return (← current? f r) == some (Int.ofNat k)
  | _ => none

/-- An inline assertion executes after the INTO assignment. A matching
exception action sees the assigned cell, including a SQL NULL from a
non-strict zero-row query. A failed command never reaches this assertion. -/
def afterInto (f : Frame) : Result → Result
  | .failed e => .failed e
  | .rows rows =>
    match f.returns,f.normal,rows.first with
    | none,.assertion e none .done,some cell =>
      if check? f (.rows rows) e == some false then .failed ⟨.assertion cell,"P0004"⟩
      else .rows rows
    | _,_,_ => .rows rows

theorem command_failure_preserved (f : Frame) (error : Failure) :
    afterInto f (assign f.strict (.failed error)) = .failed error := rfl

theorem assertion_target (f : Frame) (cell : Cell) :
    current? f (.failed ⟨.assertion cell,"P0004"⟩) = some cell := rfl

/-- SQLSTATE in an exception arm, distinct from SQL NULL. A bare RAISE
rethrows the original error outside this protected block. -/
def finish? (f : Frame) (r : Result) : PLProgram → Option Finish
  | .returnValue .null .done => some (.returned none)
  | .returnValue (.literal (.text s)) .done => do
    guard (f.returns == some .text)
    return .returned (some s)
  | .returnValue (.literal (.int n)) .done => do
    guard (f.returns == some .int && n ≤ 2147483647)
    return .returned (some (toString n))
  | .returnValue (.unary .neg (.literal (.int n))) .done => do
    guard (f.returns == some .int && n ≤ 2147483648)
    return .returned (some (toString (-(Int.ofNat n))))
  | .returnValue (.column none name none) .done => do
    if name == f.target && f.returns == some .int then
      match r with
      | .rows rows => return .returned ((← rows.first).map toString)
      | .failed _ => return .returned (f.initial.map toString)
    if name == "found" && f.returns == some .bool then return .returned (some "f")
    guard (name == "sqlstate" && f.returns == some .text)
    let .failed error := r | none
    return .returned (some error.state)
  | .diagnostics true [(n,.sqlstate)] (.returnValue (.column none v none) .done) => do
    guard (n == v && f.returns == some .text && f.texts.contains n)
    let .failed error := r | none
    return .returned (some error.state)
  | .diagnostics false [(n,.rowCount)] (.returnValue (.column none v none) .done) => do
    guard (n == f.target && n == v && f.returns == some .int)
    let .rows rows := r | none
    return .returned (some (toString rows.count))
  | .rethrow .done => do
    let .failed error := r | none
    return .rejected error.state
  | .assertion e none .done => do
    guard f.returns.isNone
    if ← check? f r e then return .completed
    -- Failure in the selected arm propagates outside the whole block.
    let .failed _ := r | none
    return .rejected "P0004"
  | .returnVoid .done => do
    guard f.returns.isNone
    return .completed
  | .raiseMessage .exception msg [] .done => do
    let .failed _ := r | none
    guard (!msg.contains '%')
    return .rejected "P0001"
  | .done | .skip .done =>
    if f.returns.isNone then some .completed else some (.rejected "2F005")
  | _ => none

theorem rethrow (f : Frame) (error : Failure) :
    finish? f (.failed error) (.rethrow .done) = some (.rejected error.state) := by
  simp [finish?]

theorem target_preserved (f : Frame) (error : Failure) (t : f.returns = some .int) :
    finish? f (.failed error) (.returnValue (.column none f.target none) .done) =
      some (.returned (f.initial.map toString)) := by
  simp [finish?,t,show (TypeName.int == TypeName.int) = true from rfl]

theorem select_sound (h : select state arms = some (i,p)) : Selects state arms p := by
  cases arms with
  | last cs act =>
    by_cases hit : cs.any (conditionMatches state)
    · simp [select,hit] at h
      exact h.2 ▸ Selects.last hit
    · simp [select,hit] at h
  | more cs act rest =>
    by_cases hit : cs.any (conditionMatches state)
    · simp [select,hit] at h
      exact h.2 ▸ Selects.first hit
    · simp [select,hit] at h
      obtain ⟨n,found,_⟩ := h
      exact .later (by simpa using hit) (select_sound found)

theorem select_complete (h : Selects state arms p) : ∃ i, select state arms = some (i,p) := by
  induction h with
  | last hit => exact ⟨0,by simp [select,hit]⟩
  | first hit => exact ⟨0,by simp [select,hit]⟩
  | later miss _ ih =>
    obtain ⟨i,found⟩ := ih
    exact ⟨i+1,by simp [select,miss,found]⟩

/-- The non-exceptional return and the chosen exception arm are mutually
exclusive. Throwing from the chosen arm does not search later arms. -/
inductive Routes (f : Frame) : Result → Option Nat → Finish → Prop where
  | normal (done : finish? f (.rows rows) f.normal = some result) :
      Routes f (.rows rows) none result
  | caught (position : select error.state f.handlers = some (index,action))
      (chosen : Selects error.state f.handlers action)
      (done : finish? f (.failed error) action = some result) :
      Routes f (.failed error) (some index) result
  | unhandled (absent : select error.state f.handlers = none)
      (missing : ∀ action, ¬ Selects error.state f.handlers action) :
      Routes f (.failed error) none (.rejected error.state)

theorem Routes.unique (a : Routes f r i result) (b : Routes f r j other) :
    i = j ∧ result = other := by
  cases a <;> cases b <;> grind

structure Exit (f : Frame) (r : Result) where
  handler : Option Nat
  outcome : Finish
  routed : Routes f r handler outcome

def route? (f : Frame) : (r : Result) → Option (Exit f r)
  | .rows xs =>
    match h : finish? f (.rows xs) f.normal with
    | none => none
    | some out => some ⟨_,_,.normal h⟩
  | .failed error =>
    match pos : select error.state f.handlers with
    | none => some ⟨_,_,.unhandled pos (by
        intro p selected
        obtain ⟨_,ok⟩ := select_complete selected
        simp [pos] at ok)⟩
    | some (i,act) =>
      match h : finish? f (.failed error) act with
      | none => none
      | some out => some ⟨_,_,.caught pos (select_sound pos) h⟩

theorem route_complete (h : Routes f r i result) : (route? f r).isSome := by
  cases h <;> simp only [route?] <;> split <;> grind

structure Certificate (input : Option Frame) where
  frame : Frame
  bound : input = some frame
  raw : Result
  executed : run? frame = some raw
  exit : Exit frame (afterInto frame (assign frame.strict raw))

theorem Certificate.unique {input : Option Frame}
    (a b : Certificate input) :
    a.exit.handler = b.exit.handler ∧ a.exit.outcome = b.exit.outcome := by
  obtain ⟨f,h,r,e,x⟩ := a
  obtain ⟨g,k,s,l,y⟩ := b
  have fg := Option.some.inj (h.symm.trans k)
  subst g
  have rs := Option.some.inj (e.symm.trans l)
  subst s
  exact x.routed.unique y.routed

private def evaluate? (input : Option Frame) : Option (Certificate input) := do
  match h : input with
  | none => none
  | some f =>
    match e : run? f with
    | none => none
    | some raw => return ⟨f,h,raw,e,← route? f (afterInto f (assign f.strict raw))⟩

def certify? (r : Routine) (schema : String) := evaluate? (frame? r schema)
def inline? (program : PLProgram) (schema : String) := evaluate? (inlineFrame? program schema)

def Certificate.report (c : Certificate input) : Json :=
  let rows := match c.raw with | .rows xs => some xs.count | _ => none
  let (phase,state) := match afterInto c.frame (assign c.frame.strict c.raw) with
    | .failed err => (err.stage.name,err.state)
    | .rows _ => ("complete","00000")
  let fields := match c.exit.outcome with
    | .completed => []
    | .returned s => [("returnedText",toJson s)]
    | .rejected code => [("sqlstate",toJson code)]
  Json.mkObj ([("strict",toJson c.frame.strict),("rowCount",toJson rows),
    ("phase",toJson phase),("commandState",toJson state),("handler",toJson c.exit.handler)] ++ fields)

def Certificate.issue (c : Certificate input) : Option Diagnostic :=
  match c.exit.outcome with
  | .completed | .returned _ => none
  | .rejected code => some ⟨"postgresql." ++ code,"The protected dynamic statement or its handler raises an uncaught error"⟩

def conditions := [
  "The supplied arguments are evaluated on entry to the installed PL/pgSQL function. Its body and all exception conditions compile under the stock PostgreSQL 16.15 settings.",
  "Stock int4 operations, immutable constant folding, decimal integer I/O, stock format, default name resolution and default PL/pgSQL diagnostics apply. No extra warnings, instrumentation or resource failures alter execution."]

def inlineConditions := [
  "The inline block runs under stock PostgreSQL 16.15 with plpgsql.check_asserts enabled, ordinary int4 operations, default diagnostics and no resource failures."]

end SQLean.PLpgSQL.DynamicInto
