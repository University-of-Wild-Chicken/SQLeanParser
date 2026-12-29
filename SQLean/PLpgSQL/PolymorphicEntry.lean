import SQLean.RoutineContract.ContainerBody

/-! Open PL/pgSQL polymorphic calls. Each proof retains the original
AST and all open signature variables. The body starts only after
registration, selection, coercion, and the strict-input test have succeeded. -/
namespace SQLean.PLpgSQL.PolymorphicEntry
open Advanced SelectContract RoutineContract OutputShape
open Lean (Json toJson)

private def variableName (name : Name) :=
  exactIdentifier name && !name.startsWith "$" &&
    !["found","sqlerrm","sqlstate"].contains name

private def header (r : Routine) : Bool :=
  signatureNamesValid r && hasPolySignature r && polyResultDeducible r &&
    r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    (functionBehavior r).isOk && r.properties.all (fun prop => match prop with
      | .strict _ | .volatility _ | .cost _ | .leakproof _ => true | _ => false) &&
    r.schema.all exactIdentifier && exactIdentifier r.name &&
    !["lower","upper","array_upper","array_fill","multirange","range_merge"].contains r.name &&
    r.arguments == inputArgs r ++ outputArgs r && !(inputArgs r).isEmpty &&
    r.arguments.length ≤ 100 && r.arguments.all (fun a =>
      (shape? a.type).isSome || a.type == ⟨.named none "anyenum",[]⟩) &&
    (inputArgs r).all (·.mode == .input) && (outputArgs r).all (·.mode == .output) &&
    r.arguments.all (fun a => a.name.all variableName) &&
    match r.result with
    | .scalar _ => (outputArgs r).isEmpty
    | .inferredOutput => (outputArgs r).length == 2
    | _ => false

private def ref (name : Name) := Advanced.Expr.column none name none

/-- Expand only array_fill of a pure read or subscript at a fixed positive
length. A zero dimension, lower-bound argument or volatile cell must defer. -/
private def fill? (r : Routine) (e : Advanced.Expr) : Option Advanced.Expr := do
  let .call fn [cell,.array [.literal (.int n)]] := e | none
  guard (builtinName fn == some "array_fill" && 1 ≤ n && n ≤ 32)
  let ⟨_,x⟩ ← ContainerBody.scalar? r cell
  let pureRead : Bool := match x with | .arg _ | .index .. => true | _ => false
  guard pureRead
  return .array (List.replicate n cell)

/-- OUT slots execute in declaration order. A read of the first output
in the second ARRAY sees the already assigned value. Other references
to OUT slots do not resolve as input parameters. -/
private def assigned (n : Name) (first second : Advanced.Expr) : Advanced.Expr :=
  match second with
  | .array cells => .array (cells.map fun x => if x == ref n then first else x)
  | _ => second

inductive Path where
  | direct | fill | local | output
  deriving DecidableEq

def Path.name : Path → String
  | .direct => "return"
  | .fill => "array-fill"
  | .local => "local-type"
  | .output => "out-assignments"

structure Projection where
  path : Path
  expressions : List Advanced.Expr

private def lower? (r : Routine) (p : PLProgram) : Option Projection := do
  match outputArgs r,p with
  | [],.returnValue e .done =>
    if let some items := fill? r e then return ⟨.fill,[items]⟩
    return ⟨.direct,[e]⟩
  | [],.declared [.typeRef n [base] false false none none]
      (.assign dest e (.returnValue (.column none read none) .done)) .done =>
    guard (dest == n && read == n && variableName n && r.arguments.all (·.name != some n))
    let [a] := (inputArgs r).filter (·.name == some base) | none
    guard (r.result == .scalar a.type)
    return ⟨.local,[← fill? r e]⟩
  | [a,b],.assign i x (.assign j y tail) =>
    guard (a.name == some i && b.name == some j &&
      (tail == .done || tail == .returnVoid .done))
    return ⟨.output,[x,assigned i x y]⟩
  | _,_ => none

/-- Only the target-expression machinery is shared with SQL. Nothing is
registered or sent to PostgreSQL as a synthetic SQL function. -/
def Projection.routine (plan : Projection) (r : Routine) : Routine :=
  let items := plan.expressions.map (fun e => Advanced.SelectItem.expression e none)
  {r with body := .quoted [.query {body := .select {items := items}}]}

structure Straight (r : Routine) (p : PLProgram) where
  plan : Projection
  source : lower? r p = some plan
  program : ContainerBody.Witness (plan.routine r)

private def allowed (r : Routine) : ContainerBody.Column r → Bool
  | ⟨_,.read _⟩ | ⟨_,.scalar _⟩ | ⟨_,.vector _⟩ | ⟨_,.embed _⟩ => true
  | _ => false

def straight? (r : Routine) (p : PLProgram) : Option (Straight r p) := do
  guard ((inputArgs r).all (fun a => (shape? a.type).isSome))
  match h : lower? r p with
  | none => none
  | some plan =>
    let code ← ContainerBody.certify (plan.routine r)
    guard (code.program.all (allowed (plan.routine r)))
    return ⟨plan,h,code⟩

variable {r : Routine} {p : PLProgram} {σ : Bool → Type}

def Projection.rebind (plan : Projection) (binding : Binding r) : Binding (plan.routine r) :=
  ⟨binding.element,binding.range,binding.multi,binding.scalar,binding.linked⟩

def Projection.arguments (plan : Projection) (frame : ContainerBody.Frame r σ) :
    ContainerBody.Frame (plan.routine r) σ :=
  {read := fun slot => frame.read ⟨slot.index,slot.typed⟩
   display := frame.display
   asText := frame.asText}

/-- An execution is indexed by the actual PL/pgSQL statement sequence.
The projection adapter changes only the target-expression representation. -/
inductive Returns (frame : ContainerBody.Frame r σ) (p : PLProgram) :
    List (ContainerBody.Result σ) → Prop where
  | row (lowered : lower? r p = some plan)
      (targets : selects? (plan.routine r) = some items)
      (values : ContainerBody.Row (plan.arguments frame) items out) : Returns frame p out

/-- The input carriers and every element value remain arbitrary. The
output tuple has a unique interpretation and its resolved descriptor is
the declared PL/pgSQL descriptor under every admissible family binding. -/
theorem Straight.total (w : Straight r p) (frame : ContainerBody.Frame r σ)
    (binding : Binding r) :
    ∃ row, Returns frame p row ∧ (∀ other, Returns frame p other → row = other) ∧
      (outputTypes r).mapM shape? = some (row.map Sigma.fst) ∧
      Targets (w.plan.rebind binding) w.program.shape.items ((row.map Sigma.fst).map binding.resolve) :=
  by
    obtain ⟨row,ran,unique,declared,typed⟩ :=
      w.program.total (w.plan.arguments frame) (w.plan.rebind binding)
    refine ⟨row,.row w.source w.program.shape.source ran,?_,declared,typed⟩
    intro other h
    cases h with
    | row lowered targets values =>
      cases Option.some.inj (w.source.symm.trans lowered)
      cases Option.some.inj (w.program.shape.source.symm.trans targets)
      exact unique other values

def Straight.tokens (w : Straight r p) := w.program.program.map (fun col => col.snd.token)

/-! Additional PL expressions carry their own value-level judgments. They
share the same exact signature and body checks. No SQL simulator or caller
return value is supplied as evidence. -/
inductive Width where
  | i16 | i32 | i64

def Width.bound : Width → Int
  | .i16 => 32767
  | .i32 => 2147483647
  | .i64 => 9223372036854775807

/-- Width and representability come from the selected input OID.
Only nonnegative int4 offsets occur in this expression fragment. -/
structure Integral where
  width : Width
  value : Option Int
  legal : ∀ n, value = some n → -width.bound - 1 ≤ n ∧ n ≤ width.bound

structure EnumValue where
  labels : List String
  value : Option String
  known : ∀ name, value = some name → name ∈ labels

def add (width : Width) (x : Option Int) (offset : Nat) : Except String (Option Int) :=
  match x with
  | none => .ok none
  | some value => if value + offset > width.bound then .error "22003" else .ok (some (value + offset))

theorem overflow (width : Width) (x : Int) (k : Nat) :
    add width (some x) k = .error "22003" ↔ width.bound < x + k := by
  simp [add]

/-- For a smallint input PostgreSQL adds in int4, then coerces the
result into the declared smallint slot. Either check can raise 22003.
The nonnegative offset preserves the lower bound. -/
theorem smallIntOverflow (n : Int) (low : -32768 ≤ n) (k : Nat) :
    add .i16 (some n) k = .error "22003" ↔
      add .i32 (some n) k = .error "22003" ∨
        (add .i32 (some n) k = .ok (some (n + k)) ∧ ¬ (-32768 ≤ n + k ∧ n + k ≤ 32767)) := by
  simp only [add,Width.bound]
  by_cases narrow : n + k > 32767 <;> by_cases wide : n + k > 2147483647 <;>
    simp [narrow,wide] <;> omega

theorem staysInWidth (x : Integral) (k : Nat) (y : Int)
    (success : add x.width x.value k = .ok (some y)) :
    -x.width.bound - 1 ≤ y ∧ y ≤ x.width.bound := by
  cases input : x.value with
  | none => simp [input, add] at success
  | some n =>
    have bounds := x.legal n input
    by_cases bad : x.width.bound < n + k
    · simp [input, add, bad] at success
    · simp [input, add, bad] at success
      omega

def addPair (width : Width) (x : Option Int) (a b : Nat) :
    Except String (ContainerBody.Vector Int) := do
  let left ← add width x a
  let right ← add width x b
  return ⟨1,[left,right]⟩

theorem pairOverflow (w : Width) (x : Int) (a b : Nat) :
    addPair w (some x) a b = .error "22003" ↔
      w.bound < x + a ∨ w.bound < x + b := by
  by_cases left : w.bound < x + a
  · rw [addPair, (overflow w x a).mpr left]
    exact iff_of_true rfl (.inl left)
  · by_cases right : w.bound < x + b
    · simp [addPair, add, left, right]
      rfl
    · simp [addPair, add, left, right]
      exact nofun

theorem nullPair (width : Width) (a b : Nat) : addPair width none a b = .ok ⟨1,[none,none]⟩ := by
  rfl

/-- array_upper uses the actual lower bound. Empty arrays, absent first
dimensions and NULL sizes yield UNKNOWN and do not select the append arm. -/
def appendIfBelow {α : Type} (raw : Option (ContainerBody.Vector α)) (cell : Option α)
    (size : Option Int32) : ContainerBody.Vector α :=
  match raw,size with
  | none,_ => ⟨1,[cell]⟩
  | some a,none => a
  | some a,some n =>
    if !a.cells.isEmpty && a.lower + a.cells.length - 1 < n.toInt then
      ContainerBody.push false cell (some a)
    else a

theorem emptyUnchanged {α : Type} (x : Option α) (n : Option Int32) :
    appendIfBelow (some .empty) x n = .empty := by cases n <;> rfl

theorem appendBound {α : Type} (a : ContainerBody.Vector α) (x : Option α)
    (n : Int32) (cells : a.cells ≠ []) (lt : a.lower + a.cells.length - 1 < n.toInt) :
    appendIfBelow (some a) x (some n) = ⟨a.lower, a.cells ++ [x]⟩ := by
  simp [appendIfBelow, cells, lt, ContainerBody.push]

theorem fullUnchanged {α : Type} (a : ContainerBody.Vector α) (x : Option α)
    (n : Int32) (full : n.toInt ≤ a.lower + a.cells.length - 1) :
    appendIfBelow (some a) x (some n) = a := by
  simp [appendIfBelow, Int.not_lt.mpr full]

inductive Operation where
  | plus (k : Nat)
  | pair (i j : Nat)
  | enumText (suffix : String)
  | constant (value : Bool)
  | notice (lead tail : String) (value : Bool)
  | grow

def Operation.input (α : Type) : Operation → Type
  | .plus _ | .pair .. => Integral
  | .enumText _ => EnumValue
  | .notice .. => Option String
  | .constant _ => Option α
  | .grow => Option (ContainerBody.Vector α) × Option α × Option Int32

def Operation.output (α : Type) : Operation → Type
  | .plus _ => Option Int
  | .pair .. => ContainerBody.Vector Int
  | .enumText _ => Option String
  | .constant _ => Bool
  | .notice .. => String × Bool
  | .grow => ContainerBody.Vector α

/-- A notice consumes the ordinary output of the concrete element's
output procedure. Its formatted text is distinct from the return value. -/
def Operation.run (α : Type) : (m : Operation) → m.input α → Except String (m.output α)
  | .plus k, x => add x.width x.value k
  | .pair a b, x => addPair x.width x.value a b
  | .enumText suffix, x => .ok (x.value.map (· ++ suffix))
  | .constant v, _ => .ok v
  | .notice lead tail v, x => .ok (lead ++ x.getD "<NULL>" ++ tail,v)
  | .grow, (a,x,n) => .ok (appendIfBelow a x n)

def Operation.exceeds (α : Type) : (m : Operation) → m.input α → Prop
  | .plus k, x => ∃ n, x.value = some n ∧ x.width.bound < n + k
  | .pair a b, x => ∃ n, x.value = some n ∧ (x.width.bound < n + a ∨ x.width.bound < n + b)
  | _,_ => False

theorem Operation.overflow_iff (α : Type) (m : Operation) (x : m.input α) :
    m.run α x = .error "22003" ↔ m.exceeds α x := by
  cases m with
  | plus k =>
    change Integral at x
    cases value : x.value with
    | none => simp [run, exceeds, value, add]
    | some n =>
      simp [run, exceeds, value]
      exact overflow x.width n k
  | pair a b =>
    change Integral at x
    cases value : x.value with
    | none => simp [run, exceeds, value, nullPair]
    | some n =>
      simp [run, exceeds, value]
      exact pairOverflow x.width n a b
  | enumText | constant | notice => simp [run, exceeds]
  | grow =>
    obtain ⟨a,y,n⟩ := x
    simp [run, exceeds]

def Operation.shape : Operation → Shape
  | .plus _ => .elem false
  | .pair .. | .grow => .array false
  | .enumText _ => .text
  | .constant _ | .notice .. => .bool

def Operation.name : Operation → String
  | .plus _ | .pair .. => "integral"
  | .grow => "array-upper"
  | .constant _ | .notice .. => "boolean"
  | .enumText _ => "enum-text"

def Operation.token : Operation → Json
  | .plus k => ContainerBody.op "add" [toJson 1,toJson k]
  | .pair a b => ContainerBody.op "array"
      [ContainerBody.op "add" [toJson 1,toJson a],ContainerBody.op "add" [toJson 1,toJson b]]
  | .grow => ContainerBody.op "appendBelow" [toJson 1,toJson 2,toJson 3]
  | .constant v => ContainerBody.op "boolean" [toJson v]
  | .notice lead tail v => ContainerBody.op "notice" [toJson lead,toJson 1,toJson tail,toJson v]
  | .enumText suffix => ContainerBody.op "enumSuffix" [toJson 1,toJson suffix]

private def simple (name : Name) := Advanced.DataType.mk (.named none name) []

private def offset? (r : Routine) (e : Advanced.Expr) : Option Nat := do
  let .binary .add x (.literal (.int n)) := e | none
  guard (inputPosition (inputArgs r) x == some 0 && n ≤ 2147483647)
  return n

private def growth (r : Routine) (p : PLProgram) : Bool := Id.run do
  let .branch (.isNull xs false) (.returnValue (.array [x]) .done) .done
      (.branch (.binary .lt (.call path [a,.literal (.int 1)]) n)
        (.returnValue (.concat ys y) .done) .done (.returnValue last .done)) := p | return false
  let slot := inputPosition (inputArgs r)
  return builtinName path == some "array_upper" && [xs,a,ys,last].all (fun arg => slot arg == some 0)
    && [x,y].all (fun arg => slot arg == some 1) && slot n == some 2

private def operation? (r : Routine) (p : PLProgram) : Option Operation := do
  let .scalar result := r.result | none
  let types := (inputArgs r).map (·.type)
  if types == [simple "anyarray",simple "anyelement",⟨.int,[]⟩] then
    guard (result == simple "anyarray" && growth r p)
    return .grow
  if types == [simple "anyenum"] then
    let .returnValue (.concat (.cast x ⟨.text,[]⟩) (.literal (.text suffix))) .done := p | none
    guard (result == ⟨.text,[]⟩ && inputPosition (inputArgs r) x == some 0)
    return .enumText suffix
  guard (types == [simple "anyelement"])
  if result == ⟨.bool,[]⟩ then
    match p with
    | .returnValue (.literal (.bool v)) .done => return .constant v
    | .raiseMessage .notice msg [x] (.returnValue (.literal (.bool v)) .done) =>
      guard (inputPosition (inputArgs r) x == some 0)
      let [lead,tail] := msg.splitOn "%" | none
      return .notice lead tail v
    | _ => none
  let .returnValue expr .done := p | none
  if result == simple "anyelement" then return .plus (← offset? r expr)
  guard (result == simple "anyarray")
  let .array [x,y] := expr | none
  return .pair (← offset? r x) (← offset? r y)

structure Selected (r : Routine) (p : PLProgram) where
  operation : Operation
  source : operation? r p = some operation
  agrees : (outputTypes r).mapM shape? = some [operation.shape]

def selected? (r : Routine) (p : PLProgram) : Option (Selected r p) := do
  match h : operation? r p with
  | none => none
  | some op =>
    if complete : (outputTypes r).mapM shape? = some [op.shape] then return ⟨op,h,complete⟩
    none

inductive Body (r : Routine) (p : PLProgram) where
  | straight (witness : Straight r p)
  | selected (witness : Selected r p)

structure Witness (r : Routine) where
  program : PLProgram
  source : r.body = .plpgsql program
  eligible : header r = true
  behavior : FunctionBehavior
  properties : functionBehavior r = .ok behavior
  body : Body r program

def certify (r : Routine) : Option (Witness r) := do
  if ok : header r = true then
    match attrs : functionBehavior r, source : r.body with
    | .ok behavior,.plpgsql p =>
      let program ← (straight? r p).map Body.straight <|> (selected? r p).map Body.selected
      return ⟨p,source,ok,behavior,attrs,program⟩
    | _,_ => none
  else none

/-- An open entry returns a scalar or a single OUT record. The SQL
target remains a single row even when strictness bypasses the body. -/
theorem Witness.single (w : Witness r) : (effectiveResult r matches .setOf _) = false := by
  have ok := w.eligible
  simp only [header,Bool.and_eq_true] at ok
  have forms := ok.2
  cases h : r.result <;> simp [h] at forms <;> simp [effectiveResult,h]

theorem Witness.skip (w : Witness r) (flags : List Bool)
    (kind : (r.result != .procedure) = true)
    (count : flags.length = (inputArgs r).length)
    (null : flags.contains true = true) (strict : w.behavior.strict = true) :
    nullInputAction? r flags ≠ some .enterBody := by
  simp [nullInputAction?, guard, count, kind, w.properties, Except.toOption, strict]
  simp at null
  simp [null]
  split <;> simp

theorem Witness.enter (w : Witness r) (flags : List Bool)
    (kind : (r.result != .procedure) = true)
    (count : flags.length = (inputArgs r).length)
    (eligible : (w.behavior.strict && flags.contains true) = false) :
    nullInputAction? r flags = some .enterBody := by
  simp [nullInputAction?, guard, count, kind, w.properties, Except.toOption]
  simp at eligible
  exact fun strict null => (eligible strict null).elim

/-- For an actual call every nullness flag comes from its corresponding
argument. NULL cells, NULL bounds and empty arrays are present containers. -/
def Operation.nulls (α : Type) : (op : Operation) → op.input α → List Bool
  | .plus _, x | .pair .., x => [x.value.isNone]
  | .enumText _, x => [x.value.isNone]
  | .constant _, x => [x.isNone]
  | .notice .., text => [text.isNone]
  | .grow, (a,x,n) => [a.isNone,x.isNone,n.isNone]

def Body.inputs (σ : Bool → Type) : Body r p → Type
  | .straight _ => Binding r × ContainerBody.Frame r σ
  | .selected s => s.operation.input (σ false)

def Body.outputs (σ : Bool → Type) : Body r p → Type
  | .straight _ => List (ContainerBody.Result σ)
  | .selected s => s.operation.output (σ false)

def Body.nulls (σ : Bool → Type) : (b : Body r p) → b.inputs σ → Option (List Bool)
  | .selected s, args => some (s.operation.nulls (σ false) args)
  | .straight _, (_,frame) =>
    (List.range (inputArgs r).length).mapM fun i => do
      match typed : ContainerBody.slotShape r i with
      | none => none
      | some _ => return (frame.read ⟨i,typed⟩).isNone

def Body.run (σ : Bool → Type) : (b : Body r p) → b.inputs σ → Except String (b.outputs σ)
  | .selected s, args => s.operation.run (σ false) args
  | .straight s, (_,frame) =>
    .ok (ContainerBody.execute (s.plan.arguments frame) s.program.program)

inductive Action (α : Type) where
  | bypass
  | entered (reply : Except String α)

/-- An unresolved descriptor or mismatched frame yields no result. The
strict-input branch is separate from a body returning a SQL NULL. -/
def Witness.invoke (w : Witness r) (σ : Bool → Type) (args : w.body.inputs σ) :
    Option (Action (w.body.outputs σ)) := do
  let flags ← w.body.nulls σ args
  match ← nullInputAction? r flags with
  | .enterBody => return .entered (w.body.run σ args)
  | _ => return .bypass

theorem Witness.call (w : Witness r) (σ : Bool → Type) (args : w.body.inputs σ)
    (flags : List Bool) (read : w.body.nulls σ args = some flags)
    (kind : (r.result != .procedure) = true)
    (count : flags.length = (inputArgs r).length) :
    w.invoke σ args = some (if w.behavior.strict && flags.contains true then .bypass
                             else .entered (w.body.run σ args)) := by
  simp [invoke, read, nullInputAction?, guard, count, kind, w.properties, Except.toOption]
  split <;> simp_all
  split <;> try rfl
  rename_i impossible
  split at impossible <;> contradiction

private def declared? (ty : DataType) : Option String := do
  if (polyType? ty).isSome then
    let .named _ name := ty.name | none
    return name
  (shape? ty).map label

private def needs : Body r p → List String
  | .straight _ => [
      "Use stock array and range operations on scalar element types with array OIDs. Range families must be linked to the selected subtype and multirange.",
      "Supply normalized ranges and empty or one-dimensional arrays. Array dimensions, bounds and sizes must remain representable after each operation."]
  | .selected w =>
    match w.operation with
    | .plus _ | .pair .. => [
        "Bind the element to integer or bigint. Check each addition in its selected width. An out-of-range sum raises 22003."]
    | .enumText _ => ["Supply an actual enum and its visible label, using the stock enum-to-text conversion."]
    | .notice .. => ["Supply the element type's ordinary output text when non-null. A null input is printed as <NULL>."]
    | .constant _ => ["Apply the declared null-input policy before evaluating the Boolean constant."]
    | .grow => [
        "Supply an empty or one-dimensional array and a matching scalar element under stock array operators. The resulting dimension and size must fit.",
        "The size argument is integer. A NULL dimension bound or size does not select the append branch."]

def Witness.report (w : Witness r) : Json :=
  let (path,tokens) := match w.body with
    | .straight s => (s.plan.path.name,s.tokens)
    | .selected s => (s.operation.name,[s.operation.token])
  Json.mkObj [("kind","plpgsql-polymorphic"),("stage","function-invocation"),
    ("invocation","unresolved"),("path",toJson path),("tokens",toJson tokens),
    ("strict",toJson w.behavior.strict),
    ("inputs",toJson ((inputArgs r).filterMap (fun arg => declared? arg.type))),
    ("outputs",toJson ((outputTypes r).filterMap declared?)),
    ("conditions",toJson (["The installed PL/pgSQL function has the declared signature and properties. Compilation and invocation resolution are separate judgments.",
      "Use PostgreSQL 16.15 stock operators with compatible collations, unshadowed built-ins, no extra assignment casts or hooks, and sufficient resources."] : List String)),
    ("obligations",toJson (["Resolve every positional input and coerce compatible arguments to their common family. The simple and compatible families are independent.",
      "Apply strict-input bypass first. The symbolic program describes only an entered body."] ++ needs w.body))]

def report? (r : Routine) (source : String) : Option Json := do
  guard ((Json.parse source).toOption == some (Json.mkObj [("tables",.arr #[])]))
  return (← certify r).report

end SQLean.PLpgSQL.PolymorphicEntry
