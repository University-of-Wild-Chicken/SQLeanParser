import SQLean.AdvancedParser
import Lean.Data.Json

/-!
Value consequences after successful binding to declared external types,
operators and call sites. We make no claim about whether the referenced
objects exist, nor about their effects outside the given operands.
-/
namespace SQLean.PLpgSQL.BodyEffects
open Advanced

private def localName (n : Name) := !n.isEmpty && !n.startsWith "$" && n != "found"
private def ref (n : Name) := Advanced.Expr.column none n none
private def field (n f : Name) := Advanced.Expr.column (some n) f none
private def named (n : Name) : DataType := ⟨.named none n,[]⟩
private def integer : DataType := ⟨.int,[]⟩
private def input (i : Nat) := Advanced.Expr.parameter (.numbered i)

/- Typed input operations cover a trigger field, an enum label, a scalar
field predicate, a resolved function result and stock array equality. -/
inductive Operation where
  | appendField (field suffix : Name)
  | appendLabel (typeName suffix : Name)
  | negateResult (typeName fn : Name)
  | equalArrays (domain : Name)
  | compareField (typeName field : Name) (threshold : Nat)
  | extension (name : Name)

private def operation? (r : Routine) : Option Operation := do
  let .scalar result := r.result | none
  let .plpgsql p := r.body | none
  let boolean := result == named "bool" || result == ⟨.bool,[]⟩
  match r.arguments,p with
  | [],.assignField "new" field (.concat (.column (some "new") source none) (.literal (.text s)))
      (.returnValue (.column none "new" none) .done) =>
    guard (field == source && result == named "trigger")
    return .appendField field s
  | [⟨none,⟨.named none t,[]⟩,.input⟩], .returnValue
      (.concat (.cast (.parameter (.numbered 1)) ⟨.text,[]⟩) (.literal (.text s))) .done =>
    guard (result == ⟨.text,[]⟩)
    return .appendLabel t s
  | [⟨none,⟨.named none t,[]⟩,.input⟩,⟨none,ty,.input⟩],
      .returnValue (.unary .not (.call [fn] [x,y])) .done =>
    guard (boolean && ty == named t && fn != r.name && x == input 1 && y == input 2)
    return .negateResult t fn
  | [⟨none,⟨.named none t,[]⟩,.input⟩,⟨none,ty,.input⟩],
      .returnValue (.call ["array_eq"] [x,y]) .done =>
    guard (boolean && ty == named t && r.name != "array_eq" && x == input 1 && y == input 2)
    return .equalArrays t
  | [⟨none,⟨.named none t,[]⟩,.input⟩],
      .raiseMessage .notice msg [.call ["row_to_json"] [x]]
        (.returnValue (.binary .gt (.fieldSelect y f) (.literal (.int k))) .done) =>
    guard (boolean && r.name != "row_to_json" && x == input 1 && y == input 1 &&
      msg.toList.filter (· == '%') == ['%'] && k ≤ 2147483647)
    return .compareField t f k
  | [⟨_,⟨.int,[]⟩,.input⟩],.sqlStatement (.extension ⟨name,.create false [.version _]⟩) _ =>
    guard (result == integer && r.properties.isEmpty)
    return .extension name
  | _,_ => none

private def appendText (s : String) (x : Option String) : Option String := do
  return (← x) ++ s

private def arrayEq (xs ys : Option (List (Option Int))) : Option Bool := do
  return (← xs) == (← ys)

private def installed (existing : List Name) (n : Name) : Option String :=
  if existing.contains n then some "42710" else none

def Operation.Law : Operation → Prop
  | .appendField _ s | .appendLabel _ s =>
    appendText s none = none ∧ ∀ x, appendText s (some x) = some (x ++ s)
  | .negateResult _ _ => ∀ v : Option Bool, (v.map (!·)).map (!·) = v
  | .equalArrays _ => ∀ xs ys, arrayEq (some xs) (some ys) = some true ↔ xs = ys
  | .compareField _ _ k => ∀ v : Option Int,
      v.map (fun x => decide (Int.ofNat k < x)) = some true ↔ ∃ x, v = some x ∧ Int.ofNat k < x
  | .extension n => ∀ existing, n ∈ existing → installed existing n = some "42710"

theorem Operation.correct (op : Operation) : op.Law := by
  cases op with
  | appendField | appendLabel => exact ⟨rfl,fun _ => rfl⟩
  | negateResult =>
    intro v
    cases v <;> simp
  | equalArrays =>
    intro xs ys
    change some (xs == ys) = some true ↔ xs = ys
    simp
  | compareField =>
    intro v
    cases v <;> simp
  | extension =>
    intro existing present
    simp [installed,present]

structure OperationProof (r : Routine) where
  plan : Operation
  extracted : operation? r = some plan
  transfer : plan.Law

def operationProof? (r : Routine) : Option (OperationProof r) :=
  match h : operation? r with
  | some p => some ⟨p,h,p.correct⟩
  | none => none

private def operationReport? (r : Routine) : Option Lean.Json := do
  let w ← operationProof? r
  let facts : List (String × Lean.Json) := match w.plan with
    | .appendField field suffix => [("field",Lean.toJson field),("append",Lean.toJson suffix),
      ("scope","On a BEFORE INSERT row firing with this writable text field, return NEW with the suffix appended to non-NULL field values and NULL preserved.")]
    | .appendLabel t suffix => [("requiresEnum",Lean.toJson t),("append",Lean.toJson suffix),
      ("scope","Given stock enum output and text concatenation, append the suffix to a non-NULL label and preserve NULL.")]
    | .negateResult t fn => [("inputType",Lean.toJson t),("negate",Lean.toJson fn),
      ("scope","If the named function resolves on both inputs in order and returns a Boolean, negate it and preserve NULL.")]
    | .equalArrays t => [("arrayDomain",Lean.toJson t),
      ("scope","For a domain over one-dimensional integer arrays with lower bound one, stock array_eq compares corresponding cells including NULLs. A NULL array produces NULL.")]
    | .compareField t f k => [("requiresComposite",Lean.toJson t),("integerField",Lean.toJson f),
      ("greaterThan",Lean.toJson k),
      ("scope","After a successful stock row_to_json notice, compare the indicated integer field against the threshold and preserve NULL.")]
    | .extension n => [("installed",Lean.toJson n),("sqlstate","42710"),
      ("scope","Under a writable superuser invocation with the named extension already installed, the first CREATE EXTENSION fails before any later commands.")]
  return Lean.Json.mkObj ([("stage",Lean.toJson "on-entry")] ++ facts)

/-- A SQL NULL composite and a composite with two NULL fields both satisfy
IS NULL. A partially null state instead takes the ordinary arithmetic path. -/
abbrev StateRow := Option Int × Option Int

inductive StateAction where
  | transition (total count : Name)
  | finish (total : Name) (count : Option Name)

private def narrow (x : Int) : Except String Int :=
  if -2147483648 ≤ x ∧ x ≤ 2147483647 then .ok x else .error "22003"

private def add (x : Option Int) (n : Int) : Except String (Option Int) := do
  let some value := x | return none
  let s := value + n
  if -9223372036854775808 ≤ s ∧ s ≤ 9223372036854775807 then return some s
  throw "22003"

def runTransition (state : StateRow) (arg : Option Int) : Except String (Option StateRow) := do
  let some n := arg | return none
  if state.1.isNone && state.2.isNone then return some (some n,some 1)
  return some (← add state.1 n, ← add state.2 1)

def runFinish (divide : Bool) (state : StateRow) : Except String (Option Int) := do
  let some x := state.1 | return none
  unless divide do return some (← narrow x)
  let some y := state.2 | return none
  if y == 0 then throw "22012"
  return some (← narrow (Int.tdiv x y))

def StateAction.Law : StateAction → Prop
  | .transition .. =>
      (∀ state, runTransition state none = .ok none) ∧
      (∀ n, runTransition (none,none) (some n) = .ok (some (some n,some 1))) ∧
      (∀ total count n, runTransition (some total, count) (some n) = do
        let x ← add (some total) n
        let y ← add count 1
        pure (some (x,y)))
  | .finish _ none => ∀ x y, runFinish false (some x,y) = (narrow x).map some
  | .finish _ (some _) =>
      (∀ y, runFinish true (none,y) = .ok none) ∧ (∀ x, runFinish true (some x,none) = .ok none) ∧
      (∀ x, runFinish true (some x,some 0) = .error "22012") ∧
      (∀ x y, y ≠ 0 → runFinish true (some x,some y) = (narrow (Int.tdiv x y)).map some)

theorem StateAction.correct (op : StateAction) : op.Law := by
  cases op with
  | transition => exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  | finish total count =>
    cases count with
    | none =>
      intro x y
      simp [runFinish]
      cases narrow x <;> rfl
    | some =>
      refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
      intro x y hy
      simp [runFinish,hy]
      cases narrow (Int.tdiv x y) <;> rfl

private def transition? (r : Routine) (state t : Name) (p : PLProgram) : Option StateAction := do
  let [_,⟨some arg,⟨.int,[]⟩,.input⟩] := r.arguments | none
  guard (r.result == .scalar (named t))
  let .declared [.scalar ⟨tmp,ty,false,false,none⟩] (.raiseMessage .notice msg [x] body) .done := p | none
  let .branch _ (.branch _ (.assignField _ a _ (.assignField _ b _ _)) _ _) _ _ := body | none
  guard (a != b && localName arg && localName tmp && state != tmp && state != arg && tmp != arg &&
    ty == named t && x == ref arg && msg.toList.filter (· == '%') == ['%'])
  let one := Advanced.Expr.literal (.int 1)
  let absent := PLProgram.returnValue .null .done
  let present := Advanced.Expr.isNull x true
  let write := fun n u v => PLProgram.assignField n a u
    (.assignField n b v (.returnValue (ref n) .done))
  let initial := write tmp x one
  let update := write state (.binary .add (field state a) x) (.binary .add (field state b) one)
  guard (body == .branch (.isNull (ref state) false)
    (.branch present initial .done absent) (.branch present update .done .done) absent)
  return .transition a b

private def stateAction? (r : Routine) : Option (Name × StateAction) := do
  let ⟨some state,⟨.named none t,[]⟩,.input⟩ :: rest := r.arguments | none
  guard (localName state)
  let .plpgsql p := r.body | none
  if !rest.isEmpty then return (t,← transition? r state t p)
  let .scalar target := r.result | none
  let .branch (.isNull x false) (.returnValue .null .done) (.returnValue y .done) .done := p | none
  guard ((target == integer || target == named "int4") && x == ref state)
  match y with
  | .column (some n) a none =>
    guard (state == n)
    return (t,.finish a none)
  | .binary .div (.column (some u) a none) (.column (some v) b none) =>
    guard (state == u && state == v && a != b)
    return (t,.finish a (some b))
  | _ => none

structure StateProof (r : Routine) where
  target : Name
  action : StateAction
  extracted : stateAction? r = some (target,action)
  transfer : action.Law

def stateProof? (r : Routine) : Option (StateProof r) :=
  match h : stateAction? r with
  | some (t,p) => some ⟨t,p,h,p.correct⟩
  | none => none

private def stateReport? (r : Routine) : Option Lean.Json := do
  let w ← stateProof? r
  let (action,fields) := match w.action with
    | .transition a b => ("accumulate",[a,b])
    | .finish a (some b) => ("divide",[a,b])
    | .finish a none => ("narrow",[a])
  return Lean.Json.mkObj [("stage","on-entry"),("requiresComposite",Lean.toJson w.target),
    ("bigintFields",Lean.toJson fields),("operation",Lean.toJson action),
    ("scope","Use stock arithmetic on the indicated bigint fields of an ordinary composite. Accumulation requires exactly these two fields, starts at a fully NULL row and returns NULL on a NULL input. Finalization narrows to integer after any division.")]

/- Scope of the stream transformations stops at their external operands.
The generation order, NEXTVAL observations and any text mapping are supplied
by their respective stock or explicitly resolved calls. -/
inductive Stream where
  | firstRow (relation column : Name)
  | sequence (target sequenceName : Name)
  | slices (element : Name)
  | mapped (target fn : Name) (startMagnitude divisor : Nat)

def mappedValues (divisor : Nat) (f : String → Option String) (rows : List Int) :=
  (rows.filter (fun x => x % (Int.ofNat divisor) == 0)).map
    (fun x => (f (toString x),x,decide (x > 0)))

/-- One notice per last-dimension slice. Preserve the slice boundaries,
the element values including NULL, and the order of traversal. -/
inductive SliceTrace {α : Type} : List (List α) → List (List α) → Prop where
  | nil : SliceTrace [] []
  | next (tail : SliceTrace rest events) : SliceTrace (slice::rest) (slice::events)

private theorem exactSlices {α : Type} (xs : List (List α)) :
    SliceTrace xs xs ∧ ∀ events, SliceTrace xs events → events = xs := by
  constructor
  · induction xs with
    | nil => exact .nil
    | cons _ _ ih => exact .next ih
  · intro events h
    induction h with
    | nil => rfl
    | next _ ih => rw [ih]

private theorem pairs_exact (xs ys : List Int) (h : xs.length = ys.length) :
    (xs.zip ys).map Prod.fst = xs ∧ (xs.zip ys).map Prod.snd = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have same := ih ys (Nat.succ.inj h)
      simp [same]

def Stream.Law : Stream → Prop
  | .firstRow .. => ∀ (α : Type) (empty : α) (rows : List α),
      (rows.head?.getD empty) = match rows with
      | [] => empty
      | x::_ => x
  | .sequence .. => ∀ indices values : List Int, indices.length = values.length →
      (indices.zip values).map Prod.fst = indices ∧ (indices.zip values).map Prod.snd = values
  | .slices .. => ∀ (α : Type) (xs : List (List α)),
      SliceTrace xs xs ∧ ∀ events, SliceTrace xs events → events = xs
  | .mapped _ _ _ d => ∀ f rows,
      (mappedValues d f rows).map (fun row => row.2.1) = rows.filter (fun x => x % (Int.ofNat d) == 0)

theorem Stream.correct (p : Stream) : p.Law := by
  cases p with
  | firstRow =>
    intro α empty rows
    cases rows <;> rfl
  | sequence => exact pairs_exact
  | slices => exact fun _ xs => exactSlices xs
  | mapped => intro f rows; simp [mappedValues,Function.comp_def]

private def firstRow? (r : Routine) (p : PLProgram) : Option Stream := do
  let .scalar ⟨.named none table,[]⟩ := r.result | none
  let .declared [.rowType n none t] (.intoRows q false [dest] (.returnValue value .done)) .done := p | none
  let .select sel := q.body | none
  let some (.binary .eq (.column none col none) x) := sel.whereClause | none
  let expected : Advanced.Query := {body := .select {items := [.all none none],source := some (.table t none [] none), whereClause := sel.whereClause}}
  guard (localName n && n == dest && n != col && col != "found" && value == ref n &&
    x == input 1 && q == expected && t == table)
  return .firstRow table col

private def mapped? (r : Routine) (name : Name) (p : PLProgram) : Option Stream := do
  let .setOf ⟨.named none t,[]⟩ := r.result | none
  let .returnRows q .done := p | none
  let .select sel := q.body | none
  let some (.rangeFunction (.call ["generate_series"] [.unary .neg (.literal (.int start)),last])
    (some table) [n] false false) := sel.source | none
  let [.expression (.call [fn] [arg]) none,.expression x none,.expression gt none] := sel.items | none
  let some (.binary .eq (.binary .mod y (.literal (.int d))) (.literal (.int 0))) := sel.whereClause | none
  let expected : Advanced.Query := {body := .select {items := sel.items,source := sel.source,whereClause := sel.whereClause}}
  guard (q == expected && name != n && name != table && localName name && localName table && localName n &&
    last == ref name && x == field table n && arg == .cast x ⟨.text,[]⟩ &&
    y == x && gt == .binary .gt x (.literal (.int 0)) && start ≤ 2147483647 &&
    d > 0 && d ≤ 2147483647 && fn != r.name && r.name != "generate_series")
  return .mapped t fn start d

private def stream? (r : Routine) : Option Stream := do
  let .plpgsql p := r.body | none
  match r.arguments with
  | [⟨none,⟨.int,[]⟩,.input⟩] => firstRow? r p
  | [⟨some n,⟨.int,[]⟩,.input⟩] => mapped? r n p
  | [⟨none,⟨.named none "anyarray",[]⟩,.input⟩] =>
    let .declared [.scalar ⟨n,⟨.array (.named none t),[]⟩,false,false,none⟩]
      (.forEach none dest 1 x (.raiseMessage .notice "%" [value] .done) .done []) .done := p | none
    guard (r.result == .voidFunction && localName n && n == dest && x == input 1 && value == ref n)
    return .slices t
  | [⟨none,⟨.int,[]⟩,.input⟩,⟨none,⟨.int,[]⟩,.input⟩] =>
    let .setOf ⟨.named none t,[]⟩ := r.result | none
    let .forRange none n false x y none
      (.returnNext (.row [i,.call ["nextval"] [.literal (.text seq)]]) .done) .done := p | none
    guard (x == input 1 && y == input 2 && i == ref n && localName n &&
      r.properties.isEmpty && r.name != "nextval")
    return .sequence t seq
  | _ => none

structure StreamProof (r : Routine) where
  plan : Stream
  extracted : stream? r = some plan
  transfer : plan.Law

def streamProof? (r : Routine) : Option (StreamProof r) :=
  match h : stream? r with
  | some p => some ⟨p,h,p.correct⟩
  | none => none

private def streamReport? (r : Routine) : Option Lean.Json := do
  let w ← streamProof? r
  let facts : List (String × Lean.Json) := match w.plan with
    | .firstRow t col => [("relation",Lean.toJson t),("integerKey",Lean.toJson col),
      ("scope","Given a readable table of the return row type, take the first row matching the integer argument in scan order or assign all NULL fields if none match.")]
    | .sequence t seq => [("requiresComposite",Lean.toJson t),("nextval",Lean.toJson seq),
      ("scope","For non-NULL integer bounds and a result of integer and bigint, pair each inclusive ascending index with the corresponding successful stock nextval call.")]
    | .slices t => [("arrayElement",Lean.toJson t),("slice",1),
      ("scope","For a nonempty array of this element type with printable slices, pass each last-dimension slice unchanged to one NOTICE.")]
    | .mapped t fn a d => [("requiresComposite",Lean.toJson t),("map",Lean.toJson fn),
      ("first",Lean.toJson (-(Int.ofNat a))),("divisor",Lean.toJson d),
      ("scope","Given a scalar text mapping and a text, integer, Boolean result descriptor, filter the stock integer series through the input bound for divisibility. Return the resolved text function of each integer spelling, the integer and its positivity in a matching row type.")]
  return Lean.Json.mkObj ([("stage",Lean.toJson "on-entry")] ++ facts)

/- An INSERT-only branch of a trigger looks up one parent, checks an
integer bound and constructs a qualified label. The UPDATE branch is
irrelevant once successful compilation and an INSERT firing are given. -/
structure Lookup where
  source : Name
  table : Name
  key : Name
  incoming : Name
  index : Name
  bound : Name
  target : Name
  head : String
  separator : String
  maxLength : Nat

private def exceptionOnly : PLProgram → Bool
  | .raiseMessage .exception msg [] .done => !msg.contains '%'
  | _ => false

private def labelPlan? (p : PLProgram) (tmp incoming index : Name) :
    Option (Name × String × String × Nat) := do
  let .assign a (.concat (.literal (.text first)) (.call ["pg_catalog","btrim"] [x]))
    (.assign b (.concat y (.literal (.text sep)))
      (.assign c (.concat z (.cast k ⟨.text,[]⟩)) tail)) := p | none
  let .branch (.binary .gt (.call ["length"] [v]) (.literal (.int limit)))
      (.raiseMessage .exception msg [w] .done) .done
      (.assignField "new" dest value (.returnValue (.column none "new" none) .done)) := tail | none
  guard (a == tmp && b == tmp && c == tmp && x == field "new" incoming && k == field "new" index &&
    [y,z,v,w,value].all (· == ref tmp) && msg.toList.filter (· == '%') == ['%'] && limit ≤ 2147483647)
  return (dest,first,sep,limit)

private def triggerLookup? (r : Routine) : Option Lookup := do
  guard (r.arguments.isEmpty && r.result == .scalar (named "trigger") && r.name != "length")
  let .plpgsql (.declared [.scalar ⟨tmp,⟨.text,[]⟩,false,false,none⟩,
    .typeRef unused [source,anchor] false false none none,.recordVar recName]
      (.intoRows q false [dest] noneOrBranches) .done) := r.body | none
  let .select sel := q.body | none
  let some (.table table none [] none) := sel.source | none
  let some (.binary .eq (.column none key none) (.column (some "new") incoming none)) := sel.whereClause | none
  let expected : Advanced.Query := {body := .select {items := [.all none none],source := sel.source,whereClause := sel.whereClause}}
  let .branch (.unary .not (.column none "found" none)) missing .done
    (.branch (.binary .or (.binary .lt (.column (some "new") index none) (.literal (.int 1)))
      (.binary .gt x (.column (some n) bound none))) outside .done next) := noneOrBranches | none
  let .branch (.binary .and (.binary .eq (.column none "tg_op" none) (.literal (.text "UPDATE")))
    (.binary .ne a b)) _ .done label := next | none
  let (target,head,separator,limit) ← labelPlan? label tmp incoming index
  let names := [tmp,unused,recName,key,"new","old","found","tg_op"]
  guard (names.eraseDups.length == names.length && !names.any (·.startsWith "$") &&
    [incoming,index,target].eraseDups.length == 3 && key != bound &&
    q == expected && recName == dest && recName == n && anchor == target &&
    x == field "new" index && a == field "new" incoming && b == field "old" incoming &&
    exceptionOnly missing && exceptionOnly outside)
  return ⟨source,table,key,incoming,index,bound,target,head,separator,limit⟩

def Lookup.label (p : Lookup) (trimmed : String) (slot : Int) :=
  p.head ++ trimmed ++ p.separator ++ toString slot

def Lookup.run (p : Lookup) (trimmed : String) (slot : Int) (parentLimit : Option Int) :
    Except String String :=
  match parentLimit with
  | none => .error "P0001"
  | some limit =>
    if slot < 1 ∨ limit < slot then .error "P0001"
    else if (p.label trimmed slot).length > p.maxLength then .error "P0001"
    else .ok (p.label trimmed slot)

theorem Lookup.correct (p : Lookup) (trimmed : String) (slot : Int) (limit : Int) :
    p.run trimmed slot none = .error "P0001" ∧
    (p.run trimmed slot (some limit) = .ok (p.label trimmed slot) ↔
      1 ≤ slot ∧ slot ≤ limit ∧ (p.label trimmed slot).length ≤ p.maxLength) := by
  refine ⟨rfl,?_⟩
  simp only [run]
  split
  · simp; omega
  · split <;> simp <;> omega

structure LookupProof (r : Routine) where
  plan : Lookup
  extracted : triggerLookup? r = some plan
  transfer : ∀ trimmed slot limit,
    plan.run trimmed slot none = .error "P0001" ∧
    (plan.run trimmed slot (some limit) = .ok (plan.label trimmed slot) ↔
      1 ≤ slot ∧ slot ≤ limit ∧ (plan.label trimmed slot).length ≤ plan.maxLength)

def lookupProof? (r : Routine) : Option (LookupProof r) :=
  match h : triggerLookup? r with
  | none => none
  | some p => some ⟨p,h,p.correct⟩

private def lookupReport? (r : Routine) : Option Lean.Json := do
  match lookupProof? r with
  | none => none
  | some w =>
    let p := w.plan
    return Lean.Json.mkObj [("stage","on-entry"),("relation",Lean.toJson p.source),
      ("lookup",Lean.toJson [p.table,p.key,p.bound]),("fields",Lean.toJson [p.incoming,p.index,p.target]),
      ("label",Lean.toJson [p.head,p.separator]),("maxLength",Lean.toJson p.maxLength),
      ("scope","On a BEFORE INSERT row firing with stock text and integer operations, non-NULL input fields and bounds, at most one visible matching parent and a writable label field of sufficient length, a missing parent, out-of-range index or overlong label raises P0001. Otherwise store the trimmed key and decimal index with the indicated affixes.")]

/-- Runtime SQL can fail or change database state. Here the condition
explicitly includes completion of every earlier command. The final static
assignment overwrites both fields, independently of every earlier row. -/
structure Overwrite where
  target : Name
  first : Nat
  second : Nat
  preceding : Nat

private def lastWrite? (n : Name) : PLProgram → Option (Nat × Nat × Nat)
  | .executeSQL (.template (.query q)) [] (.into false [dest]) (.returnValue v .done) => do
    let .select sel := q.body | none
    let [.expression (.literal (.int x)) none,.expression (.literal (.int y)) none] := sel.items | none
    guard (dest == n && v == ref n && x ≤ 2147483647 && y ≤ 2147483647 &&
      q == {body := .select {items := sel.items}})
    return (x,y,0)
  | .executeSQL _ _ _ tail | .raiseMessage .notice _ _ tail => do
    let (x,y,i) ← lastWrite? n tail
    return (x,y,i+1)
  | _ => none

private def overwrite? (r : Routine) : Option Overwrite := do
  guard (r.result == .scalar (named "record") && r.arguments == [⟨none,⟨.varchar,[]⟩,.input⟩])
  let .plpgsql (.declared ds body .done) := r.body | none
  let destinations : List (Name × Name) := ds.filterMap (fun
    | .scalar ⟨n,⟨.named none t,[]⟩,false,false,none⟩ => some (n,t)
    | _ => none)
  let [(n,t)] := destinations | none
  guard (localName n && ds.all (fun d => d matches .recordVar _ | .rowType .. | .scalar ..))
  let (x,y,k) ← lastWrite? n body
  guard (k > 0)
  return ⟨t,x,y,k⟩

def Overwrite.apply (p : Overwrite) (earlier : Option StateRow) : Option StateRow :=
  let step := fun (row : Option StateRow) => ((some (Int.ofNat p.first),some (Int.ofNat p.second)) :: row.toList).head?
  step earlier

theorem Overwrite.independent (p : Overwrite) (earlier : Option StateRow) :
    p.apply earlier = some (some (Int.ofNat p.first), some (Int.ofNat p.second)) := rfl

structure OverwriteProof (r : Routine) where
  plan : Overwrite
  extracted : overwrite? r = some plan
  transfer : ∀ earlier, plan.apply earlier = some (some (Int.ofNat plan.first),some (Int.ofNat plan.second))

def overwriteProof? (r : Routine) : Option (OverwriteProof r) :=
  match h : overwrite? r with
  | none => none
  | some p => some ⟨p,h,p.independent⟩

def OverwriteProof.report {r : Routine} (w : OverwriteProof r) : Lean.Json :=
  let p := w.plan
  Lean.Json.mkObj [("stage","after-prefix"),("requiresComposite",Lean.toJson p.target),
      ("preceding",Lean.toJson p.preceding),("result",Lean.toJson [p.first,p.second]),
      ("scope","Only after all earlier commands complete, if the destination and caller record both have two integer fields, the final literal SELECT replaces both cells. No assertion about earlier dynamic SQL or its effects.")]

def report? (r : Routine) : Option Lean.Json := do
  guard (r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    r.result != .procedure && r.arguments.all (fun a => a.mode == .input) &&
    (r.properties matches [] | [.volatility "volatile"] | [.volatility "stable"] | [.volatility "immutable"]))
  operationReport? r <|> stateReport? r <|> streamReport? r <|> lookupReport? r <|> (overwriteProof? r).map OverwriteProof.report

end SQLean.PLpgSQL.BodyEffects
