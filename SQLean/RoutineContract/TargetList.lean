import SQLean.RoutineContract.InputCalls
import SQLean.RoutineContract.ConcreteInvocation
import SQLean.RoutineContract.TargetCall
import SQLean.RoutineContract.Checker
import SQLean.RoutineContract.SQLPolymorphicOperators
import SQLean.PLpgSQL.TargetCall

/-! Bind each application in a plain SELECT independently. All argument
and candidate errors are resolved before any result requires a body.
Repeated names, aliases and calls occupy distinct positions. -/
namespace SQLean.RoutineContract.TargetList
open Advanced SelectContract NamedArguments
open Lean (Json toJson)

variable {r : Routine} {doc : Json} {source : String}

def singleton (item : Advanced.SelectItem) : Advanced.Statement :=
  .query {body := .select {items := [item]}}

def query (item : Advanced.SelectItem) : String := renderPostgres (singleton item)

def context (doc : Json) (item : Advanced.SelectItem) : Json :=
  doc.setObjVal! "routineNamedCall" (toJson (query item))

structure Member (r : Routine) (doc : Json) where
  item : Advanced.SelectItem
  exactParse : ((Advanced.parse (query item)).toOption == some (singleton item)) = true
  selection : ConcreteInvocation.Selection r (context doc item) (query item)

/-- An unaliased named, expanded or packed SQL call uses the same argument
layout as an isolated call. The adjacent SELECT items are not arguments.
Only a scalar result with no OUT slots uses this projection. -/
private def scalarForm (r : Routine) (stmt : Advanced.Statement) : Bool := Id.run do
  unless r.body.sql?.isSome && (r.result matches .scalar _) && (outputArgs r).isEmpty &&
      !anonymousSqlRecord r do return false
  let .query q := stmt | return false
  let .select s := q.body | return false
  let [.expression e none] := s.items | return false
  unless q == {body := .select {items := s.items}} do return false
  match e with
  | .namedCall .. => return !PositionalArguments.variadic r
  | .call .. | .pgScalar (.quantifiedCall .variadic _ _ []) _ =>
    return (PositionalArguments.variadicFamily? r).isSome
  | _ => return false

private def namedForm (r : Routine) (stmt : Advanced.Statement) : Bool := Id.run do
  let .query q := stmt | return false
  let .select s := q.body | return false
  let [.expression (.namedCall ..) none] := s.items | return false
  return r.result != .procedure && !anonymousSqlRecord r && q == {body := .select {items := s.items}}

variable {sql : String} {call : Call r sql}

/-- The ordinary command parser in `call.shape` establishes the routine,
actual order, named positions and VARIADIC marker. Resolve the output
against the bound input types, keeping the original SQL declaration. -/
structure Scalar (d : Decision call) where
  form : scalarForm r call.tree = true
  types : List ScalarType
  flags : List Bool
  bound : d.inputs = some (types,flags)
  specialized : Routine
  resolved : invocationRoutine r (some types) (arrayPolymorphic r) = .ok specialized
  column : OutputColumn
  result : DeclaredRange.result? specialized = some [column]
  label : column.name = call.cmd.name

private def scalar? (d : Decision call) : Option (Scalar d) := do
  if form : scalarForm r call.tree = true then
    let some ⟨(ts,bs),bound⟩ := d.inputs.attach | none
    match resolved : invocationRoutine r (some ts) (arrayPolymorphic r) with
    | .ok inst =>
      match result : DeclaredRange.result? inst with
      | some [col] =>
        if label : col.name = call.cmd.name then return ⟨form,ts,bs,bound,inst,resolved,col,result,label⟩
        none
      | _ => none
    | .error _ => none
  none

theorem Scalar.unique {d : Decision call} (x y : Scalar d) :
    x.types = y.types ∧ x.flags = y.flags ∧ x.column = y.column := by
  obtain ⟨ts,bs⟩ := Prod.mk.inj (Option.some.inj (x.bound.symm.trans y.bound))
  have h := x.resolved
  rw [ts] at h
  have out := x.result
  rw [Except.ok.inj (h.symm.trans y.resolved)] at out
  exact ⟨ts,bs,(List.cons.inj (Option.some.inj (out.symm.trans y.result))).1⟩

def Scalar.report {d : Decision call} (p : Scalar d) : Json :=
  let ty := UnknownArguments.label p.column.type.base
  let col := [("name",toJson p.column.name),("type",toJson ty)]
  Json.mkObj (col ++ [("setReturning",toJson false),("fields",toJson [Json.mkObj col])])

/-- The written order of a named call can differ from the entry frame.
The layout supplies both the concrete types and the NULL bits in declaration
order. A single OUT column takes the function name in a target list. -/
structure Named (d : Decision call) where
  form : namedForm r call.tree = true
  layout : Layout call
  args : NamedArguments.Binding layout
  matched : ∃ limit ordered plain, d = .matched limit ordered plain layout (.execute args)
  columns : List OutputColumn
  declared : DeclaredRange.result? args.concrete = some columns
  nonempty : columns ≠ []

private def named? (d : Decision call) : Option (Named d) := do
  if form : namedForm r call.tree = true then
    match matched : d with
    | .matched limit ordered plain layout (.execute args) =>
      let some ⟨cols,declared⟩ := (DeclaredRange.result? args.concrete).attach | none
      if filled : cols ≠ [] then return ⟨form,layout,args,⟨limit,ordered,plain,matched⟩,cols,declared,filled⟩
      none
    | _ => none
  none

theorem Named.bound {d : Decision call} (p : Named d) :
    d.inputs = some (p.args.inputs,p.args.flags) ∧ p.layout.flags = some p.args.flags := by
  obtain ⟨_,_,_,eq⟩ := p.matched
  exact ⟨congrArg Decision.inputs eq, p.args.nulls⟩

def Named.column {d : Decision call} (p : Named d) : OutputColumn :=
  match p.columns with
  | [col] => {col with name := call.cmd.name}
  | _ => ⟨call.cmd.name,⟨.catalogAtom .anonymousRecord,true⟩,none⟩

def Named.report {d : Decision call} (p : Named d) : Json :=
  let ty := if p.columns.length > 1 then "record" else UnknownArguments.label p.column.type.base
  Json.mkObj [("name",toJson p.column.name),("type",toJson ty),
    ("setReturning",toJson (effectiveResult r matches .setOf _)),
    ("fields",toJson (p.columns.map fun c =>
      Json.mkObj [("name",toJson c.name),("type",toJson (UnknownArguments.label c.type.base))]))]

/-- As for positional OUT records, the absence of an array type can be
observed only on entry. For named calls the flags must be taken in
declaration order, including any defaults. -/
structure NamedLate (d : Decision call) where
  form : namedForm r call.tree = true
  entry : PLpgSQL.PolymorphicEntry.Witness r
  record : 1 < (outputArgs r).length
  layout : Layout call
  family : UnknownArguments.Assignment layout.trial
  common : Bool
  failure : ∃ limit ordered plain actual demand seen,
    d = .matched limit ordered plain layout (.missingArray family actual common demand seen)
  onlyOutputs : UnknownArguments.needsArray layout.trial common false = false
  inputs : List ScalarType
  concrete : (inputArgs r).mapM (UnknownArguments.resolve? family.simple family.common) = some inputs
  flags : List Bool
  present : layout.flags = some flags
  action : NullInputAction
  selected : nullInputAction? r flags = some action

private def namedLate? (d : Decision call) : Option (NamedLate d) := do
  match failed : d with
  | .matched limit ordered plain layout (.missingArray family actual common demand seen) =>
    if h : namedForm r call.tree = true ∧ 1 < (outputArgs r).length ∧
        UnknownArguments.needsArray layout.trial common false = false then
      let entry ← PLpgSQL.PolymorphicEntry.certify r
      let some ⟨ts,concrete⟩ := ((inputArgs r).mapM
        (UnknownArguments.resolve? family.simple family.common)).attach | none
      let some ⟨flags,present⟩ := layout.flags.attach | none
      let some ⟨a,selected⟩ := (nullInputAction? r flags).attach | none
      return ⟨h.1,entry,h.2.1,layout,family,common,⟨limit,ordered,plain,actual,demand,seen,failed⟩,
        h.2.2,ts,concrete,flags,present,a,selected⟩
    none
  | _ => none

def NamedLate.fields {d : Decision call} (w : NamedLate d) : List (String × Json) :=
  let named := Json.mkObj [("stage",toJson "bound"),("supplied",toJson call.cmd.arguments.length),
    ("positions",toJson w.layout.supplied),("defaults",toJson (missing r w.layout.supplied)),
    ("inputTypes",toJson (w.inputs.map UnknownArguments.label)),("nullInputs",toJson w.flags)]
  let target := Json.mkObj [("name",toJson call.cmd.name),("type",toJson "record"),
    ("setReturning",toJson (effectiveResult r matches .setOf _)),("fields",.null)]
  let stage := if w.action == .enterBody then
      Json.mkObj [("stage",toJson "output-resolution"),("sqlstate",toJson "42704")]
    else Json.mkObj [("stage",toJson "strict-bypass")]
  [("namedCall",named),("selectedCall",target),("plpgsqlTarget",stage)]

inductive Binding (m : Member r doc) where
  | missing (w : InputCalls.Missing m.selection.base)
  | failed (c : Call r m.selection.base.sql) (e : InputCalls.Evaluation (context doc m.item) c)
      (problem : Diagnostic) (refusal : e.decision.issue = some problem)
  | conversion (c : Call r m.selection.base.sql) (e : InputCalls.Evaluation (context doc m.item) c)
      (code : String) (refusal : e.error? = some code)
  | ready (c : Call r m.selection.base.sql) (e : InputCalls.Evaluation (context doc m.item) c)
      (accepted : e.error? = none) (target : TargetCall.Projection e.decision)
      (action : NullInputAction) (entered : nullInputAction? r target.flags = some action)
  | scalar (c : Call r m.selection.base.sql) (e : InputCalls.Evaluation (context doc m.item) c)
      (accepted : e.error? = none) (target : Scalar e.decision)
      (action : NullInputAction) (entered : nullInputAction? r target.flags = some action)
  | named (c : Call r m.selection.base.sql) (e : InputCalls.Evaluation (context doc m.item) c)
      (accepted : e.error? = none) (target : Named e.decision)
      (action : NullInputAction) (entered : nullInputAction? r target.args.flags = some action)
  | late (c : Call r m.selection.base.sql) (e : InputCalls.Evaluation (context doc m.item) c)
      (accepted : e.error? = none) (target : PLpgSQL.TargetCall.LateFields e.decision)
  | namedLate (c : Call r m.selection.base.sql) (e : InputCalls.Evaluation (context doc m.item) c)
      (accepted : e.error? = none) (target : NamedLate e.decision)

def bind? (m : Member r doc) : Option (Binding m) := do
  let tree := m.selection.base.request.tree
  guard ((ordinaryTarget? r tree).isSome ||
    ((m.selection.witness.isSome || m.selection.base.search.isSome) &&
      (scalarForm r tree || namedForm r tree)))
  if let some w := InputCalls.missing? m.selection.base then return .missing w
  let .ok c ← m.selection.base.request.uniform? | none
  let e ← InputCalls.evaluate? m.selection.base c
  match converted : e.error? with
  | some code => return .conversion c e code converted
  | none =>
    if let some late := PLpgSQL.TargetCall.late? e.decision then return .late c e converted late
    if let some late := namedLate? e.decision then return .namedLate c e converted late
    match issue : e.decision.issue with
    | some d => return .failed c e d issue
    | none =>
      if let some t := scalar? e.decision then
        match act : nullInputAction? r t.flags with
        | some a => return .scalar c e converted t a act
        | none => none
      if let some t := named? e.decision then
        match act : nullInputAction? r t.args.flags with
        | some a => return .named c e converted t a act
        | none => none
      let t ← TargetCall.certify? e.decision
      match act : nullInputAction? r t.flags with
      | some a => return .ready c e converted t a act
      | none => none

structure Slot (r : Routine) (doc : Json) extends Member r doc where
  binding : Binding toMember
  determined : bind? toMember = some binding

def slot? (r : Routine) (doc : Json) (item : Advanced.SelectItem) :
    Option {x : Slot r doc // x.item = item} := do
  if parsed : ((Advanced.parse (query item)).toOption == some (singleton item)) = true then
    let s ← ConcreteInvocation.select? r (context doc item) (query item)
    guard (r.body.sql?.isSome || s.witness.isSome)
    let m : Member r doc := ⟨item,parsed,s⟩
    match determined : bind? m with
    | some b => return ⟨⟨m,b,determined⟩,rfl⟩
    | none => none
  none

/-- Relate every original AST position to exactly one binding. No alias
or function name is used as a key. -/
def bindings? (r : Routine) (doc : Json) : (items : List Advanced.SelectItem) →
    Option {xs : List (Slot r doc) // xs.map (·.item) = items}
  | [] => some ⟨[],rfl⟩
  | item :: rest => do
    let x ← slot? r doc item
    let xs ← bindings? r doc rest
    return ⟨x.val :: xs.val,by simp [x.property,xs.property]⟩

variable {m : Member r doc}

def Binding.issue : Binding m → Option Diagnostic
  | .missing _ => some ⟨"postgresql.42883","The nested routine is absent from the complete search path"⟩
  | .failed _ _ d _ => some d
  | .conversion _ _ code _ => some ⟨"postgresql." ++ code,"Argument conversion failed"⟩
  | .ready .. | .scalar .. | .named .. | .late .. | .namedLate .. => none

/-- The declared projection already reflects the supplied alias and
this application's type vector. A composite still occupies one slot. -/
def Binding.column? : Binding m → Option OutputColumn
  | .ready _ _ _ t .. => some t.column
  | .scalar _ _ _ t .. => some t.column
  | .named _ _ _ t .. => some t.column
  | .late _ _ _ t => some ⟨t.name,⟨.catalogAtom .anonymousRecord,true⟩,none⟩
  | .namedLate c .. => some ⟨c.cmd.name,⟨.catalogAtom .anonymousRecord,true⟩,none⟩
  | _ => none

def caller (types : List ScalarType) : PLpgSQL.Caller := {routineInvocationTypes := some types}

private def Binding.entry : Binding m → Option (List ScalarType × NullInputAction)
  | .ready _ _ _ t a _ => some (t.types,a)
  | .scalar _ _ _ t a _ => some (t.types,a)
  | .named _ _ _ t a _ => some (t.args.inputs,a)
  | .late _ _ _ t => some (t.inputs,t.action)
  | .namedLate _ _ _ t => some (t.inputs,t.action)
  | _ => none

/-- Every binding either has an argument error, enters at its own type
vector, or has a null-input witness for skipping this application alone. -/
def Binding.Valid (b : Binding m) : Prop :=
  match b.entry with
  | some (ts,a) => a ≠ .enterBody ∨ Certificate .basicV37 [] r (caller ts)
  | none => False

theorem Binding.hasColumn (b : Binding m) (valid : b.Valid) : b.column?.isSome = true := by
  cases b <;> simp_all [Valid,entry,column?]

/-- Only an entered body can produce an operator error. For an offset
expression, require the independent exclusion of matching stock overloads
at this position's concrete input type before returning SQLSTATE 42883. -/
def bodyFailure (r : Routine) (ts : List ScalarType) (failure : Failure) : Failure :=
  match ts,failure with
  | [t],.invalid d | [t],.unsupported d =>
    if d.code == "operator_signature" && (PLpgSQL.PolymorphicOperator.offset? r t).isSome then
      .invalid ⟨"postgresql.42883","No addition operator for this argument and an integer offset"⟩
    else failure
  | _,_ => failure

private def Binding.lateFields : Binding m → Bool
  | .late .. | .namedLate .. => true
  | _ => false

def Binding.check (b : Binding m) : Option (Option Diagnostic) :=
  match b.entry with
  | some (ts,a) =>
    if a ≠ .enterBody then some none else if b.lateFields then
      some (some ⟨"postgresql.42704","No array type for the element of an OUT field"⟩)
    else
    match (RoutineContract.check .basicV37 [] r 1024 (caller ts)).mapError (bodyFailure r ts) with
    | .ok _ => some none
    | .error (.invalid d) => some (some d)
    | .error _ => none
  | _ => none

theorem Binding.sound (b : Binding m) (success : b.check = some none) : b.Valid := by
  cases h : b.entry <;> simp [check,Valid,h] at *
  cases late : b.lateFields <;> simp [late] at success
  · split at success
    · rename_i cert _
      exact Or.inr cert.down
    all_goals exact Or.inl (fun enters => by cases success enters)
  · exact Or.inl success

def Slot.issue (x : Slot r doc) : Option Diagnostic := x.binding.issue

/-- Accept a body error only if all other applications are certified
or skipped. Multiple failing bodies can be inspected in a different
order by the planner and executor. -/
def bodies : List (Slot r doc) → Option (Option Diagnostic)
  | [] => some none
  | x :: xs => do
    let head ← x.binding.check
    let rest ← bodies xs
    match head, rest with
    | some _, some _ => none
    | _, _ => return head <|> rest

/-- If every concrete target repeats the same expression and the
checker returns exactly the same missing-relation diagnostic at every
site, execution order cannot distinguish the first body error. -/
structure Repeated (xs : List (Slot r doc)) (d : Diagnostic) where
  item : Advanced.SelectItem
  failure : d.code = "relation_binding"
  all : ∀ x ∈ xs, x.selection.witness.isSome = true ∧ (x.item == item) = true ∧
    x.binding.check = some (some d)

def repeated? (xs : List (Slot r doc)) : Option {d : Diagnostic // Nonempty (Repeated xs d)} := do
  let first ← xs.head?
  let some d ← first.binding.check | none
  if code : d.code = "relation_binding" then
    if ok : ∀ x ∈ xs, x.selection.witness.isSome = true ∧ (x.item == first.item) = true ∧
        x.binding.check = some (some d) then
      return ⟨d,⟨⟨first.item,code,ok⟩⟩⟩
  none

def assess (xs : List (Slot r doc)) : Option (Option Diagnostic) :=
  match xs.findSome? Slot.issue with
  | some d => some (some d)
  | none =>
    match bodies xs with
    | some d => some d
    | none => (repeated? xs).map (fun e => some e.val)

theorem priority {xs : List (Slot r doc)} (early : xs.findSome? Slot.issue = some d) :
    assess xs = some (some d) := by simp [assess,early]

/-- Where the ordinary body rule cannot choose a single error, a
reported error after binding must hold at every original position. -/
theorem unanimous {xs : List (Slot r doc)} (bound : xs.findSome? Slot.issue = none)
    (ambiguous : bodies xs = none) (reported : assess xs = some (some d)) :
    ∀ x ∈ xs, x.binding.check = some (some d) := by
  simp only [assess,bound,ambiguous] at reported
  obtain ⟨error,_,same⟩ := Option.map_eq_some_iff.mp reported
  obtain ⟨w⟩ := error.property
  rw [← Option.some.inj same]
  exact fun x hx => (w.all x hx).2.2

theorem sound {xs : List (Slot r doc)} (ok : assess xs = some none) :
    ∀ x ∈ xs, x.binding.Valid := by
  have proved : bodies xs = some none := by
    unfold assess at ok
    split at ok
    · simp at ok
    · split at ok
      · rename_i h
        rw [h]
        exact ok
      · simp at ok
  clear ok
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : x.binding.check with
    | none => simp [bodies,h] at proved
    | some v =>
      cases v with
      | none =>
        cases next : bodies xs with
        | none => simp [bodies,h,next] at proved
        | some other =>
          cases other with
          | none => exact List.forall_mem_cons.mpr ⟨x.binding.sound h,ih next⟩
          | some _ => simp [bodies,h,next] at proved
      | some d =>
        cases next : bodies xs with
        | none => simp [bodies,h,next] at proved
        | some other => cases other <;> simp [bodies,h,next] at proved

/-- Every bound PL/pgSQL slot needs entry evidence at this projection.
Named NULL bits follow the argument layout. A late record resolves
its OUT fields only on entry. -/
def Binding.Planned : Binding m → Prop
  | .ready _ _ _ target .. => Nonempty (PLpgSQL.TargetCall.Assessment target)
  | .named _ _ _ t a _ => t.layout.flags = some t.args.flags ∧
      nullInputAction? r t.args.flags = some a
  | .late _ _ _ t => nullInputAction? r t.flags = some t.action
  | .namedLate _ _ _ t => t.layout.flags = some t.flags ∧ nullInputAction? r t.flags = some t.action
  | _ => False

private def Binding.hasPlan : Binding m → Bool
  | .ready _ _ _ target .. => (PLpgSQL.TargetCall.assess? target).isSome
  | .named .. | .late .. | .namedLate .. => true
  | _ => false

private theorem Binding.planned (b : Binding m) (h : b.hasPlan = true) : b.Planned := by
  cases b with
  | ready _ _ _ target _ _ =>
    obtain ⟨assessment,_⟩ := Option.isSome_iff_exists.mp
      (show (PLpgSQL.TargetCall.assess? target).isSome = true from h)
    exact ⟨assessment⟩
  | named _ _ _ t _ entered => exact ⟨t.bound.2,entered⟩
  | late _ _ _ t => exact t.selected
  | namedLate _ _ _ t => exact ⟨t.present,t.selected⟩
  | _ => simp [hasPlan] at h

private def plans? (xs : List (Slot r doc)) : Option (PLift
    (r.body.sql?.isSome = false → xs.findSome? Slot.issue = none →
      ∀ x ∈ xs, x.binding.Planned)) := do
  if complete : (r.body.sql?.isSome || (xs.findSome? Slot.issue).isSome ||
      xs.all (fun x => x.binding.hasPlan)) = true then
    return ⟨by
      intro pl bound x h
      have all : xs.all (fun y => y.binding.hasPlan) = true := by
        simpa [pl,bound] using complete
      exact x.binding.planned (List.all_eq_true.mp all x h)⟩
  none

/-- A declaration with a singleton caller has its own direct checker.
Standalone SELECTs use the same ordered projection for one or more slots. -/
structure Projection (minimum : Nat) (r : Routine) (doc : Json) (source : String) where
  original : PostgresGrammar.Parsed source
  raw : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none
  items : List Advanced.SelectItem
  plain : ((Advanced.parse source).toOption == some (.query {body := .select {items}})) = true
  positive : 0 < minimum
  size : minimum ≤ items.length ∧ items.length ≤ 1664
  slots : List (Slot r doc)
  ordered : slots.map (·.item) = items
  frames : r.body.sql?.isSome = false → slots.findSome? Slot.issue = none →
    ∀ x ∈ slots, x.binding.Planned
  issue : Option Diagnostic
  assessed : assess slots = some issue

abbrev Batch := Projection 2

variable {minimum : Nat}

theorem Projection.valid (b : Projection minimum r doc source) (ok : b.issue = none) :
    ∀ x ∈ b.slots, x.binding.Valid := sound (b.assessed.trans (by rw [ok]))

theorem Projection.atPosition (b : Projection minimum r doc source) (ok : b.issue = none)
    {i : Nat} {item : Advanced.SelectItem} (found : b.items[i]? = some item) :
    ∃ x : Slot r doc, b.slots[i]? = some x ∧ x.item = item ∧ x.binding.Valid := by
  rw [← b.ordered,List.getElem?_map] at found
  obtain ⟨x,h,eq⟩ := Option.map_eq_some_iff.mp found
  exact ⟨x,h,eq,b.valid ok x (List.mem_of_getElem? h)⟩

theorem Batch.valid (b : Batch r doc source) (ok : b.issue = none) :
    ∀ x ∈ b.slots, x.binding.Valid := Projection.valid b ok

theorem Batch.atPosition (b : Batch r doc source) (ok : b.issue = none)
    {i : Nat} {item : Advanced.SelectItem} (found : b.items[i]? = some item) :
    ∃ x : Slot r doc, b.slots[i]? = some x ∧ x.item = item ∧ x.binding.Valid :=
  Projection.atPosition b ok found

/-- Preserve the existing Boolean report. Other PL/pgSQL results carry
the same entry or bypass evidence as an isolated SELECT target. -/
private def booleanBody (r : Routine) : Bool := Id.run do
  let some w := PLpgSQL.PolymorphicEntry.certify r | return false
  let .selected op := w.body | return false
  return op.operation matches .constant .. | .notice ..

private def scalarBody (r : Routine) : Bool :=
  (r.result matches .scalar _) && (outputArgs r).isEmpty &&
    (PLpgSQL.PolymorphicEntry.certify r).isSome

private def Binding.plTarget? : Binding m → Option Json
  | .ready _ _ _ target .. => (PLpgSQL.TargetCall.assess? target).map (·.report)
  | .named _ _ _ _ a _ =>
    some (Json.mkObj [("stage",toJson (if a == .enterBody then "body-entry" else "strict-bypass"))])
  | _ => none

/-- Read integer literals in declaration order. A NULL is a known
cell, whereas an unmodeled conversion leaves the value unknown. -/
private def signedCell? (args : List (Nat × Advanced.Expr)) (cell : Bool × Nat) :
    Option (Option Int) := do
  if cell.1 then return none
  let e ← args.lookup cell.2
  let n ← match e with
    | .cast x _ => Literal.signed? x
    | .unary .neg (.cast x _) => (Literal.signed? x).map Neg.neg
    | _ => Literal.signed? e
  return some n

/-- Only the scalar input slots are read by the arithmetic actions below. -/
private def signedFrame (cells : List (Option Int)) :
    SQLPolymorphicContainers.Frame r SQLPolymorphicOperators.Signed where
  read := fun {s} x => match s with
    | .elem _ => cells[x.index]?.join
    | _ => none
  display := fun _ n => toString n
  asText := fun _ n => toString n
  storage := fun _ => none
  image := fun _ => rfl

/-- A different SQL target may overflow before the statically ill-typed
body is entered. Use the arithmetic stages, including intermediate sums
and both array cells. For int2 + int4 the return assignment also has to
fit the narrower declared result. This guard does not turn an execution
failure into a typing error. -/
private def sqlArithmeticClear (c : Call r sql) (flags : List Bool) (result : ScalarType) :
    Bool := Id.run do
  let width : SQLPolymorphicOperators.Width ← match result.arrayElement with
    | .smallInt => pure .int2
    | .int32 => pure .int4
    | .int64 => pure .int8
    | _ => return true
  let some body := GuardedBody.certify r | return true
  unless body.action matches
      .shift (.arg _) _ | .offsets (.arg _) _ (.arg _) _ |
      .sum (.arg _) (.arg _) none | .sum (.arg _) (.arg _) (some (.arg _)) do
    return true
  let some positions := positions? r c.cmd | return false
  let some cells := flags.zipIdx.mapM (signedCell? (positions.zip c.cmd.arguments)) | return false
  return (SQLPolymorphicOperators.stages (signedFrame cells) body.action).all width.fits

/-- Do not pick a body diagnostic if another application might raise
a value error first. A strict bypass already counts as clear. -/
private def Binding.uncontested (b : Binding m) : Bool :=
  match b with
  | .ready c _ _ t action _ | .scalar c _ _ t action _ =>
    if r.body.sql?.isSome then
      action != .enterBody || sqlArithmeticClear c t.flags t.column.type.base || (b.check.bind id).isSome
    else
      match DeclaredRange.executionAt? c t.types t.flags with
      | some .clear => true
      | _ => (b.check.bind id).isSome
  | .named .. | .late .. | .namedLate .. => (b.check.bind id).isSome
  | _ => false

/-- Expansion, named record calls and PL/pgSQL OUT fields have no
multi-target failure-order proof here. Keep their single-site evidence
separate from the existing multi-target rule. -/
private def supportedList (r : Routine) (items : List Advanced.SelectItem) : Bool :=
  if items.length == 1 then r.body.sql?.isSome || (PLpgSQL.PolymorphicEntry.certify r).isSome
  else (r.body.sql?.isSome || scalarBody r) && items.all fun item =>
    match item with
    | .expression (.call ..) _ => !PositionalArguments.variadic r
    | .expression (.namedCall ..) _ => scalarForm r (singleton item)
    | _ => true

def checkFrom? (minimum : Nat) (r : Routine) (doc : Json) (source : String) :
    Option (Projection minimum r doc source) := do
  guard ((doc.getObjVal? "routineNamedCall").toOption == some (toJson source))
  let .query q ← (Advanced.parse source).toOption | none
  let .select s := q.body | none
  guard (supportedList r s.items)
  if size : 0 < minimum ∧ minimum ≤ s.items.length ∧ s.items.length ≤ 1664 then
    if plain : ((Advanced.parse source).toOption == some (.query {body := .select {items := s.items}})) = true then
      let original ← (PostgresGrammar.parse source).toOption
      if raw : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none then
        let slots ← bindings? r doc s.items
        match assessed : assess slots.val with
        | some d =>
          guard (d.all fun e => e.code.startsWith "postgresql." ||
            (repeated? slots.val).any (fun result => result.val == e))
          let ⟨frames⟩ ← plans? slots.val
          if d.isSome && (slots.val.findSome? Slot.issue).isNone then
            guard (slots.val.all fun x => x.binding.uncontested)
          return ⟨original,raw,s.items,plain,size.1,size.2,slots.val,slots.property,frames,d,assessed⟩
        | none => none
  none

def check? (r : Routine) (doc : Json) (source : String) : Option (Batch r doc source) :=
  checkFrom? 2 r doc source

def Binding.fields : Binding m → List (String × Json)
  | .missing w => [("namedCall",w.report)]
  | .failed _ e .. | .conversion _ e .. => ("namedCall",e.decision.report) :: e.fields
  | .ready _ e _ target action _ => [("namedCall",e.decision.report),("selectedCall",target.report),
      ("strictSkip",toJson (action != .enterBody))] ++ e.fields
  | .scalar _ e _ target action _ => [("namedCall",e.decision.report),("selectedCall",target.report),
      ("strictSkip",toJson (action != .enterBody))] ++ e.fields
  | .named _ e _ target action _ => [("namedCall",e.decision.report),("selectedCall",target.report),
      ("strictSkip",toJson (action != .enterBody))] ++ e.fields
  | .late _ e _ target => ("strictSkip",toJson (target.action != .enterBody)) :: target.fields ++ e.fields
  | .namedLate _ e _ target => ("strictSkip",toJson (target.action != .enterBody)) :: target.fields ++ e.fields

def Projection.report (b : Projection minimum r doc source) : Json :=
  let early := (b.slots.findSome? Slot.issue).isSome
  let pl := !early && !r.body.sql?.isSome && !booleanBody r
  Json.mkObj [("stage",toJson (if early then "arguments" else "bodies")),
    ("targets",toJson (b.slots.map fun s =>
      let extra := if pl then s.binding.plTarget?.toList.map (fun info => ("plpgsqlTarget",info)) else []
      Json.mkObj (s.selection.fields ++ s.binding.fields ++ extra)))]

def Projection.conditions (b : Projection minimum r doc source) : List String :=
  let rules := if PositionalArguments.variadic r then NamedArguments.variadicConditions
    else NamedArguments.conditions
  let extra := if r.body.sql?.isSome then
    ["Each SQL target is checked independently. Row counts, result values, privileges and execution failures remain external."]
    else if booleanBody r then
      ["Each PL/pgSQL target uses the installed Boolean function at its own concrete input type. Strict inputs bypass the body on NULL. Ordinary element output, notices, privileges and execution effects are external. Creation requires an independent judgment."]
    else if !(outputArgs r).isEmpty then
      ["A PL/pgSQL function with OUT fields contributes one target column. A strict NULL bypasses body entry and late record field specialization. Values and other execution effects are external."]
    else ["Each PL/pgSQL target specializes the installed scalar function independently. A strict call with a NULL argument bypasses the body. Execution diagnostics apply only if that target is reached. Creation, privileges, evaluation order and other execution effects require independent checks."]
  (b.slots.head?.map fun s => s.selection.conditions).getD [] ++ rules ++ extra

end SQLean.RoutineContract.TargetList
