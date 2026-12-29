import SQLean.RoutineContract.InputCalls
import SQLean.RoutineContract.ConcreteInvocation
import SQLean.RoutineContract.TargetCall
import SQLean.RoutineContract.Checker

/-! Bind each application in a plain SELECT independently. All argument
and candidate errors are resolved before any result requires an SQL body.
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

/-- An unaliased named or packed SQL call uses the same argument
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
  | .pgScalar (.quantifiedCall .variadic _ _ []) _ => return (PositionalArguments.variadicFamily? r).isSome
  | _ => return false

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

def bind? (m : Member r doc) : Option (Binding m) := do
  let tree := m.selection.base.request.tree
  guard ((ordinaryTarget? r tree).isSome || (m.selection.witness.isSome && scalarForm r tree))
  if let some w := InputCalls.missing? m.selection.base then return .missing w
  let .ok c ← m.selection.base.request.uniform? | none
  let e ← InputCalls.evaluate? m.selection.base c
  match converted : e.error? with
  | some code => return .conversion c e code converted
  | none =>
    match issue : e.decision.issue with
    | some d => return .failed c e d issue
    | none =>
      if let some t := scalar? e.decision then
        match act : nullInputAction? r t.flags with
        | some a => return .scalar c e converted t a act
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
  | .ready .. | .scalar .. => none

def caller (types : List ScalarType) : PLpgSQL.Caller := {routineInvocationTypes := some types}

private def Binding.entry : Binding m → Option (List ScalarType × NullInputAction)
  | .ready _ _ _ t a _ => some (t.types,a)
  | .scalar _ _ _ t a _ => some (t.types,a)
  | _ => none

/-- Every binding either has an argument error, enters at its own type
vector, or has a null-input witness for skipping this application alone. -/
def Binding.Valid (b : Binding m) : Prop :=
  match b.entry with
  | some (ts,a) => a ≠ .enterBody ∨ Certificate .basicV37 [] r (caller ts)
  | none => False

def Binding.check (b : Binding m) : Option (Option Diagnostic) :=
  match b.entry with
  | some (ts,a) =>
    if a ≠ .enterBody then some none else
    match RoutineContract.check .basicV37 [] r 1024 (caller ts) with
    | .ok _ => some none
    | .error (.invalid d) => some (some d)
    | .error _ => none
  | _ => none

theorem Binding.sound (b : Binding m) (success : b.check = some none) : b.Valid := by
  cases h : b.entry <;> simp [check,Valid,h] at *
  split at success
  · rename_i cert _
    exact Or.inr cert.down
  all_goals exact Or.inl (fun enters => by cases success enters)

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

structure Batch (r : Routine) (doc : Json) (source : String) where
  original : PostgresGrammar.Parsed source
  raw : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none
  items : List Advanced.SelectItem
  plain : ((Advanced.parse source).toOption == some (.query {body := .select {items}})) = true
  size : 2 ≤ items.length ∧ items.length ≤ 1664
  slots : List (Slot r doc)
  ordered : slots.map (·.item) = items
  issue : Option Diagnostic
  assessed : assess slots = some issue

theorem Batch.valid (b : Batch r doc source) (ok : b.issue = none) :
    ∀ x ∈ b.slots, x.binding.Valid := sound (b.assessed.trans (by rw [ok]))

theorem Batch.atPosition (b : Batch r doc source) (ok : b.issue = none)
    {i : Nat} {item : Advanced.SelectItem} (found : b.items[i]? = some item) :
    ∃ x : Slot r doc, b.slots[i]? = some x ∧ x.item = item ∧ x.binding.Valid := by
  rw [← b.ordered,List.getElem?_map] at found
  obtain ⟨x,h,eq⟩ := Option.map_eq_some_iff.mp found
  exact ⟨x,h,eq,b.valid ok x (List.mem_of_getElem? h)⟩

/-- Restrict PL/pgSQL to certified single-argument Boolean functions
whose only possible side effect is a NOTICE. Creation is independent. -/
private def booleanBody (r : Routine) : Bool := Id.run do
  let some w := PLpgSQL.PolymorphicEntry.certify r | return false
  let .selected op := w.body | return false
  return op.operation matches .constant .. | .notice ..

def check? (r : Routine) (doc : Json) (source : String) : Option (Batch r doc source) := do
  guard ((r.body.sql?.isSome || booleanBody r) && (doc.getObjVal? "routineNamedCall").toOption == some (toJson source))
  let .query q ← (Advanced.parse source).toOption | none
  let .select s := q.body | none
  if size : 2 ≤ s.items.length ∧ s.items.length ≤ 1664 then
    if plain : ((Advanced.parse source).toOption == some (.query {body := .select {items := s.items}})) = true then
      let original ← (PostgresGrammar.parse source).toOption
      if raw : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none then
        let slots ← bindings? r doc s.items
        match assessed : assess slots.val with
        | some d =>
          guard (d.all fun e => e.code.startsWith "postgresql." ||
            (repeated? slots.val).any (fun result => result.val == e))
          return ⟨original,raw,s.items,plain,size,slots.val,slots.property,d,assessed⟩
        | none => none
  none

def Binding.fields : Binding m → List (String × Json)
  | .missing w => [("namedCall",w.report)]
  | .failed _ e .. | .conversion _ e .. => ("namedCall",e.decision.report) :: e.fields
  | .ready _ e _ target action _ => [("namedCall",e.decision.report),("selectedCall",target.report),
      ("strictSkip",toJson (action != .enterBody))] ++ e.fields
  | .scalar _ e _ target action _ => [("namedCall",e.decision.report),("selectedCall",target.report),
      ("strictSkip",toJson (action != .enterBody))] ++ e.fields

def Batch.report (b : Batch r doc source) : Json :=
  Json.mkObj [("stage",toJson (if (b.slots.findSome? Slot.issue).isSome then "arguments" else "bodies")),
    ("targets",toJson (b.slots.map fun s => Json.mkObj (s.selection.fields ++ s.binding.fields)))]

def Batch.conditions (b : Batch r doc source) : List String :=
  let rules := if PositionalArguments.variadic r then NamedArguments.variadicConditions
    else NamedArguments.conditions
  let extra := if r.body.sql?.isSome then
    ["Each SQL target is checked independently. Row counts, result values, privileges and execution failures remain external."]
    else ["Each PL/pgSQL target uses the installed Boolean function at its own concrete input type. Strict inputs bypass the body on NULL. Ordinary element output, notices, privileges and execution effects are external. Creation requires an independent judgment."]
  (b.slots.head?.map fun s => s.selection.conditions).getD [] ++ rules ++ extra

end SQLean.RoutineContract.TargetList
