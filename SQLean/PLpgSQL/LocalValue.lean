import Lean.Data.Json
import SQLean.RoutineContract.Spec

/-! First-use semantics of closed PL/pgSQL blocks over integer locals.
A declaration may refer to an earlier initialized local. Nullability
alone does not decide whether such a reference supplies NULL. -/
namespace SQLean.PLpgSQL.LocalValue
open Advanced SelectContract

structure Cell where
  value : Option Nat
  constant : Bool
  required : Bool

abbrev State := List (Name × Cell)

private def localName (n : Name) : Bool :=
  localNameValid n && !["found","sqlstate","sqlerrm"].contains n

def read? (env : State) : Advanced.Expr → Option (Option Nat)
  | .literal (.int n) => if n ≤ 2147483647 then some (some n) else none
  | .null => some none
  | .column none name none => (env.lookup name).map Cell.value
  | _ => none

def enter? (env : State) (d : PLLocalDecl) : Option State := do
  guard (d.type == ⟨.int,[]⟩ && localName d.name && (env.lookup d.name).isNone)
  let value ← read? env (d.initializer.getD .null)
  guard (!d.notNull || value.isSome)
  return (d.name,⟨value,d.constant,d.notNull⟩) :: env

inductive Initialized : State → List PLDeclaration → State → Prop where
  | done : Initialized env [] env
  | decl (bound : enter? env d = some more) (rest : Initialized more ds final) :
      Initialized env (.scalar d :: ds) final

def initialize? (env : State) : (ds : List PLDeclaration) → Option { st // Initialized env ds st }
  | [] => some ⟨env,.done⟩
  | .scalar d :: rest => do
    match h : enter? env d with
    | none => none
    | some next =>
      let more ← initialize? next rest
      return ⟨more.val,.decl h more.property⟩
  | _ => none

inductive Outcome where
  | copied | noRows | assignment | step
  deriving Repr, DecidableEq

def Outcome.reason : Outcome → String
  | .copied => "plpgsql_nullable_value"
  | .noRows => "plpgsql_into_no_rows"
  | .assignment | .step => "plpgsql_assignment_cast"

def Outcome.rule : Outcome → String
  | .copied => "initialized-local"
  | .noRows => "empty-into"
  | .assignment => "assignment-input"
  | .step => "loop-step-input"

def Outcome.diagnostic : Outcome → Option Diagnostic
  | .copied => none
  | .noRows => some ⟨"postgresql.22004","Non-strict INTO assigns NULL on zero rows to a NOT NULL local"⟩
  | .assignment | .step => some ⟨"postgresql.22P02","Boolean output is invalid integer input"⟩

/-- PL/pgSQL falls back to the source output function and target input
function when the stock assignment cast is absent. This is a later error
than the SQL-language result check. -/
def BadIntegerInput (b : Bool) : Prop :=
  RoutineContract.sqlResultAssignable .bool .int32 = false ∧
  LiteralInput.classify .int32 (if b then "t" else "f") = .refused "22P02"

private def badBoolean? (b : Bool) : Option (PLift (BadIntegerInput b)) :=
  if h : LiteralInput.classify .int32 (if b then "t" else "f") = .refused "22P02" then
    some ⟨⟨by decide,h⟩⟩
  else none

/-- The local, source-free SELECT has zero rows if its closed predicate
is false. Unresolved values never justify an empty-row conclusion. -/
def excludesRow (env : State) : Advanced.Expr → Bool
  | .literal (.bool value) => !value
  | .binary .eq x y =>
    match read? env x, read? env y with
    | some (some a), some (some b) => a != b
    | _,_ => false
  | _ => false

inductive Action (env : State) : PLProgram → Outcome → Prop where
  | copy (left : read? env a = some (some n)) (right : read? env b = some (some n)) :
      Action env (.assertion (.binary .eq a b) none .done) .copied
  | zero (dest : env.lookup name = some cell) (write : cell.constant = false)
      (required : cell.required = true) (valid : n ≤ 2147483647) (empty : excludesRow env p = true) :
      Action env (.selectInto [.literal (.int n)] false [name] (some p) .done) .noRows
  | store (dest : env.lookup name = some cell) (write : cell.constant = false)
      (input : BadIntegerInput b) : Action env (.assign name (.literal (.bool b)) .done) .assignment

inductive Evaluates : PLProgram → Outcome → Prop where
  | block (declared : Initialized [] ds env) (action : Action env p result) :
      Evaluates (.declared ds p .done) result
  | loopStep (index : localName i = true) (first : lo ≤ 2147483647) (last : hi ≤ 2147483647)
      (input : BadIntegerInput b) :
      Evaluates (.forRange none i reverse (.literal (.int lo)) (.literal (.int hi))
        (some (.literal (.bool b))) (.skip .done) .done) .step

private def action? (env : State) : (p : PLProgram) → Option { result // Action env p result }
  | .assertion (.binary .eq x y) none .done => do
    match hx : read? env x with
    | some (some n) =>
      if hy : read? env y = some (some n) then return ⟨.copied,.copy hx hy⟩
      else none
    | _ => none
  | .selectInto [.literal (.int n)] false [name] (some pred) .done => do
    match h : env.lookup name with
    | some cell =>
      if ok : cell.constant = false ∧ cell.required = true ∧ n ≤ 2147483647 ∧ excludesRow env pred = true then
        return ⟨.noRows,.zero h ok.1 ok.2.1 ok.2.2.1 ok.2.2.2⟩
      else none
    | none => none
  | .assign name (.literal (.bool b)) .done => do
    match h : env.lookup name with
    | some cell =>
      if write : cell.constant = false then return ⟨.assignment,.store h write (← badBoolean? b).down⟩
      else none
    | none => none
  | _ => none

def check? : (p : PLProgram) → Option { result // Evaluates p result }
  | .declared ds p .done => do
    let st ← initialize? [] ds
    let act ← action? st.val p
    return ⟨act.val,.block st.property act.property⟩
  | .forRange none name _ (.literal (.int lo)) (.literal (.int hi))
        (some (.literal (.bool b))) (.skip .done) .done => do
    if ok : localName name = true ∧ lo ≤ 2147483647 ∧ hi ≤ 2147483647 then
      return ⟨.step,.loopStep ok.1 ok.2.1 ok.2.2 (← badBoolean? b).down⟩
    else none
  | _ => none

def tablesOnly (source : String) : Bool := Id.run do
  let .ok doc := Lean.Json.parse source | return false
  let .ok tables := doc.getObjVal? "tables" | return false
  return tables.getArr?.isOk &&
    (doc == Lean.Json.mkObj [("tables",tables)] ||
     doc == Lean.Json.mkObj [("tables",tables),("rawModeVariables",Lean.Json.arr #[])])

/-- Function registration does not evaluate the initializer, the return
assignment or the subscript. This judgment starts at a selected call. -/
inductive FailureSite where
  | arrayDefault | booleanReturn | arrayIndex
  deriving Repr

def FailureSite.rule : FailureSite → String
  | .arrayDefault => "array-initializer"
  | .booleanReturn => "boolean-return"
  | .arrayIndex => "array-subscript"

def FailureSite.reason : FailureSite → String
  | .arrayDefault | .booleanReturn => "plpgsql_assignment_cast"
  | .arrayIndex => "plpgsql_subscript_bound"

def FailureSite.diagnostic : FailureSite → Diagnostic
  | .arrayDefault => ⟨"postgresql.22P02","Malformed text array initializer"⟩
  | .booleanReturn => ⟨"postgresql.22P02","The integer return value has no Boolean input spelling"⟩
  | .arrayIndex => ⟨"postgresql.42804","A Boolean array subscript cannot be coerced to integer"⟩

private def intConstant : Advanced.Expr → Bool
  | .literal (.int n) => n ≤ 2147483647
  | _ => false

inductive FirstUse : Advanced.TypeName → PLProgram → FailureSite → Prop where
  | initial (name : localName n = true) (input : LiteralInput.classify (.array .text) raw = .refused "22P02")
      (bound : v ≤ 2147483647) :
      FirstUse .int (.declared [.scalar ⟨n,⟨.array .text,[]⟩,false,false,some (.literal (.text raw))⟩]
        (.returnValue (.literal (.int v)) .done) .done) .arrayDefault
  | returned (bound : v ≤ 2147483647)
      (noCast : RoutineContract.sqlResultAssignable .int32 .bool = false)
      (input : LiteralInput.classify .bool (toString v) = .refused "22P02") :
      FirstUse .bool (.returnValue (.literal (.int v)) .done) .booleanReturn
  | index (name : localName n = true) (elements : values.isEmpty = false ∧ values.all intConstant = true)
      (rhs : v ≤ 2147483647) (noCast : subscriptBoundSignature (.known ⟨.bool,false⟩) = false) :
      FirstUse (.array .int) (.declared [.scalar ⟨n,⟨.array .int,[]⟩,false,false,some (.array values)⟩]
        (.assignSubscript n none [.index (.literal (.bool b))] (.literal (.int v))
          (.returnValue (.column none n none) .done)) .done) .arrayIndex

private def firstUse? : (t : Advanced.TypeName) → (p : PLProgram) → Option { site // FirstUse t p site }
  | .int,.declared [.scalar ⟨n,⟨.array .text,[]⟩,false,false,some (.literal (.text raw))⟩]
        (.returnValue (.literal (.int v)) .done) .done => do
    if h : localName n = true ∧ LiteralInput.classify (.array .text) raw = .refused "22P02" ∧
        v ≤ 2147483647 then
      return ⟨.arrayDefault,.initial h.1 h.2.1 h.2.2⟩
    else none
  | .bool,.returnValue (.literal (.int v)) .done => do
    if h : v ≤ 2147483647 ∧ LiteralInput.classify .bool (toString v) = .refused "22P02" then
      return ⟨.booleanReturn,.returned h.1 (by decide) h.2⟩
    else none
  | .array .int,.declared [.scalar ⟨n,⟨.array .int,[]⟩,false,false,some (.array values)⟩]
        (.assignSubscript dest none [.index (.literal (.bool _))] (.literal (.int v))
          (.returnValue (.column none result none) .done)) .done => do
    if h : localName n = true ∧ (values.isEmpty = false ∧ values.all intConstant = true) ∧
        v ≤ 2147483647 ∧ dest = n ∧ result = n then
      return ⟨.arrayIndex,by
        rw [h.2.2.2.1,h.2.2.2.2]
        exact .index h.1 h.2.1 h.2.2.1 (by decide)⟩
    else none
  | _,_ => none

structure FirstFailure (r : Routine) where
  header : RoutineContract.headerSupported r = true
  closed : r.arguments = [] ∧ r.properties = [] ∧ r.defaults = [] ∧ r.schema.all (· == "public") = true
  target : Advanced.TypeName
  scalar : r.result = .scalar ⟨target,[]⟩
  program : PLProgram
  pl : r.body = .plpgsql program
  site : FailureSite
  failed : FirstUse target program site

def firstFailure? (r : Routine) : Option (FirstFailure r) := do
  if ok : RoutineContract.headerSupported r = true ∧ r.arguments = [] ∧ r.properties = [] ∧
      r.defaults = [] ∧ r.schema.all (· == "public") = true then
    match scalar : r.result with
    | .scalar ⟨t,[]⟩ =>
      match body : r.body with
      | .plpgsql p =>
        let reason ← firstUse? t p
        return ⟨ok.1,ok.2,t,scalar,p,body,reason.val,reason.property⟩
      | _ => none
    | _ => none
  else none

end SQLean.PLpgSQL.LocalValue
