import SQLean.PLpgSQL.DiagnosticTarget
import SQLean.PLpgSQL.InlineTypes
import SQLean.PLpgSQL.ScalarCalls
import SQLean.PLpgSQL.DomainCalls
import SQLean.PLpgSQL.CompositeArithmetic

/-! Invocations at an explicitly supplied public domain. A missing type
during bootstrap registration is independent of a call made after
installation. No descriptor or argument is inferred from the type name. -/
namespace SQLean.PLpgSQL.NominalInvocation
open Advanced
open Lean (Json toJson)

def conditions : List String := [
  "PostgreSQL 16.15, UTF8, stock PL/pgSQL and built-in casts, operators and deterministic text comparison. No shadowing, extra hooks or default expressions.",
  "The supplied public domain and its constraints are complete. Routine calls refer to this installed definition with evaluated arguments that already satisfy their declared domains. The invocation does not establish creation in a fresh database.",
  "On entry ROW_COUNT starts at zero before the first SQL statement. A DO block executes with the supplied local type visible. No implicit call arguments are supplied."]

inductive Outcome where
  | returned (value : Json)
  | failed (stage sqlstate : String)

structure Result where
  target : Name
  base : Nat
  operation : String
  outcome : Outcome
  facts : List (String × Json) := []

def Result.issue (r : Result) : Option SelectContract.Diagnostic :=
  match r.outcome with
  | .returned _ => none
  | .failed stage code =>
    some ⟨"postgresql." ++ code,"The supplied domain invocation fails during " ++ stage⟩

def Result.json (r : Result) : Json :=
  let fields := match r.outcome with
    | .returned v => [("sqlstate",toJson "00000"),("result",v)]
    | .failed stage code => [("sqlstate",toJson code),("failureStage",toJson stage)]
  Json.mkObj ([("type",toJson r.target),("baseOid",toJson r.base),
    ("operation",toJson r.operation)] ++ fields ++ r.facts)

private structure Input where
  binding : Json
  arguments : List Json

/-- The domain is part of the call site. Do not override an explicit
catalog, another binding kind, a null mask or omitted arguments. -/
private def input? (schema : String) (routine : Bool) : Option Input := do
  let doc ← (Json.parse schema).toOption
  let obj ← doc.getObj?.toOption
  guard (obj.get? "tables" == some (.arr #[]) && obj.toList.all fun (k,_) =>
    ["tables","plpgsqlLocalBinding"].contains k ||
      (routine && ["routineInvocationArguments","routineInvocationNulls"].contains k))
  let binding ← obj.get? "plpgsqlLocalBinding"
  if !routine then return ⟨binding,[]⟩
  let args := (← (doc.getObjVal? "routineInvocationArguments" >>= Json.getArr?).toOption).toList
  if let some flags := obj.get? "routineInvocationNulls" then
    guard (flags == toJson (args.map (· == .null)))
  return ⟨binding,args⟩

private def available (t : Name) : Bool :=
  TableNamespace.idOK t && t.utf8ByteSize < 63 && !t.startsWith "_" &&
    InitialCatalog.hasType? none t == some false

private def small (t : Name) (binding : Json) : Bool :=
  available t && binding == Json.mkObj [("schema","public"),("layers",toJson [t]),("baseOid",toJson 21),
    ("typmod",toJson (-1 : Int)),("notNull",toJson false),("checks",.arr #[]),("default",.null)]

private def integer? (layer : DomainLayers.Layer .integer) (v : Json) :
    Option (Option Int) := do
  let n ← ScalarCalls.int4? v
  guard (DomainChecks.check layer.notNull layer.tests n).isNone
  return n

private def text? (layer : DomainLayers.Layer .text) (v : Json) : Option (Option String) := do
  let s ← if v == .null then some none else v.getStr?.toOption.map some
  guard (s.all (fun x => !x.contains '\u0000' && x.utf8ByteSize ≤ 1048576) &&
    (DomainChecks.check layer.notNull layer.tests s).isNone)
  return s

/-- Assignment checks are distinct from the checks on a supplied
argument. A domain may admit the argument but refuse the initial row
count when GET DIAGNOSTICS writes it back into the variable. -/
def diagnostic (layer : DomainLayers.Layer .integer) : Outcome :=
  match DomainChecks.check layer.notNull layer.tests (some 0) with
  | some state => .failed "get-diagnostics" state
  | none => .returned .null

theorem diagnostic_ok (layer : DomainLayers.Layer .integer) :
    diagnostic layer = .returned .null ↔ layer.permits (some 0) := by
  unfold diagnostic DomainLayers.Layer.permits
  erw [← DomainChecks.check_iff layer.notNull layer.tests (some 0)]
  cases DomainChecks.check layer.notNull layer.tests (some 0) <;> simp

private def diagnostic? (source : String) (r : Routine) (i : Input) : Option Result := do
  let [arg] := i.arguments | none
  let ⟨parsed,cert⟩ ← DiagnosticTarget.certify? source
  let t := cert.header.plan.target
  guard (parsed == r && available t && !cert.shadowed)
  let layer ← DomainLayers.compile? t .integer i.binding
  let _ ← integer? layer arg
  return ⟨t,23,"row-count",diagnostic layer,
    [("variable",toJson cert.name),("rowCount",toJson 0)]⟩

private def scalar? (r : Routine) (i : Input) : Option Result := do
  let plan ← ScalarCalls.project? r
  let t := plan.target
  guard (available t)
  match plan with
  | .equality p =>
    let [x,y] := i.arguments | none
    let layer ← DomainLayers.compile? t .integer i.binding
    let a ← integer? layer x
    let b ← integer? layer y
    let result := p.plan.eq a b
    return ⟨t,23,"integer-equality",.returned (toJson result),
      [("bothNull",toJson p.plan.bothNull),("fallback",toJson p.plan.fallback)]⟩
  | .label _ suffix _ _ =>
    let [arg] := i.arguments | none
    let layer ← DomainLayers.compile? t .text i.binding
    let x ← text? layer arg
    guard (!suffix.contains '\u0000' && suffix.utf8ByteSize ≤ 1048576)
    return ⟨t,25,"text-suffix",.returned (toJson (ScalarCalls.suffixValue suffix x)),[("suffix",toJson suffix)]⟩
  | _ => none

open CompositeArithmetic

/-- The smallint input is promoted before subtraction. Both the local
assignment and the return conversion narrow independently. -/
theorem subtraction_type :
    (SelectContract.exactOperatorCatalog "-").filter (·.inputs == [.smallInt,.int32]) =
      [⟨[.smallInt,.int32],.int32⟩] := by rfl

def subtract (x : Option Int) (amount : Nat) : Except String (Option Int) :=
  convert .i4 (x.map (· - Int.ofNat amount)) >>= convert .i2

theorem subtract_exact (x : Option Int) (n : Nat) :
    subtract x n = convert .i2 (x.map (· - Int.ofNat n)) := by
  simpa [increment,subtract,promote,Int.sub_eq_add_neg] using increment_exact .i2 x (-(Int.ofNat n))

def narrow (init x : Option Int) (a b : Nat) : Outcome :=
  match convert .i2 init with
  | .error code => .failed "initialization" code
  | .ok _ => match subtract x a with
    | .error code => .failed "assignment" code
    | .ok y => match subtract y b with
      | .error code => .failed "return" code
      | .ok z => .returned (toJson z)

private def narrow? (r : Routine) (i : Input) : Option Result := do
  let .positive p ← DomainCalls.project? r | none
  let [v] := i.arguments | none
  let x ← ScalarCalls.int4? v
  guard (small p.target i.binding && x.all Width.i2.fits)
  let (init,some (a,b)) ← DomainCalls.positiveValues? p | none
  return ⟨p.target,21,"smallint-decrement",narrow init x a b,
    [("initial",toJson init),("subtract",toJson [a,b])]⟩

def check? (source : String) (r : Routine) (schema reason : String) : Option Result := do
  guard (reason == "routine_signature" && r.schema.all (· == "public") &&
    RoutineContract.headerSupportedWith r (fun _ => true) && !r.replace &&
    r.defaults.isEmpty && r.writtenTypes.isEmpty && r.typeColumns.isEmpty &&
    (r.properties.isEmpty || r.properties == [.volatility "immutable"]))
  let i ← input? schema true
  guard (i.arguments.length == r.arguments.length)
  let .ok (.routine parsed) := Advanced.parse source | none
  guard (r == parsed)
  if let some call := scalar? r i then return call
  if let some call := narrow? r i then return call
  diagnostic? source r i

/-- Compile the exact stored DO block in the same visible type context
as its assignment. Only the nullable, unconstrained smallint domain is
handled here, so implicit initialization cannot itself fail. -/
def checkInline? (source : String) (block : PLProgram) (schema reason : String) : Option Result := do
  guard (reason == "plpgsql_local_type")
  let i ← input? schema false
  let cert ← LocalEntry.inline? block
  let t := cert.body.target
  guard (small t i.binding)
  let .positive false [x] := cert.body.plan | none
  let stored ← Advanced.inlinePLSource? source
  let env ← InitialCatalog.initialRoutineState []
  let extra : LanguageRoutineContract.TypeBinding := ⟨32768,"public",t,true,true,some 32769,some false⟩
  let state := some {env with types := env.types ++ [extra]}
  let _ ← (LanguageRoutineContract.checkPLAccess state).toOption
  let _ ← (PostgresScript.PLDefinition.checkBlock stored block
    (PostgresScript.PLDefinition.inlineContext state)).toOption
  let result := match convert .i2 (some (Int.ofNat x)) with
    | .error code => Outcome.failed "assignment" code
    | .ok _ => Outcome.returned .null
  return ⟨t,21,"smallint-local",result,[("assigned",toJson x)]⟩

end SQLean.PLpgSQL.NominalInvocation
