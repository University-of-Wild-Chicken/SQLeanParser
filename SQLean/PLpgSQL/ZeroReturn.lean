import SQLean.PLpgSQL.StandaloneInvocation
import SQLean.RoutineContract.Polymorphic

/-! With no OUT parameter, PostgreSQL introduces a local named $0 for
a polymorphic return type. The initial value of that local is NULL.
An ordinary function has positional arguments starting at one. The sole
RETURN expression reads its parameter before any local assignment. -/
namespace SQLean.PLpgSQL.ZeroReturn
open Advanced RoutineContract
open Lean (Json toJson)

inductive Declared where
  | integer | element | compatible
  deriving DecidableEq

def Declared.name : Declared → String
  | .integer => "integer"
  | .element => "anyelement"
  | .compatible => "anycompatible"

def Declared.type : Declared → DataType
  | .integer => ⟨.int,[]⟩
  | kind => ⟨.named none kind.name,[]⟩

def Declared.reason : Declared → String
  | .integer => "plpgsql_expression"
  | _ => "routine_polymorphic_invocation"

inductive Value where
  | absent
  | int4 (value : Option Int)
  deriving DecidableEq

/-- Entry frame at a concrete call with one int4 value. Only the
polymorphic declaration introduces a result cell before the first read. -/
def frame (kind : Declared) (actual : Int) : List (Nat × Option Int) :=
  let inputs := [(1,some actual)]
  if kind == .integer then inputs else (0,none) :: inputs

def read (kind : Declared) (actual : Int) : Value :=
  match (frame kind actual).lookup 0 with
  | none => .absent
  | some x => .int4 x

theorem ordinary (a : Int) : read .integer a = .absent := by rfl

theorem initial_null (a : Int) (h : k ≠ .integer) : read k a = .int4 none := by
  cases k with
  | integer => exact False.elim (h rfl)
  | element | compatible => rfl

private def signature (r : Routine) : Option Declared := do
  let [a] := r.arguments | none
  guard (a.mode == .input && a.name.all (fun n => exactIdentifier n && !n.startsWith "$" && n != "found") &&
    r.schema.all (· == "public") && r.result == .scalar a.type && !r.replace &&
    r.properties.isEmpty && r.typeColumns.isEmpty && r.defaults.isEmpty && r.writtenTypes.isEmpty)
  [Declared.integer,.element,.compatible].find? (fun k => a.type == k.type)

private def int4Signature (r : Routine) : Bool :=
  match r.arguments,r.result with
  | [arg],.scalar ret => routineType arg.type == some .int32 && routineType ret == some .int32
  | _,_ => false

structure Certificate (source : String) (r : Routine) (reason : String) where
  installed : Routine
  registration : StandaloneInvocation.Installation source installed
  same : (installed == r) = true
  body : r.body = .plpgsql (.returnValue (.parameter (.numbered 0)) .done)
  kind : Declared
  declared : signature r = some kind
  prior : reason = kind.reason
  selected : Routine
  invocation : invocationRoutine r (some [.int32]) (arrayPolymorphic r) = .ok selected
  concrete : int4Signature selected = true

def check? (source : String) (r : Routine) (reason : String) : Option (Certificate source r reason) := do
  guard (["plpgsql_expression","routine_polymorphic_invocation"].contains reason)
  match body : r.body with
  | .plpgsql (.returnValue (.parameter (.numbered 0)) .done) =>
    let ⟨kind,declared⟩ ← (signature r).attach
    if prior : reason = kind.reason then
      let ⟨installed,registration⟩ ← StandaloneInvocation.install? source
      if same : installed == r then
        match invocation : invocationRoutine r (some [.int32]) (arrayPolymorphic r) with
        | .ok concrete =>
          if h : int4Signature concrete = true then
            return ⟨installed,registration,same,body,kind,declared,prior,concrete,invocation,h⟩
        | _ => none
    none
  | _ => none

def Certificate.issue (c : Certificate source r reason) : Option SelectContract.Diagnostic :=
  match read c.kind 2 with
  | .absent => some ⟨"postgresql.42P02","The first RETURN has no parameter $0"⟩
  | .int4 _ => none

def Certificate.conditions (_ : Certificate source r reason) := [
  "Invoke this installed public PL/pgSQL function with the integer argument 2 on PostgreSQL 16.15 with stock types, validator and search path.",
  "The sole RETURN is reached without intervening assignments. Only a polymorphic scalar result introduces a $0 variable. Its initial value is NULL."]

def Certificate.report (c : Certificate source r reason) : Json :=
  let (rule,code,isNull) := match read c.kind 2 with
    | .absent => ("undefined-parameter",toJson "42P02",Json.null)
    | .int4 v => ("polymorphic-result",Json.null,toJson v.isNone)
  Json.mkObj [("rule",toJson rule),("declaredType",toJson c.kind.name),
    ("argumentTypes",toJson ["integer"]),("arguments",toJson [2]),("parameter",toJson 0),
    ("sqlstate",code),("resultIsNull",isNull)]

end SQLean.PLpgSQL.ZeroReturn
