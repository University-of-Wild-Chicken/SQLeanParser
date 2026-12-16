import SQLean.PostgresScript.PLDefinition
import SQLean.WrittenDomainContract.Json

/-! Binding evidence for a registered PL/pgSQL declaration. Type OIDs
come from its catalog-aware registration. A shadowing domain is distinct
from the built-in type with the same unqualified spelling. -/
namespace SQLean.LanguageRoutineContract.PLBindings
open Advanced PostgresScript.PLDefinition

/-- The binder may fail during ordered type lookup, or later when the
compiler adds positional aliases. A failed binding is not an invocation. -/
inductive Failure (s : State) (d : RoutineDeclaration) : String → Prop where
  | signature (failed : LanguageRoutineContract.signature s d = .error (.sql code)) :
      Failure s d code
  | aliases (bound : compileContext (some s) d = some ctx)
      (duplicate : ¬ (argumentAliases d).Nodup) : Failure s d "42P13"

structure Rejection (s : State) (d : RoutineDeclaration) where
  code : String
  failed : Failure s d code

theorem Failure.cause {s d code} (failed : Failure s d code) :
    LanguageRoutineContract.signature s d = .error (.sql code) ∨ (code = "42P13" ∧ ¬ (argumentAliases d).Nodup) := by
  cases failed with
  | signature evidence => exact .inl evidence
  | aliases _ conflict => exact .inr ⟨rfl,conflict⟩

def reject? (s : State) (d : RoutineDeclaration) : Option (Rejection s d) := do
  guard (legal s && d.languages == ["plpgsql"] && s.checkFunctionBodies &&
    d.properties.isEmpty && d.typeColumns.isEmpty && d.defaults.isEmpty)
  match evidence : signature s d with
  | .error (.sql code) => return ⟨code,.signature evidence⟩
  | .ok _ =>
    match bound : compileContext (some s) d with
    | some _ =>
      if distinct : (argumentAliases d).Nodup then none
      else return ⟨"42P13",.aliases bound distinct⟩
    | none => none
  | .error (.outside _) => none

/-- A PL scalar identity has no source conversion. The compiler checks
the return form. The parameter and the declared result must be the very
same ordinary type, regardless of written modifiers. FOUND hides an
argument of that name, but it cannot hide the positional parameter. -/
def directInput (r : Routine) : Bool := Id.run do
  let [arg] := r.arguments | return false
  let .plpgsql (.returnValue value .done) := r.body | return false
  unless arg.mode == .input && (r.result matches .scalar _) && r.properties.isEmpty &&
      r.defaults.isEmpty && r.typeColumns.isEmpty do return false
  return match value with
    | .column none name none => arg.name == some name && name != "found"
    | .parameter (.numbered 1) => true
    | _ => false

structure Direct (source : String) (s : State) (r : Routine) where
  registration : RegisteredPL source r (some s)
  checked : s.checkFunctionBodies = true
  read : directInput r = true
  same : registration.registration.certificate.row.args = [registration.registration.certificate.row.result]
  ordinary : s.types.any (fun t => t.oid == registration.registration.certificate.row.result &&
    t.ordinary && t.composite == some false) = true

/-- An OID has a shadowed spelling if the effective search path first
finds it in a non-system schema while pg_catalog also has that name. -/
def Direct.shadowsBuiltin (c : Direct source s r) : Bool := Id.run do
  unless s.closedTypes do return false
  let oid := c.registration.registration.certificate.row.result
  let some resolved := s.types.find? (·.oid == oid) | return false
  let visible := s.searchPath.findSome? fun ns =>
    s.types.find? fun t => t.schema == ns && t.name == resolved.name
  return resolved.schema != "pg_catalog" && visible.any (·.oid == oid) &&
    s.types.any (fun t => t.schema == "pg_catalog" && t.name == resolved.name && t.oid != oid)

def direct? (source : String) (s : State) (r : Routine)
    (parsed : Advanced.parse source = .ok (.routine r)) : Option (Direct source s r) := do
  if h : directInput r then
    if check : s.checkFunctionBodies then
      let registered ← (registerPL source r s [] 1024 parsed).toOption
      let row := registered.registration.certificate.row
      if same : row.args = [row.result] then
        if ordinary : s.types.any (fun t => t.oid == row.result && t.ordinary && t.composite == some false) then
          return ⟨registered,check,h,same,ordinary⟩
  none

/-- The spelling RETURNS void is a GenericType lookup. A domain over
int4 can accept a bounded int4 literal without an additional cast or
CHECK expression. The ordinary type flag alone cannot establish this. -/
def domainAssignment (s : State) (target : TypeBinding) (r : Routine)
    (registry : WrittenDomainContract.State) : Bool := Id.run do
  let .plpgsql (.returnValue (.literal (.int n)) .done) := r.body | return false
  unless n ≥ 0 && n ≤ 2147483647 && WrittenDomainContract.legal registry &&
      registry.actor == s.actor && registry.searchPath == s.searchPath && registry.stockScalars &&
      registry.superuser == s.superuser && registry.temporarySchema == s.temporarySchema &&
      s.types.any (fun t => t.schema == "pg_catalog" && t.name == "int4" && t.oid == 23) do return false
  let id : WrittenDomainContract.TypeId := ⟨target.schema,target.name⟩
  let base : WrittenDomainContract.TypeId := ⟨"pg_catalog","int4"⟩
  return registry.types.any (fun t => t.id == id && t.kind == "d" && t.usable) &&
    registry.types.any (fun t => t.id == base && t.kind == "b" && t.usable) &&
    registry.domains.any (fun d => d.id == id && d.base == base && d.modifier == -1 &&
      d.dimensions == 0 && d.collation.isNone && d.constraints.isEmpty && d.expressionChecks.isEmpty)

structure Shadow (source : String) (s : State) (r : Routine) where
  registration : RegisteredPL source r (some s)
  checked : s.checkFunctionBodies = true
  spelling : r.result = .voidFunction
  target : TypeBinding
  lookup : s.types.find? (·.oid == registration.registration.certificate.row.result) = some target
  ordinary : target.oid ≠ 2278 ∧ target.name = "void" ∧ target.ordinary = true

def shadow? (source : String) (s : State) (r : Routine)
    (parsed : Advanced.parse source = .ok (.routine r)) : Option (Shadow source s r) := do
  guard (r.properties.isEmpty && r.arguments.isEmpty && r.typeColumns.isEmpty &&
    (r.body matches .plpgsql (.returnValue (.literal (.int _)) .done)))
  match spelling : r.result with
  | .voidFunction =>
    if check : s.checkFunctionBodies then
      let registered ← (registerPL source r s [] 1024 parsed).toOption
      let row := registered.registration.certificate.row
      match lookup : s.types.find? (·.oid == row.result) with
      | some t =>
        if ordinary : t.oid ≠ 2278 ∧ t.name = "void" ∧ t.ordinary = true then
          return ⟨registered,check,spelling,t,lookup,ordinary⟩
        else none
      | none => none
    else none
  | _ => none

structure Domain (source : String) (s : State) (r : Routine) (schema : String) where
  shadow : Shadow source s r
  registry : WrittenDomainContract.State
  decoded : WrittenDomainContract.decode schema = .ok (some registry)
  accepted : domainAssignment s shadow.target r registry = true

def assignment? (c : Shadow source s r) (schema : String) : Option (Domain source s r schema) := do
  match decoded : WrittenDomainContract.decode schema with
  | .ok (some registry) =>
    if fits : domainAssignment s c.target r registry then return ⟨c,registry,decoded,fits⟩
    none
  | _ => none

def details (oid : Nat) (rule : String) : List (String × Lean.Json) :=
  [("bindingRule",Lean.toJson rule),("resultOid",Lean.toJson oid)]

def conditions := ["The supplied language, type and domain catalogs describe the same PostgreSQL 16.15 session. The selected input and result OIDs are stable. Values and invocation privileges are external."]

end SQLean.LanguageRoutineContract.PLBindings
