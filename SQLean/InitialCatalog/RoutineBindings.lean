import SQLean.PostgresScript
import SQLean.RoutineContract.InformationSQL
import SQLean.RoutineContract.PolymorphicFamily

/-! The registered SQL definition is independent of each call. Generate a
complete, explicit domain of input types before attempting any substitution.
A refusal must have a specific incompatible output, not an absent proof. -/
namespace SQLean.InitialCatalog.RoutineBindings
open Advanced RoutineContract SelectContract PostgresScript
open Lean (Json toJson)

structure Member where
  input : String
  state : Option String
  recordField : Option String := none

def Member.json (m : Member) := Json.mkObj [
  ("input",toJson m.input),("sqlstate",toJson (m.state.getD "00000")),("recordField",toJson m.recordField)]

def scalarDomain := InformationSQL.domain

def ranges := stockRanges.map fun pair =>
  (typeNameLabel (ScalarType.catalogAtom pair.1).dataType.name, ScalarType.catalogAtom pair.1)

private def queryExpr (arg : WithBody) : Option Advanced.Expr := do
  let .query ⟨.select ⟨[.expression e none],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := arg | none
  return e

private def specializes (r : Routine) (input : ScalarType) : Option ScalarType := do
  let concrete ← (invocationRoutine r (some [input]) (arrayPolymorphic r)).toOption
  let .scalar ty := concrete.result | none
  guard ((inputArgs concrete).mapM (fun a => routineType a.type) == some [input])
  routineType ty

/-- A stock range endpoint is a scalar. Neither the range nor its matching
array has an assignment cast from that subtype. -/
private def endpoint? (r : Routine) (v : String × ScalarType) : Option Member := do
  let [arg] := r.arguments | none
  guard (arg.mode == .input)
  let .quoted [q] := r.body | none
  let .call path [.parameter (.numbered 1)] ← queryExpr q | none
  guard ([["lower"],["upper"],["pg_catalog","lower"],["pg_catalog","upper"]].contains path)
  let subtype ← v.2.rangeSubtype?
  let result ← specializes r v.2
  guard ((result == v.2 || result == subtype.asArray) && result != subtype)
  return ⟨v.1,some "42P13",none⟩

private def sequence? (r : Routine) (v : String × ScalarType) : Option Member := do
  let .quoted [q,t] := r.body | none
  let .parameter (.numbered 1) ← queryExpr q | none
  let .literal (.bool _) ← queryExpr t | none
  guard (r.arguments.length == 1 && (← specializes r v.2) == v.2)
  let code := if v.2 == .bool || v.2 == .text then none else some "42P13"
  return ⟨v.1,code,none⟩

/-- The caller fixes the record descriptor before checking the body. -/
def recordCaller (t : ScalarType) : PLpgSQL.Caller :=
  {routineInvocationTypes := some [t], expectedRecord := some [⟨"x",⟨t,true⟩,t.defaultCollation⟩]}

private def record? (r : Routine) (v : String × ScalarType) : Option Member := do
  let .ok _ := RoutineContract.check .basicV37 [] r 1024 (recordCaller v.2) | none
  guard (anonymousSqlRecord r && (r.result matches .scalar _) && r.arguments.length == 1)
  let .quoted [q] := r.body | none
  let .parameter (.numbered 1) ← queryExpr q | none
  return ⟨v.1,none,some v.1⟩

theorem record_accepted {r v m} (h : record? r v = some m) :
    RoutineContract.Certificate .basicV37 [] r (recordCaller v.2) := by
  cases e : RoutineContract.check .basicV37 [] r 1024 (recordCaller v.2) with
  | ok cert => exact cert.down
  | error f =>
    simp [record?,e] at h

structure Family (r : Routine) where
  label : String
  domain : List (String × ScalarType)
  step : Routine → (String × ScalarType) → Option Member
  answers : List Member
  complete : domain.mapM (step r) = some answers
  nonempty : answers ≠ []

private def family? (r : Routine) (label : String) (vs : List (String × ScalarType))
    (f : Routine → (String × ScalarType) → Option Member) : Option (Family r) := do
  let ⟨rows,h⟩ ← (vs.mapM (f r)).attach
  if ok : rows = [] then none else return ⟨label,vs,f,rows,h,ok⟩

theorem Family.cardinality {r} (c : Family r) : c.answers.length = c.domain.length := by
  have go {vs : List (String × ScalarType)} {ms : List Member}
      (h : vs.mapM (c.step r) = some ms) : ms.length = vs.length := by
    induction vs generalizing ms with
    | nil => simp at h; simp [← h]
    | cons head tail ih =>
      cases hx : c.step r head <;> cases ht : tail.mapM (c.step r) <;>
        simp [List.mapM_cons,hx,ht] at h
      subst ms
      simp [ih ht]
  exact go c.complete

structure Result where
  rule : String
  state : Option String
  facts : Json

def check? (r : Routine) : Option Result := do
  guard (r.properties.isEmpty && r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    r.arguments.all (fun a => a.mode != .variadic) && rawPolymorphicBody r)
  let proof := family? r "range-endpoint" ranges endpoint? <|>
    family? r "final-boolean" scalarDomain sequence? <|>
    family? r "record-projection" scalarDomain record?
  if let some c := proof then
    let code := if c.answers.all (·.state == some "42P13") then some "42P13" else none
    return ⟨c.label,code,Json.mkObj [("bindings",toJson (c.answers.map Member.json))]⟩
  let part ← PolymorphicFamily.partition? r
  guard (part.decisions.outcomes.all (·.2.isNone))
  return ⟨"stock-bindings",none,part.report⟩

def conditions := [
  "Analyze the stored SQL with exactly the listed stock argument types. For anonymous record the caller supplies the displayed descriptor. A scalar recordField denotes a single column x of that type. The final SELECT supplies the result.",
  "A successful family has at least one admissible binding. Each row reports its own first SQLSTATE. Only the displayed input vectors and record descriptors are covered, with no claim about values or unlisted invocations."]

end SQLean.InitialCatalog.RoutineBindings
