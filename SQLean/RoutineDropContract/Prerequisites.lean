import SQLean.CallContract.Json
import SQLean.InitialCatalog.Spec

/-!
A lighter alternative to a complete OID and dependency graph. Lookups read a
single immutable inventory, including when an earlier target repeats. No
survivor registry is constructed if a later lookup fails.
-/
namespace SQLean.RoutineDropContract.Prerequisites
open Advanced CallContract
open Lean (Json toJson)

structure Target where
  name : String
  inputs : Option (List DataType)
  deriving BEq, Repr

private def argument (a : RoutineTargetArg) : Option DataType := do
  guard (a.mode == .input || a.mode == .unspecified)
  let .named t := a.type | none
  guard (!t.setOf && !t.arrayKeyword && t.bounds.isEmpty && t.base.modifiers.isEmpty)
  guard (t.base.name matches .smallInt | .int | .bigInt | .text | .bool | .real | .doublePrecision)
  return t.base

def target (t : RoutineTarget) : Option Target := do
  let [n] := t.path | none
  guard (t.indirection.isEmpty && RoutineContract.exactIdentifier n)
  match t.arguments with
  | none => return ⟨n,none⟩
  | some args => return ⟨n,some (← args.mapM argument)⟩

def targets (cmd : RoutineRemoval) : Option (List Target) :=
  (cmd.first :: cmd.rest).mapM target

def complete (reg : Registry) : Bool :=
  reg.concrete && reg.wellFormed && reg.searchPath == ["public"] &&
    reg.definitions.all fun r => r.schema == some "public" &&
      !InitialCatalog.routineNames.contains r.name && r.arguments.all (·.mode == .input)

/-- With omitted arguments PostgreSQL filters by kind before checking
uniqueness. A written signature first determines the actual input identity. -/
def matching (reg : Registry) (kind : DroppedRoutineKind) (t : Target) : List Routine :=
  match t.inputs with
  | none => reg.definitions.filter fun r => r.name == t.name && rightKind kind r
  | some ts => dropMatches reg {kind,schema := some "public",name := t.name,types := ts,ifExists := false,cascade := false}

inductive Result where
  | reject (sqlstate : String)
  | matched (hits : List Routine)
  deriving BEq, Repr

def prepend (r : Routine) : Result → Result
  | .reject code => .reject code
  | .matched rs => .matched (r :: rs)

/-- A hit blocks continuation without authority. A miss with IF EXISTS
consumes no authority. Repeated names still resolve in the original state. -/
def lookup (reg : Registry) (cmd : RoutineRemoval) : List Target → Option Result
  | [] => some (.matched [])
  | t :: ts =>
    match matching reg cmd.kind t with
    | [] => if cmd.ifExists then lookup reg cmd ts else some (.reject "42883")
    | [r] =>
      if !rightKind cmd.kind r then some (.reject "42809")
      else if reg.dropConditions == some ⟨true,true⟩ then (lookup reg cmd ts).map (prepend r)
      else none
    | _ => some (.reject "42725")

theorem needsAuthority {reg cmd ts r rs}
    (h : lookup reg cmd ts = some (.matched (r :: rs))) :
    (reg.dropConditions == some ⟨true,true⟩) = true := by
  induction ts with
  | nil => simp [lookup] at h
  | cons t ts ih =>
    rw [lookup] at h
    split at h
    · split at h
      · exact ih h
      · cases h
    · split at h
      · cases h
      · split at h
        · assumption
        · cases h
    · cases h

def after (reg : Registry) (hits : List Routine) : Registry :=
  {reg with definitions := reg.definitions.filter fun r => !hits.contains r}

theorem survives {reg hits r} :
    r ∈ (after reg hits).definitions ↔
    r ∈ reg.definitions ∧ hits.contains r = false := by
  simp [after]

theorem unchanged (reg : Registry) : after reg [] = reg := by
  have h : reg.definitions.filter (fun _ => true) = reg.definitions :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  simp [after,h]

/-- Only a single stock name with no public homonym can delegate to the
bootstrap pinned/ambiguous lookup. The type and extension catalogs are stock. -/
def decide (reg : Registry) (cmd : RoutineRemoval) : Option Result := do
  guard (complete reg)
  let ts ← targets cmd
  if ts.any (fun t => InitialCatalog.routineNames.contains t.name) then
    guard (cmd.kind == .function && cmd.rest.isEmpty && cmd.first.arguments.isNone)
    let .rejected code _ ← InitialCatalog.decideStatement (.routineRemoval cmd) | none
    guard (code == "42725" || (code == "2BP01" && reg.dropConditions == some ⟨true,true⟩))
    return .reject code
  lookup reg cmd ts

structure Transition (reg : Registry) (cmd : RoutineRemoval) (hits : List Routine) (out : Registry) : Prop where
  selected : decide reg cmd = some (.matched hits)
  deletion : out = after reg hits

theorem Transition.unique {reg cmd hits other out next}
    (one : Transition reg cmd hits out) (two : Transition reg cmd other next) :
    hits = other ∧ out = next := by
  have eq := one.selected.symm.trans two.selected
  injection eq with same
  injection same with keys
  exact ⟨keys,by rw [one.deletion,two.deletion,keys]⟩

theorem noTransition {reg cmd code} (failed : decide reg cmd = some (.reject code)) :
    ∀ hits out, ¬ Transition reg cmd hits out := by
  intro hits out ok
  have h := ok.selected
  rw [failed] at h
  cases h

inductive Checked (reg : Registry) (cmd : RoutineRemoval) where
  | valid (out : Registry) (hits : List Routine) (proof : Transition reg cmd hits out)
  | invalid (code : String) (blocked : ∀ hits out, ¬ Transition reg cmd hits out)

def check (reg : Registry) (cmd : RoutineRemoval) : Option (Checked reg cmd) :=
  match h : decide reg cmd with
  | some (.matched hits) => some (.valid (after reg hits) hits ⟨h,rfl⟩)
  | some (.reject code) => some (.invalid code (noTransition h))
  | none => none

def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return (obj.get? "tables").any (·.getArr?.isOk) &&
    obj.toList.all (fun (k,v) => k == "tables" || k == "routineRegistry" ||
      (k == "rawModeVariables" && v == Json.arr #[]))

def conditions := [
  "A PostgreSQL 16.15 bootstrap superuser with stock pg_catalog followed by public. The supplied public inventory lists every installed ordinary routine, without competing built-ins, aggregates or extension members.",
  "The registry records installed input identities. No body is executed. Removal requires authority and no dependents. Catalog changes, hooks, locks and event triggers are external."]

private def request (t : Target) : Json :=
  Json.mkObj [("name",toJson t.name),("inputTypes",toJson (t.inputs.map (·.map DataType.toSql))),
    ("lookup",toJson (if t.inputs.isNone then "unique-visible-kind" else "exact-input-identity")),
    ("stockName",toJson (InitialCatalog.routineNames.contains t.name))]

def report (cmd : RoutineRemoval) (ts : List Target) : Json :=
  let kind := match cmd.kind with | .function => "function" | .procedure => "procedure" | .routine => "routine"
  Json.mkObj [("kind","routine-drop-prerequisites"),("routineKind",toJson kind),
    ("ifExists",toJson cmd.ifExists),("cascade",toJson cmd.cascade),("targets",toJson (ts.map request)),
    ("obligations",toJson ["routineDropState","visible-overloads-and-input-types",
      "routine-or-namespace-ownership","pinned-and-extension-membership",
      if cmd.cascade then "cascade-closure" else "restrict-dependents"]),
    ("specialization","routineRegistry"),("conditions",toJson conditions)]

end SQLean.RoutineDropContract.Prerequisites
