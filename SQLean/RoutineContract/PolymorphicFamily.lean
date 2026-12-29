import SQLean.RoutineContract.GuardedOutput
import SQLean.RoutineContract.SymbolicBody
import SQLean.RoutineContract.ContainerBody
import SQLean.RoutineContract.GuardedBody

/-!
Conditional SQL body assurance for a closed, finite set of input types.
Membership is generated from the signature before checking any body. The
simple and compatible families vary independently. Within each, all inputs
use a common element OID, so this rule does not quantify over mixed coercions,
omitted defaults, nominal types, array-valued elements or variadic expansion.
The ordinary invocation checker remains responsible for any supplied vector.
-/
namespace SQLean.RoutineContract.PolymorphicFamily
open Advanced SelectContract

inductive Domain where
  | broad | arithmetic
  deriving BEq

private def elements (domain : Domain) (range : Bool) : List ScalarType :=
  let numbers : List ScalarType := [.int32, .int64, .numeric []]
  if domain == .arithmetic then numbers
  else if range then numbers ++ [.date, .timestamp [], .timestampTZ []]
  else numbers ++ [.bool, .text, .json, .date]

/-- An absent family contributes the empty assignment once to the product. -/
private def axis (inputs : List PolyType) (domain : Domain) (compatible : Bool) :
    List (Option ScalarType) :=
  let ps := inputs.filter (·.compatible == compatible)
  if ps.isEmpty then [none] else
    (elements domain (ps.any fun p => p.shape == .range || p.shape == .multirange)).map some

private def actual (simple common : Option ScalarType) (arg : RoutineArgument) : Option ScalarType := do
  let some p := polyType? arg.type | return (← routineType arg.type).unmodified
  let e ← if p.compatible then common else simple
  match p.shape with
  | .element | .nonarray => return e
  | .array => return e.asArray
  | .range | .multirange =>
    let (single,multi) ← stockRanges.find? fun entry =>
      (ScalarType.catalogAtom entry.1).rangeSubtype? == some e
    return .catalogAtom (if p.shape == .range then single else multi)
  | .enumType => none

structure Invocation where
  types : List ScalarType
  expected : Option (List OutputColumn)

def Invocation.caller (v : Invocation) : PLpgSQL.Caller :=
  {routineInvocationTypes := some v.types, expectedRecord := v.expected}

/-- For an anonymous SETOF record the caller supplies the exact descriptor.
Do not infer a descriptor from the output of the body being checked. -/
private def instantiate (r : Routine) (simple common : Option ScalarType) : Option Invocation := do
  let types ← (inputArgs r).mapM (actual simple common)
  if anonymousSqlRecord r then
    guard (r.result matches .setOf _)
    let [.array elem] := types | none
    return ⟨types, some [{name := "index", type := ⟨.int32,true⟩}, {name := "value", type := ⟨elem,true⟩}]⟩
  return ⟨types, none⟩

/-- A failed substitution aborts the entire domain. The two axes have at
most seven elements each, and the vector order is stable for replay. -/
private def substitutions (r : Routine) (domain : Domain) :
    Option (List (Option ScalarType × Option ScalarType)) := do
  let .quoted [.query q] := r.body | none
  guard ((q.body matches .select _) && r.typeColumns.isEmpty && r.writtenTypes.isEmpty)
  let inputs := (inputArgs r).filterMap (fun a => polyType? a.type)
  guard (!inputs.isEmpty && !inputs.any (·.shape == .enumType))
  return (axis inputs domain false).flatMap fun s => (axis inputs domain true).map (s,·)

def vectors (r : Routine) (domain : Domain) : Option (List Invocation) := do
  (← substitutions r domain).mapM (fun (s,c) => instantiate r s c)

/-- Each member has the original routine certificate, including the exact
invocation substitution, body typing, collations, defaults and result fit. -/
structure Witness (r : Routine) (domain : Domain) where
  calls : List Invocation
  complete : vectors r domain = some calls
  nonempty : calls ≠ []
  valid : ∀ v ∈ calls, Certificate .basicV37 [] r v.caller

structure Gap where
  call : Invocation
  failure : Failure

private def checkAll (r : Routine) : (vs : List Invocation) →
    Except (List Gap) (PLift (∀ v ∈ vs, Certificate .basicV37 [] r v.caller))
  | [] => .ok ⟨by simp⟩
  | v :: vs =>
    match check .basicV37 [] r 1024 v.caller, checkAll r vs with
    | .ok head, .ok tail => .ok ⟨by
        intro x hx
        rcases List.mem_cons.mp hx with h | h
        · subst x; exact head.down
        · exact tail.down x h⟩
    | .error f, .ok _ => .error [⟨v,f⟩]
    | .error f, .error fs => .error (⟨v,f⟩ :: fs)
    | .ok _, .error fs => .error fs

def certify (r : Routine) (domain : Domain) : Option (Except (List Gap) (Witness r domain)) := do
  match h : vectors r domain with
  | none => none
  | some vs =>
    if hn : vs = [] then none
    else return (checkAll r vs).map fun ok => ⟨vs,h,hn,ok.down⟩

private def typeLabel (t : ScalarType) : String :=
  let base := match t.arrayElement with
    | .int32 => "integer"
    | .int64 => "bigint"
    | .bool => "boolean"
    | other => typeNameLabel other.dataType.name
  base ++ (if t.isArray then "[]" else "")

private def invocationJson (v : Invocation) : Lean.Json :=
  let field := fun (c : OutputColumn) => Lean.Json.mkObj [
    ("name", Lean.toJson c.name), ("type", Lean.toJson (typeLabel c.type.base)),
    ("nullable", Lean.toJson c.type.nullable)]
  Lean.Json.mkObj [("types", Lean.toJson (v.types.map typeLabel)),
    ("expectedRecord", Lean.toJson (v.expected.map (List.map field)))]

private def gapJson (g : Gap) : Lean.Json :=
  let (status,d) := match g.failure with
    | .unsupported d => ("unsupported",d)
    | .invalid d => ("invalid",d)
    | .inconclusive d => ("inconclusive",d)
  Lean.Json.mkObj [("call", invocationJson g.call), ("status",Lean.toJson status), ("code",Lean.toJson d.code)]

/-- Coverage of every broad vector, including typed first failures.
A negative outcome re-specializes the declaration and requires the
independent operand/assignment derivation. A checker error alone cannot
discharge an obligation. -/
inductive Decision (r : Routine) (v : Invocation) : Option FirstFailure.Issue → Prop where
  | accepted (valid : Certificate .basicV37 [] r v.caller) : Decision r v none
  | refused
      (bound : invocationRoutine r (some v.types) (arrayPolymorphic r) = .ok concrete)
      (failed : FirstFailure.Refuted .basicV37 [] concrete issue)
      (observed : check .basicV37 [] r 1024 v.caller = .error issue.failure) :
      Decision r v (some issue)

structure Decisions (r : Routine) (vs : List Invocation) where
  outcomes : List (Invocation × Option FirstFailure.Issue)
  exactOrder : outcomes.map Prod.fst = vs
  derivation : ∀ pair ∈ outcomes, Decision r pair.1 pair.2

private def decideOne (r : Routine) (v : Invocation) :
    Option {result // Decision r v result} := do
  match h : check .basicV37 [] r 1024 v.caller with
  | .ok accepted => return ⟨none, .accepted accepted.down⟩
  | .error f =>
    match bound : invocationRoutine r (some v.types) (arrayPolymorphic r) with
    | .ok concrete =>
      let refusal ← FirstFailure.diagnose 1024 .basicV37 [] concrete
      if same : f = refusal.issue.failure then
        return ⟨some refusal.issue, .refused bound refusal.refuted (by rw [h,same])⟩
      else none
    | _ => none

def decideAll (r : Routine) : (vs : List Invocation) → Option (Decisions r vs)
  | [] => some ⟨[], rfl, by simp⟩
  | v :: vs => do
    let head ← decideOne r v
    let tail ← decideAll r vs
    return ⟨(v,head.val) :: tail.outcomes, by simp [tail.exactOrder], by
      intro pair hp
      rcases List.mem_cons.mp hp with h | h
      · subst pair; exact head.property
      · exact tail.derivation pair h⟩

private def decisionJson {r : Routine} {vs : List Invocation} (d : Decisions r vs) : Lean.Json :=
  let refusals := d.outcomes.filterMap fun (v,issue) => issue.map fun why =>
    Lean.Json.mkObj [("call",invocationJson v), ("cause",Lean.toJson why.tag),
      ("sqlstate",Lean.toJson why.state)]
  let accepted := d.outcomes.filterMap fun (v,issue) =>
    if issue.isNone then some (invocationJson v) else none
  Lean.Json.mkObj [("count", Lean.toJson vs.length), ("accepted", Lean.toJson accepted),
    ("validCount", Lean.toJson (vs.length - refusals.length)), ("refutations", Lean.toJson refusals)]

/-- The descriptor for an anonymous result is generated from the argument
types. Distinct input labels therefore suffice to distinguish even these calls
in the public report. No equality of rendered labels is used to type a call. -/
private def Invocation.key (v : Invocation) := v.types.map typeLabel

/-- The admitted subdomain is nonempty. Every other generated input must
have a typed refusal. In particular an unsupported check cannot be omitted. -/
structure Partition (r : Routine) where
  calls : List Invocation
  complete : vectors r .broad = some calls
  distinct : (calls.map Invocation.key).Nodup
  decisions : Decisions r calls
  positive : ∃ v, (v,none) ∈ decisions.outcomes

theorem Partition.unique (p : Partition r) {v w : Invocation} {i j : Option FirstFailure.Issue}
    (hv : (v,i) ∈ p.decisions.outcomes) (hw : (w,j) ∈ p.decisions.outcomes)
    (same : v.key = w.key) : (v,i) = (w,j) := by
  have nodup := p.distinct
  rw [← p.decisions.exactOrder, List.map_map] at nodup
  have apart := List.pairwise_map.mp nodup
  let R := fun a b : Invocation × Option FirstFailure.Issue => a.1.key = b.1.key → a = b
  have fwd : p.decisions.outcomes.Pairwise R := apart.imp fun ne he => (ne he).elim
  have rev : p.decisions.outcomes.Pairwise (flip R) := apart.imp fun ne he => (ne he.symm).elim
  exact List.Pairwise.forall_of_forall_of_flip (fun _ _ _ => rfl) fwd rev hv hw same

theorem Partition.total (p : Partition r) (v : Invocation) (h : v ∈ p.calls) :
    ∃ i, (v,i) ∈ p.decisions.outcomes ∧ ∀ j, (v,j) ∈ p.decisions.outcomes → j = i := by
  rw [← p.decisions.exactOrder] at h
  obtain ⟨⟨w,i⟩, hw, rfl⟩ := List.mem_map.mp h
  exact ⟨i,hw,fun _ hj => congrArg Prod.snd (p.unique hj hw rfl)⟩

theorem Partition.admitted (p : Partition r) {v : Invocation}
    (h : (v,none) ∈ p.decisions.outcomes) : Certificate .basicV37 [] r v.caller := by
  have d : Decision r v none := p.decisions.derivation _ h
  cases d with
  | accepted proof => exact proof

theorem Partition.refused (p : Partition r) {v : Invocation} {i : FirstFailure.Issue}
    (h : (v,some i) ∈ p.decisions.outcomes) :
    ∃ concrete, invocationRoutine r (some v.types) (arrayPolymorphic r) = .ok concrete ∧
      FirstFailure.Refuted .basicV37 [] concrete i ∧ check .basicV37 [] r 1024 v.caller = .error i.failure := by
  have d : Decision r v (some i) := p.decisions.derivation _ h
  cases d with
  | refused bound failed observed => exact ⟨_,bound,failed,observed⟩

def partition? (r : Routine) : Option (Partition r) := do
  match complete : vectors r .broad with
  | none => none
  | some vs =>
    if hd : (vs.map Invocation.key).Nodup then
      let d ← decideAll r vs
      if h : d.outcomes.any (·.2.isNone) then
        return ⟨vs,complete,hd,d,by
          obtain ⟨⟨v,i⟩, hi, hh⟩ := List.any_eq_true.mp h
          cases i with
          | none => exact ⟨v,hi⟩
          | some _ => contradiction⟩
      else none
    else none

def Partition.context (p : Partition r) (schema : String) : Lean.Json :=
  let refused := p.decisions.outcomes.countP (·.2.isSome)
  Lean.Json.mkObj [("schema",Lean.toJson schema), ("domain","broad"),
    ("policy", Lean.toJson (if refused == 0 then "uniform" else "partitioned")),
    ("count",Lean.toJson p.calls.length), ("admitted",Lean.toJson (p.calls.length - refused)),
    ("refused",Lean.toJson refused)]

/-- Keep the ordered domain with its decisions when registration in the
initial database is unavailable or the caller supplies only a table list. -/
def Partition.report (p : Partition r) : Lean.Json :=
  Lean.Json.mkObj [("broadVectors",Lean.toJson (p.calls.map invocationJson)),
    ("broadDecisions",decisionJson p.decisions)]

private def broadDecisions? (r : Routine) : Option Lean.Json := do
  let vs ← vectors r .broad
  return decisionJson (← decideAll r vs)

/-! Symbolic projection. Numbered inputs exclude OUT-only slots. In a
source-free SELECT the unqualified name of a unique IN or INOUT argument
denotes the same binding. No body call, cast, default, ordering or range
dependency is admitted by this substitution theorem. -/
namespace Projection

def inputTypes (r : Routine) : List DataType := (inputArgs r).map (·.type)

def resultTypes := OutputShape.outputTypes

def position? (args : List RoutineArgument) : Advanced.SelectItem → Option Nat
  | .expression e none => OutputShape.inputPosition args e
  | _ => none

def positions? (r : Routine) : Option (List Nat) := do
  guard r.defaults.isEmpty
  let items ← OutputShape.selects? r
  items.mapM (position? (inputArgs r))

/-- For every substitution of formal declarations by resolved type
descriptors, reading the named or numbered input slots in SELECT order
yields exactly the result descriptors. The theorem takes no finite type
inventory and makes no claim that a particular binding is admissible. -/
structure Witness (r : Routine) where
  indices : List Nat
  reads : positions? r = some indices
  exact : ∀ (α : Type) (σ : DataType → α),
    indices.map (fun i => ((inputTypes r).map σ)[i]?) =
      (resultTypes r).map (fun t => some (σ t))

def certify (r : Routine) : Option (Witness r) := do
  match reads : positions? r with
  | none => none
  | some indices =>
    if agrees : indices.map (fun i => (inputTypes r)[i]?) = (resultTypes r).map some then
      return ⟨indices,reads,by
        intro α σ
        have h := congrArg (List.map (Option.map σ)) agrees
        simpa only [List.map_map, Function.comp_def, Option.map_some, List.getElem?_map] using h⟩
    else none

def report? (r : Routine) : Option Lean.Json := do
  let proof ← certify r
  return Lean.Json.mkObj [
    ("parameterPositions", Lean.toJson (proof.indices.map (· + 1))),
    ("scope", Lean.toJson "For every legal substitution of the declared types after argument binding, these input positions have exactly the declared output types in order.")]

end Projection

private def summary {r : Routine} (partition : Option (Partition r)) {domain : Domain} (proof : Witness r domain) (gaps : List Gap) : Lean.Json :=
  Lean.Json.mkObj [
    ("domain", Lean.toJson (if domain == .broad then "broad" else "arithmetic")),
    ("scope", Lean.toJson "All listed input vectors, in declared input order, with fully supplied arguments, packed variadics and the indicated caller record descriptor. Each family uses one element type. The simple and compatible families vary independently."),
    ("count", Lean.toJson proof.calls.length),
    ("vectors", Lean.toJson (proof.calls.map invocationJson)),
    ("broadVectors", Lean.toJson (((vectors r .broad).getD []).map invocationJson)),
    ("broaderGaps", Lean.toJson (gaps.map gapJson)),
    ("broadDecisions", Lean.toJson ((partition.map fun p => decisionJson p.decisions).orElse fun _ => broadDecisions? r)),
    ("outputShape", Lean.toJson (OutputShape.report? r <|> ((substitutions r .broad).bind (OutputShape.Guarded.report? r)))),
    ("symbolicBody", Lean.toJson (SymbolicBody.report? r <|> ContainerBody.report? r <|> GuardedBody.report? r)),
    ("parametricProjection", Lean.toJson (Projection.report? r))]

/-- Supplement a deferred invocation without claiming its argument types.
If the broad certificate fails, retain *all* of its unsuccessful checks
alongside the independently generated arithmetic-domain certificate. -/
def report? (r : Routine) (partition : Option (Partition r) := none) : Option Lean.Json := do
  match ← certify r .broad with
  | .ok proof => return summary partition proof []
  | .error gaps =>
    let .ok proof ← certify r .arithmetic | none
    return summary partition proof gaps

end SQLean.RoutineContract.PolymorphicFamily
