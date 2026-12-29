import SQLean.RoutinePropertyContract.Writes
import SQLean.SelectContract.Checker

namespace SQLean.RoutinePropertyContract
open Advanced SelectContract

private def need (p : Prop) [Decidable p] (err : Failure) : Except Failure (PLift p) :=
  if h : p then pure ⟨h⟩ else throw err

private def bound (v : Option α) (err : Failure) : Except Failure {x // v = some x} :=
  match v with | none => throw err | some x => return ⟨x,rfl⟩

private def number (s : String) : Except Failure {n // exactNumber s = some n} := do
  if Estimate.parse s == some 0 then
    throw (invalid "postgresql.22023" "COST and ROWS must remain positive after float4 conversion")
  bound (exactNumber s) (unsupported "routine_property.numeric" "Expected a bounded decimal COST or ROWS literal")

private theorem positive_number (h : exactNumber raw = some n) : n.positive = true := by
  cases hv : Estimate.parse raw with
  | none => simp [exactNumber,hv] at h
  | some v =>
    cases ok : v.positive <;> simp [exactNumber,hv,ok,guard] at h
    · contradiction
    · exact h ▸ ok

private def instruction (objects : AlterObjectContract.State) :
    (a : RoutineProperty) → Except Failure (Instruction objects a)
  | .volatility v => do
    let ⟨ok⟩ ← need (v ∈ ["immutable","stable","volatile"]) (invalid "routine_property.volatility" "Unknown volatility")
    return ⟨.volatility v,by simpa [Write.safe] using ok,fun _ _ => .volatility ok⟩
  | .strict v => return ⟨.strict v,rfl,fun _ _ => .strict⟩
  | .security v => return ⟨.security v,rfl,fun _ _ => .security⟩
  | .leakproof b => do
    let ⟨auth⟩ ← need (b = false ∨ objects.superuser = true) (invalid "postgresql.42501" "Setting LEAKPROOF requires superuser")
    return ⟨.leakproof b,rfl,fun _ _ => .leakproof auth⟩
  | .parallelSafety v => do
    let ⟨ok⟩ ← need (v ∈ ["safe","restricted","unsafe"]) (invalid "postgresql.42601" "Unknown parallel safety level")
    return ⟨.parallelSafety v,by simpa [Write.safe] using ok,fun _ _ => .parallelSafety ok⟩
  | .cost literal => do
    let ⟨n,val⟩ ← number literal
    return ⟨.cost n,positive_number val,fun _ _ => .cost val⟩
  | .rows literal => do
    let _ ← number literal
    throw (unsupported "routine_property.returns_set" "ROWS needs the target's set-returning flag")
  | .support _ => throw (unsupported "routine_property.support" "Supply support routines and their pinning facts")
  | .config c => do
    let ⟨registered⟩ ← need (absentParameter c = false)
      (invalid "postgresql.42704" "The requested PostgreSQL configuration parameter does not exist")
    let ⟨installer⟩ ← need (needsInstaller c = false ∨ objects.superuser = true)
      (unsupported "routine_property.installer" "Additional configuration privileges are required")
    if let .set n (some v) := c then
      if accepts (settingName n) v == some false then
        throw (invalid "postgresql.22023" "Invalid value for the routine setting")
    if let .configuration (.assign .implicit [n] (.values vals)) := c then
      if knownKey (settingName n) && vals.length > 1 then
        throw (invalid "postgresql.22023" "Routine setting takes one value")
    let ⟨edit,found⟩ ← bound (fixedConfig c)
      (unsupported "routine_property.config" "Supply the effective value for FROM CURRENT or a supported setting")
    let ⟨ok⟩ ← need ((Write.config edit).safe = true)
      (unsupported "routine_property.config" "The stored value is outside the setting profile")
    return ⟨.config edit,ok,fun s r => .config registered installer (by simp [configResult,found,Write.apply])⟩

private def plan (objects : AlterObjectContract.State) :
    (ps : List RoutineProperty) → Except Failure (Plan objects ps)
  | [] => return .empty
  | p :: ps => do return .cons (← instruction objects p) (← plan objects ps)

private def property (objects : AlterObjectContract.State) (s : State) (r : Attributes) :
    (a : RoutineProperty) → Except Failure {after // Property objects s r a after}
  | .rows literal => do
    let ⟨_,val⟩ ← number literal
    let ⟨set⟩ ← need (r.returnsSet = true) (invalid "postgresql.22023" "ROWS requires a set-returning routine")
    return ⟨_,.rows set val⟩
  | .support ref => do
    unless ref.database.all (· == objects.database) && ref.schema.all (AlterObjectContract.canUse objects) do
      throw (unsupported "routine_property.support_namespace" "Cannot resolve the support routine's namespace")
    let ⟨f,addr⟩ ← bound (supportLookup objects s ref) (invalid "postgresql.42883" "No such support function with one internal argument")
    let ⟨ty⟩ ← need (f.returnsInternal = true) (invalid "postgresql.42P17" "The support function must return internal")
    let ⟨auth⟩ ← need (objects.superuser = true) (invalid "postgresql.42501" "Specifying a support function requires superuser")
    return ⟨_,.support addr auth ty⟩
  | .config (.fromCurrent n) => do
    let c := PersistentEdit.fromCurrent n
    let ⟨registered⟩ ← need (absentParameter c = false)
      (invalid "postgresql.42704" "The requested PostgreSQL configuration parameter does not exist")
    let ⟨after,h⟩ ← bound (configResult s r c)
      (unsupported "routine_property.config" "Supply the effective value for FROM CURRENT")
    return ⟨after,.config registered (.inl rfl) h⟩
  | p => do
    let edit ← instruction objects p
    return ⟨_,edit.step s r⟩

private def properties (objects : AlterObjectContract.State) (s : State) (r : Attributes) :
    (as_ : List RoutineProperty) → Except Failure {after // Properties objects s r as_ after}
  | [] => return ⟨_,.nil⟩
  | a :: tail => do
    let ⟨mid,h⟩ ← property objects s r a
    let ⟨after,rest⟩ ← properties objects s mid tail
    return ⟨after,.cons h rest⟩

/-- ALTER FUNCTION validates singletons in execution order before
processing the SET and RESET list. Successful independent singleton edits
are still certified against the written action sequence. -/
private def executionOrder (items : List RoutineProperty) : List RoutineProperty :=
  let order := ["volatility","strict","security","leakproof","cost","rows","support","parallel"]
  order.flatMap (fun t => items.filter (fun p => tag p == some t)) ++ items.filter (fun p => (tag p).isNone)

private def checkActions (procedure : Bool) (items : List RoutineProperty) : Except Failure Unit := do
  let mut seen := []
  for p in items do
    if procedure && !procOK p then
      throw (invalid "postgresql.42P13" "Invalid attribute in a procedure definition")
    if let some t := tag p then
      if seen.contains t then throw (invalid "postgresql.42601" "Conflicting or redundant routine options")
      seen := t :: seen

structure Target (objects : AlterObjectContract.State) (cmd : AlterRoutineProperties) where
  target : AlterObjectContract.Object
  signature : AlterObjectContract.signatureOK (.routine cmd.kind cmd.identity) = true
  location : AlterObjectContract.locationOK objects (.routine cmd.kind cmd.identity) = true
  resolved : routineCandidates objects cmd = [target]
  kind : AlterObjectContract.rightKind (.routine cmd.kind cmd.identity) target = true
  owner : AlterObjectContract.owns objects target = true

structure Actions (o : AlterObjectContract.Object) (cmd : AlterRoutineProperties) : Type where
  nonempty : cmd.properties ≠ []
  unique : (cmd.properties.filterMap tag).Nodup
  applicable : o.kind ≠ .procedure ∨ cmd.properties.all procOK = true

def resolve (objects : AlterObjectContract.State) (cmd : AlterRoutineProperties) :
    Except Failure (Target objects cmd) := do
  let ref := AlterIdentity.routine cmd.kind cmd.identity
  let ⟨sig⟩ ← need (AlterObjectContract.signatureOK ref = true) (unsupported "routine_property.signature" "Input type outside the exact routine identity profile")
  -- TEXT and UUID are ordinary unqualified names in gram.y. This
  -- inventory does not record types that could shadow their stock OIDs.
  if objects.searchPath.contains "pg_catalog" && objects.searchPath.head? != some "pg_catalog" &&
      cmd.identity.arguments.any (·.any fun t => t.name == .text || t.name == .uuid) then
    throw (unsupported "routine_property.signature" "A preceding namespace may shadow this argument type")
  let ⟨loc⟩ ← need (AlterObjectContract.locationOK objects ref = true) (unsupported "routine_property.namespace" "Inaccessible routine namespace")
  if cmd.identity.schema.any (!objects.schemas.contains ·) then
    throw (invalid "postgresql.3F000" "The routine schema does not exist")
  match resolved : routineCandidates objects cmd with
  | [] => throw (invalid "postgresql.42883" "No such routine")
  | [_a,_b] | _ :: _ :: _ :: _ => throw (invalid "postgresql.42725" "Omitting the signature leaves several visible overloads")
  | [target] =>
    let ⟨kind⟩ ← need (AlterObjectContract.rightKind ref target = true) (invalid "postgresql.42809" "Wrong routine kind")
    let ⟨owner⟩ ← need (AlterObjectContract.owns objects target = true) (invalid "postgresql.42501" "Routine ownership is required")
    return ⟨target,sig,loc,resolved,kind,owner⟩

private def validate (target : AlterObjectContract.Object) (cmd : AlterRoutineProperties) :
    Except Failure (Actions target cmd) := do
  let ⟨nonempty⟩ ← need (cmd.properties ≠ []) (invalid "routine_property.empty" "Expected at least one routine property")
  checkActions (target.kind == .procedure) cmd.properties
  let ⟨applicable⟩ ← need (target.kind ≠ .procedure ∨ cmd.properties.all procOK = true)
    (invalid "postgresql.42P13" "Invalid attribute in a procedure definition")
  let ⟨unique⟩ ← need ((cmd.properties.filterMap tag).Nodup) (invalid "postgresql.42601" "Conflicting or redundant routine options")
  return ⟨nonempty,unique,applicable⟩

structure Projected (objects : AlterObjectContract.State) (cmd : AlterRoutineProperties) where
  identity : Target objects cmd
  actions : Actions identity.target cmd
  plan : Plan objects cmd.properties

def project (objects : AlterObjectContract.State) (cmd : AlterRoutineProperties) :
    Except Failure (Projected objects cmd) := do
  let _ ← need (AlterObjectContract.legal objects = true) (invalid "routine_property.state" "Inconsistent object catalog")
  let t ← resolve objects cmd
  let facts ← validate t.target cmd
  let _ ← plan objects (executionOrder cmd.properties)
  return ⟨t,facts,← plan objects cmd.properties⟩

def check (catalog : Option AlterObjectContract.State) (facts : Option State) (cmd : AlterRoutineProperties)
    (fuel : Nat) : Except Failure (Certificate catalog facts cmd) := do
  if fuel == 0 then throw exhausted
  let missing := unsupported "routine_property.state" "Supply object identities and routine attributes"
  let ⟨objects,addr⟩ ← bound catalog missing
  let ⟨s,env⟩ ← bound facts missing
  let ⟨input⟩ ← need (legal objects s = true) (invalid "routine_property.state" "Inconsistent routine catalog")
  let t ← resolve objects cmd
  let ⟨r,entry⟩ ← bound (s.attributes.find? (·.oid == t.target.oid)) missing
  let a ← validate t.target cmd
  let _ ← properties objects s r (executionOrder cmd.properties)
  let ⟨out,edits⟩ ← properties objects s r cmd.properties
  let ⟨post⟩ ← need (legal objects (updated s out) = true) (unsupported "routine_property.output" "Unrepresentable routine attribute result")
  return ⟨objects,addr,s,env,input,t.target,t.signature,t.location,t.resolved,t.kind,t.owner,r,entry,
    a.nonempty,a.unique,a.applicable,out,edits,_,rfl,post⟩

/-- Name lookup, wrong-kind and ownership errors arise before reading
the current routine attributes. -/
theorem resolution_failure (failed : resolve objects cmd = .error err)
    (valid : legal objects s = true) :
    check (some objects) (some s) cmd 1024 = .error err := by
  simp [check,bound,need,valid,failed]
  rfl

/- Shared validation for return-fact projections. -/
namespace PlannerFacts
def estimate := number
theorem positive (h : exactNumber raw = some n) : n.positive = true := positive_number h
def ordinary := instruction
def ordered := executionOrder
def actions := validate
end PlannerFacts

end SQLean.RoutinePropertyContract
