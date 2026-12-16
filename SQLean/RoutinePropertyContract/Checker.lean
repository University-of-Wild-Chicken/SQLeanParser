import SQLean.RoutinePropertyContract.Spec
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

private def property (objects : AlterObjectContract.State) (s : State) (r : Attributes) :
    (a : RoutineProperty) → Except Failure {after // Property objects s r a after}
  | .volatility v => do
    let ⟨ok⟩ ← need (v ∈ ["immutable","stable","volatile"]) (invalid "routine_property.volatility" "Unknown volatility")
    return ⟨_,.volatility ok⟩
  | .strict _ => return ⟨_,.strict⟩
  | .security _ => return ⟨_,.security⟩
  | .leakproof b => do
    let ⟨auth⟩ ← need (b = false ∨ objects.superuser = true) (invalid "postgresql.42501" "Setting LEAKPROOF requires superuser")
    return ⟨_,.leakproof auth⟩
  | .parallelSafety v => do
    let ⟨ok⟩ ← need (v ∈ ["safe","restricted","unsafe"]) (invalid "postgresql.42601" "Unknown parallel safety level")
    return ⟨_,.parallelSafety ok⟩
  | .cost literal => do
    let ⟨_,val⟩ ← number literal
    return ⟨_,.cost val⟩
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
  | .config c => do
    if let .set n (some v) := c then
      if accepts (settingName n) v == some false then
        throw (invalid "postgresql.22023" "Invalid value for the routine setting")
    if let .configuration (.assign .implicit [n] (.values vals)) := c then
      if knownKey (settingName n) && vals.length > 1 then
        throw (invalid "postgresql.22023" "Routine setting takes one value")
    let ⟨after,h⟩ ← bound (configResult s r c) (unsupported "routine_property.config" "Supply a supported Boolean or quantity setting and its current value when required")
    return ⟨after,.config h⟩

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

def check (catalog : Option AlterObjectContract.State) (facts : Option State) (cmd : AlterRoutineProperties)
    (fuel : Nat) : Except Failure (Certificate catalog facts cmd) := do
  if fuel == 0 then throw exhausted
  let missing := unsupported "routine_property.state" "Supply object identities and routine attributes"
  let ⟨objects,addr⟩ ← bound catalog missing
  let ⟨s,env⟩ ← bound facts missing
  let ⟨input⟩ ← need (legal objects s = true) (invalid "routine_property.state" "Inconsistent routine catalog")
  let ref := AlterIdentity.routine cmd.kind cmd.identity
  let ⟨sig⟩ ← need (AlterObjectContract.signatureOK ref = true) (unsupported "routine_property.signature" "Input type outside the exact routine identity profile")
  let ⟨loc⟩ ← need (AlterObjectContract.locationOK objects ref = true) (unsupported "routine_property.namespace" "Inaccessible routine namespace")
  if cmd.identity.schema.any (!objects.schemas.contains ·) then
    throw (invalid "postgresql.3F000" "The routine schema does not exist")
  match resolved : routineCandidates objects cmd with
  | [] => throw (invalid "postgresql.42883" "No such routine")
  | [_a,_b] | _ :: _ :: _ :: _ => throw (invalid "postgresql.42725" "Omitting the signature leaves several visible overloads")
  | [target] =>
    let ⟨kind⟩ ← need (AlterObjectContract.rightKind ref target = true) (invalid "postgresql.42809" "Wrong routine kind")
    let ⟨owner⟩ ← need (AlterObjectContract.owns objects target = true) (invalid "postgresql.42501" "Routine ownership is required")
    let ⟨r,entry⟩ ← bound (s.attributes.find? (·.oid == target.oid)) missing
    let ⟨nonempty⟩ ← need (cmd.properties ≠ []) (invalid "routine_property.empty" "Expected at least one routine property")
    checkActions (target.kind == .procedure) cmd.properties
    let ⟨applicable⟩ ← need (target.kind ≠ .procedure ∨ cmd.properties.all procOK = true)
      (invalid "postgresql.42P13" "Invalid attribute in a procedure definition")
    let ⟨unique⟩ ← need ((cmd.properties.filterMap tag).Nodup) (invalid "postgresql.42601" "Conflicting or redundant routine options")
    let _ ← properties objects s r (executionOrder cmd.properties)
    let ⟨out,edits⟩ ← properties objects s r cmd.properties
    let ⟨post⟩ ← need (legal objects (updated s out) = true) (unsupported "routine_property.output" "Unrepresentable routine attribute result")
    return ⟨objects,addr,s,env,input,target,sig,loc,resolved,kind,owner,r,entry,nonempty,unique,applicable,out,edits,_,rfl,post⟩

end SQLean.RoutinePropertyContract
