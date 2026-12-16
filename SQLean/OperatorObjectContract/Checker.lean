import SQLean.OperatorObjectContract.Spec
import SQLean.SelectContract.ExpressionChecker

namespace SQLean.OperatorObjectContract
open Advanced SelectContract

private def snapshot := unsupported "operator_object.catalog" "Supply complete names, type and routine signatures, privileges and dependencies"
private def outside := unsupported "operator_object.feature" "This type, estimator or dependent object requires additional rules"
private def absent := invalid "postgresql.42883" "No object has the requested name and signature"
private def denied := invalid "postgresql.42501" "The effective role lacks ownership or EXECUTE privilege"
private def blocked := invalid "postgresql.2BP01" "A dependent object prevents the drop"
private def wrongKind := invalid "postgresql.42809" "This routine is not an aggregate"
private def need (p : Prop) [Decidable p] (f : Failure) : Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error f

private def estimate (s : State) (join : Bool) (old : Nat) :
    (v : Option (Option OpMemberRef)) → Except Failure {o // Estimator s join old v o}
  | none => .ok ⟨old,.keep⟩
  | some none => .ok ⟨0,.clear⟩
  | some (some ref) => do
    let ⟨scope⟩ ← need (accessible s ref = true) snapshot
    let ⟨closed⟩ ← need (s.catalog.closedFunctions.contains ref.name = true) snapshot
    match found : estimatorCandidates s join ref with
    | [] => throw absent
    | _ :: _ :: _ => throw (invalid "operator_object.ambiguous" "Both join-estimator signatures resolve")
    | [p] =>
      let ⟨ret⟩ ← need (p.result = 701) (invalid "operator_object.result" "Selectivity estimators must return double precision")
      let ⟨builtin⟩ ← need (p.schema = "pg_catalog" ∧ p.oid < 10000 ∧ p.pinned = true ∧ p.kind = "f" ∧ p.setResult = false) outside
      let ⟨auth⟩ ← need (p.executable = true) denied
      return ⟨p.oid,.apply scope closed found ret builtin auth⟩

private def operator (s : State) (guarded cascade multi : Bool) (id : OperatorIdentity DataType) :
    Except Failure {o // DropOperator s guarded id o} := do
  let ⟨scope⟩ ← need (accessible s id.ref = true) snapshot
  let ⟨closed⟩ ← need (s.closedOperators.contains id.ref.name = true) snapshot
  match typed : operandIds s id with
  | none => throw outside
  | some args =>
    match found : operatorRow s id.ref args with
    | none =>
      let ⟨guarded⟩ ← need (guarded = true) absent
      return ⟨none,.skip guarded scope closed typed found⟩
    | some row =>
      let ⟨auth⟩ ← need ((row.owned || s.ownedSchemas.contains row.schema) = true) denied
      if row.protectedObject then throw outside
      let ⟨clear⟩ ← need ((!row.protectedObject && !row.dependents) = true) (if cascade || multi then outside else blocked)
      return ⟨_,.present scope closed typed found auth clear⟩

private def aggregate (s : State) (guarded cascade multi : Bool) (id : AggregateIdentity DataType) :
    Except Failure {o // DropAggregate s guarded id o} := do
  let ⟨scope⟩ ← need (accessible s id.ref = true) snapshot
  let ⟨closed⟩ ← need (s.catalog.closedFunctions.contains id.ref.name = true) snapshot
  match typed : aggregateArgs s id with
  | none => throw outside
  | some args =>
    match found : procRow s id.ref args with
    | none =>
      let ⟨guarded⟩ ← need (guarded = true) absent
      return ⟨none,.skip guarded scope closed typed found⟩
    | some p =>
      let ⟨kind⟩ ← need (p.kind = "a") wrongKind
      match hm : s.aggregates.find? (·.oid == p.oid) with
      | none => throw snapshot
      | some a =>
        let ⟨auth⟩ ← need ((p.owned || s.ownedSchemas.contains p.schema) = true) denied
        if a.protectedObject || p.pinned then throw outside
        let ⟨clear⟩ ← need ((!a.protectedObject && !a.dependents && !p.pinned) = true) (if cascade || multi then outside else blocked)
        return ⟨_,.present scope closed typed found kind hm auth clear⟩

private def writtenAggregate (s : State) (guarded cascade multi : Bool) (id : WrittenAggregateIdentity) :
    Except Failure {o // DropWrittenAggregate s guarded id o} := do
  match found : resolveAggregateIdentity s guarded id with
  | .error .outside => throw outside
  | .error (.sql code) => throw (invalid ("postgresql." ++ code) "Aggregate identity cannot be resolved")
  | .ok none => return ⟨none,.skip found⟩
  | .ok (some p) =>
    match hm : s.aggregates.find? (·.oid == p.oid) with
    | none => throw snapshot
    | some row =>
      let ⟨auth⟩ ← need ((p.owned || s.ownedSchemas.contains p.schema) = true) denied
      if row.protectedObject || p.pinned then throw outside
      let ⟨clear⟩ ← need ((!row.protectedObject && !row.dependents && !p.pinned) = true) (if cascade || multi then outside else blocked)
      return ⟨_,.bound found hm auth clear⟩

private def collect {α β : Type} {P : α → β → Prop} (f : (x : α) → Except Failure {b // P x b}) :
    (xs : List α) → Except Failure {ys // ResolvedList P xs ys}
  | [] => .ok ⟨[],.nil⟩
  | x :: xs => do
    let ⟨v,h⟩ ← f x
    let ⟨w,rest⟩ ← collect f xs
    return ⟨v::w,.cons h rest⟩

private def alterStep (s : State) (id : OperatorIdentity DataType) (xs : List EstimatorSetting) :
    Except Failure {out // Transition s (.alter id xs) out} := do
  let ⟨scope⟩ ← need (accessible s id.ref = true) snapshot
  let ⟨closed⟩ ← need (s.closedOperators.contains id.ref.name = true) snapshot
  match typed : operandIds s id with
  | none => throw outside
  | some args =>
    match found : operatorRow s id.ref args with
    | none => throw absent
    | some row =>
      let ⟨opts⟩ ← need (xs ≠ [] ∧ xs.all (fun x => ["restrict","join"].contains x.name) = true)
        (invalid "operator_object.option" "Only RESTRICT and JOIN are alterable selectivity options")
      unless row.owned do throw denied
      let ⟨editable⟩ ← need ((row.owned && !row.protectedObject && row.implementation > 0) = true) outside
      let ⟨a,ha⟩ ← estimate s false row.restriction (setting "restrict" xs)
      let ⟨b,hb⟩ ← estimate s true row.joinEstimator (setting "join" xs)
      let ⟨compat⟩ ← need (((a == 0 || row.result == 16) && (b == 0 || (row.result == 16 && row.left != 0 && row.right != 0))) = true)
        (invalid "operator_object.compatibility" "Estimators require a boolean result, and join estimators require two operands")
      return ⟨_,.alter scope closed typed found editable opts ha hb compat⟩

private def writtenFailure (s : State) (targets : List WrittenOperatorIdentity) : Failure := Id.run do
  if let [id] := targets then
    -- Argument type lookup precedes resolution of the qualified operator name.
    unless (id.left.toList ++ id.right.toList).all (fun t => (ConversionContract.resolveType s.catalog t).isOk) do
      return outside
    if id.path.length > 3 then return invalid "postgresql.42601" "Improper qualified operator name"
    if let [db,_,_] := id.path then
      if s.catalog.identityScope?.any (·.database != db) then
        return invalid "postgresql.0A000" "Cross-database operator reference"
  return unsupported "operator_object.type" "Operator identity requires a resolved PostgreSQL operand type"

private def step (s : State) : (cmd : Cmd) → Except Failure {out // Transition s cmd out}
  | .dropOperatorDefinitions g c xs => do
    match bound : xs.mapM (writtenIdentity s) with
    | none => throw (writtenFailure s xs)
    | some ids =>
      let ⟨_,h⟩ ← collect (operator s g c (ids.length > 1)) ids
      return ⟨_,.writtenDrop bound (.dropOperators h)⟩
  | .dropOperators g c xs => do
    let ⟨_,h⟩ ← collect (operator s g c (xs.length > 1)) xs
    return ⟨_,.dropOperators h⟩
  | .dropAggregateDefinitions g c xs => do
    let ⟨_,h⟩ ← collect (writtenAggregate s g c (xs.length > 1)) xs
    return ⟨_,.dropAggregateDefinitions h⟩
  | .dropAggregates g c xs => do
    let ⟨_,h⟩ ← collect (aggregate s g c (xs.length > 1)) xs
    return ⟨_,.dropAggregates h⟩
  | .alter id xs => alterStep s id xs
  | .alterDefinition w => do
    match target : writtenIdentity s w.target with
    | none => throw (writtenFailure s [w.target])
    | some id =>
      match opts : writtenSettings w with
      | some xs =>
        let out ← alterStep s id xs
        return ⟨out.val,.written target opts out.property⟩
      | none =>
        let ⟨_⟩ ← need (accessible s id.ref && s.closedOperators.contains id.ref.name) snapshot
        let some args := operandIds s id | throw outside
        unless (operatorRow s id.ref args).isSome do throw absent
        if w.options.any (fun o => o.value.any (· matches .numeric _)) then
          throw (invalid "postgresql.42601" "Operator option requires a qualified name")
        throw (unsupported "operator_object.setting" "Operator option requires a resolved function name")

def check (input : Option State) (cmd : Cmd) (fuel : Nat := 1024) : Except Failure (Certificate input cmd) := do
  if fuel == 0 then throw exhausted
  match h : input with
  | none => throw snapshot
  | some s =>
    let ⟨valid⟩ ← need (legal s = true) snapshot
    let ⟨out,ht⟩ ← step s cmd
    let ⟨validOut⟩ ← need (legal out = true) snapshot
    return ⟨s,h,valid,out,ht,validOut⟩

end SQLean.OperatorObjectContract
