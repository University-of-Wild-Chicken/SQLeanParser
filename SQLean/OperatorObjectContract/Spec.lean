import SQLean.SelectContract.Profile
import SQLean.OperatorObjectSyntax
import SQLean.ConversionContract.Spec

namespace SQLean.OperatorObjectContract
open Advanced
abbrev Cmd := WrittenOperatorObjectDDL

def profileName := "sqlean-pg16-operator-aggregate-ddl-v0.1"

structure Row where
  oid : Nat
  schema : Name
  name : Name
  left : Nat
  right : Nat
  result : Nat
  implementation : Nat
  commutator : Nat
  negator : Nat
  restriction : Nat
  joinEstimator : Nat
  canHash : Bool
  canMerge : Bool
  owned : Bool
  protectedObject : Bool
  dependents : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- The corresponding pg_proc row supplies name, owner authority and input types. -/
structure Aggregate where
  oid : Nat
  kind : Name
  directCount : Nat
  protectedObject : Bool
  dependents : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

structure State where
  catalog : ConversionContract.State
  ownedSchemas : List Name
  closedOperators : List Name
  operators : List Row
  aggregates : List Aggregate
  deriving BEq, DecidableEq, Repr, Inhabited

def legal (s : State) := ConversionContract.legal s.catalog && s.closedOperators.all ConversionContract.nameOk &&
  (s.operators.map (·.oid)).Nodup && (s.operators.map (fun o => (o.schema,o.name,o.left,o.right))).Nodup &&
  (s.aggregates.map (·.oid)).Nodup && s.operators.all (fun o => ConversionContract.oidOk o.oid &&
    o.right > 0 && (o.commutator == 0 || s.operators.any (fun other => other.oid == o.commutator && other.commutator == o.oid)) &&
    (o.negator == 0 || s.operators.any (fun other => other.oid == o.negator && other.negator == o.oid))) &&
  s.aggregates.all (fun a => ["n","o","h"].contains a.kind &&
    s.catalog.functions.any (fun p => p.kind == "a" && p.oid == a.oid && a.directCount ≤ p.args.length)) &&
  s.catalog.functions.all (fun f => f.kind != "a" || s.aggregates.any (·.oid == f.oid))

def typeId (s : State) (t : DataType) := (ConversionContract.bindType s.catalog t).map (·.oid)

def operandIds (s : State) (id : OperatorIdentity DataType) : Option (Nat × Nat) := do
  let l ← (id.left.map (typeId s)).getD (some 0)
  let r ← (id.right.map (typeId s)).getD (some 0)
  return (l,r)

def path (s : State) (r : OpMemberRef) := r.schema.map List.singleton |>.getD s.catalog.searchPath

def operatorRow (s : State) (r : OpMemberRef) (args : Nat × Nat) := (path s r).findSome? fun ns =>
  s.operators.find? (fun x => x.schema == ns && x.name == r.name && (x.left,x.right) == args)

def procRow (s : State) (r : OpMemberRef) (args : List Nat) := (path s r).findSome? fun ns =>
  s.catalog.functions.find? (fun p => p.schema == ns && p.name == r.name && p.args == args)

def aggregateArgs (s : State) (id : AggregateIdentity DataType) :=
  (id.direct ++ id.ordered.getD []).mapM (typeId s)

def estimatorCandidates (s : State) (join : Bool) (r : OpMemberRef) :=
  (if join then [[2281,26,2281,21,2281],[2281,26,2281,21]] else [[2281,26,2281,23]]).filterMap (procRow s r)

def accessible (s : State) (r : OpMemberRef) := r.schema.all s.catalog.usableSchemas.contains

def setting (name : Name) (xs : List EstimatorSetting) := (xs.reverse.find? (·.name == name)).map (·.function)

inductive Estimator (s : State) (join : Bool) (old : Nat) : Option (Option OpMemberRef) → Nat → Prop where
  | keep : Estimator s join old none old
  | clear : Estimator s join old (some none) 0
  | apply (access : accessible s ref) (closed : s.catalog.closedFunctions.contains ref.name)
      (exact : estimatorCandidates s join ref = [proc]) (type : proc.result = 701)
      (builtin : proc.schema = "pg_catalog" ∧ proc.oid < 10000 ∧ proc.pinned = true ∧ proc.kind = "f" ∧ proc.setResult = false)
      (execute : proc.executable) : Estimator s join old (some (some ref)) proc.oid

def updateEstimators (s : State) (id restrict join : Nat) := {s with
  operators := s.operators.map (fun (row : Row) =>
    if row.oid == id then {row with restriction := restrict, joinEstimator := join} else row)}

def removeOps (s : State) (ids : List Nat) := {s with
  operators := (s.operators.filter (fun (r : Row) => !ids.contains r.oid)).map (fun (row : Row) =>
    {row with commutator := (if ids.contains row.commutator then 0 else row.commutator), negator := (if ids.contains row.negator then 0 else row.negator)})}

def removeAggs (s : State) (ids : List Nat) := {s with
  aggregates := s.aggregates.filter (fun a => !ids.contains a.oid)
  catalog := {s.catalog with functions := s.catalog.functions.filter (fun p => !ids.contains p.oid)}}

inductive DropOperator (s : State) (guarded : Bool) (id : OperatorIdentity DataType) : Option Nat → Prop where
  | skip (conditional : guarded) (access : accessible s id.ref) (closed : s.closedOperators.contains id.ref.name)
      (typed : operandIds s id = some args) (missing : operatorRow s id.ref args = none) : DropOperator s guarded id none
  | present (access : accessible s id.ref) (closed : s.closedOperators.contains id.ref.name)
      (typed : operandIds s id = some args) (found : operatorRow s id.ref args = some row)
      (auth : row.owned || s.ownedSchemas.contains row.schema)
      (clear : !row.protectedObject && !row.dependents) : DropOperator s guarded id (some row.oid)

inductive DropAggregate (s : State) (guarded : Bool) (id : AggregateIdentity DataType) : Option Nat → Prop where
  | skip (conditional : guarded) (access : accessible s id.ref) (closed : s.catalog.closedFunctions.contains id.ref.name)
      (typed : aggregateArgs s id = some args) (missing : procRow s id.ref args = none) : DropAggregate s guarded id none
  | present (access : accessible s id.ref) (closed : s.catalog.closedFunctions.contains id.ref.name)
      (typed : aggregateArgs s id = some args) (found : procRow s id.ref args = some p)
      (kind : p.kind = "a") (metadata : s.aggregates.find? (·.oid == p.oid) = some a)
      (auth : p.owned || s.ownedSchemas.contains p.schema) (clear : !a.protectedObject && !a.dependents && !p.pinned) :
      DropAggregate s guarded id (some p.oid)

inductive ResolvedList {α β : Type} (P : α → β → Prop) : List α → List β → Prop where
  | nil : ResolvedList P [] []
  | cons (found : P x y) (rest : ResolvedList P xs ys) : ResolvedList P (x :: xs) (y :: ys)

/-- PostgreSQL resolves operator identities by OID. SETOF and declarative
array bounds do not change the chosen argument type. -/
def writtenIdentity (s : State) (id : WrittenOperatorIdentity) : Option (OperatorIdentity DataType) := do
  let ref : OpMemberRef ← match id.path with
    | [op] => pure ⟨none,op⟩
    | [ns,op] => pure ⟨some ns,op⟩
    | [db,ns,op] => do
      guard (s.catalog.identityScope?.any (·.database == db))
      pure ⟨some ns,op⟩
    | _ => none
  let operand := fun (t : RoutineTargetType) => do
    let .named n := t | none
    guard (decide (SelectContract.DataTypeWellFormed n.lookupType))
    let ty := n.lookupType
    return {ty with modifiers := []}
  return ⟨ref, ← id.left.mapM operand, ← id.right.mapM operand⟩

private def optionRef : List Name → Option OpMemberRef
  | [name] => some ⟨none,name⟩
  | [schema,name] => some ⟨some schema,name⟩
  | _ => none

/-- defGetQualifiedName accepts String, List or TypeName and takes a TypeName's
name list without its modifiers. NONE removes the estimator. -/
def writtenSettings (w : WrittenOperatorAlter) : Option (List EstimatorSetting) := w.options.mapM fun o => do
  let some v := o.value | none
  let ref ← match v with
    | .noneKeyword => pure none
    | .name ns => some <$> optionRef ns
    | .operator path => some <$> optionRef path
    | .keyword n =>
      -- SQL type aliases in this slot can have system-qualified parser names.
      -- Use their resolved TypeName below when the parser retained it.
      if ["int","integer","smallint","bigint","real","float","boolean","char","character","varchar","bit","numeric",
          "dec","decimal","time","timestamp","interval","nchar","national"].contains n then none
      else pure (some ⟨none,n⟩)
    | .string n => pure (some ⟨none,n⟩)
    | .typed (.named t) => do
      let (ns,n) ← ConversionContract.typeName t.base.name
      pure (some ⟨ns,n⟩)
    | _ => none
  return ⟨o.name,ref⟩

/-- DROP uses the input OIDs from both halves of an ordered-set declaration.
The grammar collapses the repeated VARIADIC argument at their boundary. -/
def resolveAggregateIdentity (s : State) (guarded : Bool) (w : WrittenAggregateIdentity) :
    ConversionContract.Lookup (Option ConversionContract.Proc) := do
  let ordered := if w.direct.getLast?.any (·.mode == .variadic) then [] else w.ordered.getD []
  let args := w.direct ++ ordered
  let normalized : RoutineTarget := ⟨w.path,some args,[]⟩
  match ConversionContract.resolveFunction s.catalog normalized with
  | .error (.sql code) => if guarded && ["42704","42883"].contains code then return none else throw (.sql code)
  | .error .outside => throw .outside
  | .ok p =>
    unless p.kind == "a" do throw (.sql "42809")
    return some p

inductive DropWrittenAggregate (s : State) (guarded : Bool) (w : WrittenAggregateIdentity) : Option Nat → Prop where
  | skip (absent : resolveAggregateIdentity s guarded w = .ok none) : DropWrittenAggregate s guarded w none
  | bound (found : resolveAggregateIdentity s guarded w = .ok (some p))
      (metadata : s.aggregates.find? (·.oid == p.oid) = some a) (owner : p.owned || s.ownedSchemas.contains p.schema)
      (clear : !a.protectedObject && !a.dependents && !p.pinned) : DropWrittenAggregate s guarded w (some p.oid)

inductive Transition (s : State) : Cmd → State → Prop where
  | dropAggregateDefinitions (rows : ResolvedList (DropWrittenAggregate s guarded) targets ids) :
      Transition s (.dropAggregateDefinitions guarded cascade targets) (removeAggs s ids.reduceOption)
  | writtenDrop {targets : List WrittenOperatorIdentity} (bound : targets.mapM (writtenIdentity s) = some ids)
      (step : Transition s (.dropOperators g c ids) out) : Transition s (.dropOperatorDefinitions g c targets) out
  | written {w : WrittenOperatorAlter} {id : OperatorIdentity DataType} (target : writtenIdentity s w.target = some id) (settings : writtenSettings w = some opts)
      (step : Transition s (.alter id opts) out) : Transition s (.alterDefinition w) out
  | alter {id : OperatorIdentity DataType} (access : accessible s id.ref) (closed : s.closedOperators.contains id.ref.name)
      (typed : operandIds s id = some args) (resolved : operatorRow s id.ref args = some row)
      (editable : row.owned && !row.protectedObject && row.implementation > 0)
      (opts : xs ≠ [] ∧ xs.all (fun x => ["restrict","join"].contains x.name) = true)
      (rest : Estimator s false row.restriction (setting "restrict" xs) a)
      (join : Estimator s true row.joinEstimator (setting "join" xs) b)
      (compatible : (a == 0 || row.result == 16) && (b == 0 || (row.result == 16 && row.left != 0 && row.right != 0))) :
      Transition s (.alter id xs) (updateEstimators s row.oid a b)
  | dropOperators (rows : ResolvedList (DropOperator s guarded) targets ids) :
      Transition s (.dropOperators guarded cascade targets) (removeOps s ids.reduceOption)
  | dropAggregates (rows : ResolvedList (DropAggregate s guarded) targets ids) :
      Transition s (.dropAggregates guarded cascade targets) (removeAggs s ids.reduceOption)

structure Certificate (input : Option State) (cmd : Cmd) where
  before : State
  supplied : input = some before
  inputValid : legal before = true
  after : State
  step : Transition before cmd after
  outputValid : legal after = true
end SQLean.OperatorObjectContract
