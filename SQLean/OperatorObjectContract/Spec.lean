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
  /-- Optional closed pg_namespace inventory. usableSchemas alone gives
  positive access, but cannot distinguish absence from denied USAGE. -/
  schemas? : Option (List Name) := none
  deriving BEq, DecidableEq, Repr, Inhabited

private def namespacesAgree (s : State) : Bool :=
  s.schemas?.all fun names =>
    names.Nodup && names.all ConversionContract.nameOk && names.contains "pg_catalog" &&
    (s.ownedSchemas ++ s.catalog.usableSchemas).all names.contains &&
    s.operators.all (fun op => names.contains op.schema) &&
    s.catalog.types.all (fun t => names.contains t.schema) &&
    s.catalog.functions.all (fun p => names.contains p.schema) &&
    s.catalog.identityScope?.all (fun scope => scope.anchors.all (fun a => names.contains a.schema))

private def objects (s : State) := namespacesAgree s && s.closedOperators.all ConversionContract.nameOk &&
  (s.operators.map (·.oid)).Nodup && (s.operators.map (fun o => (o.schema,o.name,o.left,o.right))).Nodup &&
  (s.aggregates.map (·.oid)).Nodup && s.operators.all (fun o => ConversionContract.oidOk o.oid &&
    o.right > 0 && (o.commutator == 0 || s.operators.any (fun other => other.oid == o.commutator && other.commutator == o.oid)) &&
    (o.negator == 0 || s.operators.any (fun other => other.oid == o.negator && other.negator == o.oid))) &&
  s.aggregates.all (fun a => ["n","o","h"].contains a.kind &&
    s.catalog.functions.any (fun p => p.kind == "a" && p.oid == a.oid && a.directCount ≤ p.args.length)) &&
  s.catalog.functions.all (fun f => f.kind != "a" || s.aggregates.any (·.oid == f.oid))

def legal (s : State) := ConversionContract.legal s.catalog && objects s

/-- DROP resolves complete signatures in the caller's search path.
Other commands retain the catalog-first lookup requirement. -/
def legalFor (s : State) (cmd : Cmd) : Bool :=
  if s.catalog.searchPath == ["public","pg_catalog"] then
    match cmd with
    | .dropOperators .. | .dropOperatorDefinitions .. | .dropAggregates .. | .dropAggregateDefinitions .. =>
      ConversionContract.wellFormedInventory s.catalog && objects s
    | _ => false
  else legal s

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

/-- The simple and full operator parsers share the same deletion judgment. -/
def asWritten (id : OperatorIdentity DataType) : WrittenOperatorIdentity :=
  let wrap := fun t => RoutineTargetType.named ⟨t,false,false,[]⟩
  ⟨id.ref.schema.toList ++ [id.ref.name],id.left.map wrap,id.right.map wrap⟩

/-- Explicit namespace lookup for DROP. Alias expansion of pg_temp
requires a session binding distinct from the pg_namespace inventory. -/
private def namespaceExists (s : State) (schema : Option Name) : ConversionContract.Lookup Bool := do
  let some ns := schema | return true
  if ns == "pg_temp" then throw .outside
  if s.catalog.usableSchemas.contains ns then return true
  let some names := s.schemas? | throw .outside
  if names.contains ns then throw (.sql "42501")
  return false

/-- Schema access precedes the type lookup. For a qualified type whose
namespace is missing, no type-name inventory is required. Cross-database
names and anchored references retain the ordinary resolver. -/
private def argumentType (s : State) (t : RoutineTargetType) : ConversionContract.Lookup Nat := do
  match t with
  | .named n | .modified n _ [] =>
    if let some (ns,_) := ConversionContract.typeName n.base.name.scalarBase then
      unless ← namespaceExists s ns do throw (.sql "3F000")
  | _ => pure ()
  return (← ConversionContract.resolveType s.catalog t).oid

/-- LookupOperNameTypeNames represents a missing operand as InvalidOid under
IF EXISTS. In particular a missing left type can select a real prefix operator.
A supplied, incomplete operand inventory cannot establish that absence. -/
private def operand (s : State) (guarded : Bool) (arg : Option RoutineTargetType) :
    ConversionContract.Lookup Nat := do
  let some t := arg | return 0
  match argumentType s t with
  | .error (.sql code) =>
    if guarded && ["42704","3F000"].contains code then return 0
    throw (.sql code)
  | result => result

private def dropIdentity (s : State) (guarded : Bool) (id : WrittenOperatorIdentity) :
    ConversionContract.Lookup (Option Row) := do
  let left ← operand s guarded id.left
  let right ← operand s guarded id.right
  let ref : OpMemberRef ← match id.path with
    | [op] => pure ⟨none,op⟩
    | [ns,op] => pure ⟨some ns,op⟩
    | [db,ns,op] => do
      let some scope := s.catalog.identityScope? | throw .outside
      unless scope.database == db do throw (.sql "0A000")
      pure ⟨some ns,op⟩
    | _ => throw (.sql "42601")
  -- LookupOperName permits a missing namespace but still checks USAGE
  -- before classifying the signature as postfix.
  let present ← namespaceExists s ref.schema
  -- The parser admits postfix signatures. PostgreSQL 16 has no such
  -- catalog rows. Lookup reports a syntax error unless missing_ok is set.
  if right == 0 then
    if guarded then return none
    throw (.sql "42601")
  unless present do
    if guarded then return none
    throw (.sql "42883")
  unless s.closedOperators.contains ref.name do throw .outside
  if ref.schema.isNone && s.catalog.searchPath.any (·.startsWith "pg_temp_") then throw .outside
  let some row := operatorRow s ref (left,right) |
    if guarded then return none else throw (.sql "42883")
  unless row.owned || s.ownedSchemas.contains row.schema do throw (.sql "42501")
  return some row

/-- Resolve and authorize the entire list before checking deletion constraints.
pg_operator OIDs below FirstUnpinnedObjectId are protected, independently of
CASCADE. The dependency flag alone does not describe a cascade or joint drop. -/
def operatorRemoval (s : State) (guarded cascade : Bool) (xs : List WrittenOperatorIdentity) :
    ConversionContract.Lookup State := do
  let rows := (← xs.mapM (dropIdentity s guarded)).reduceOption
  if rows.any (fun r => r.protectedObject && r.schema == "pg_catalog" && r.oid < 12000) then
    throw (.sql "2BP01")
  if rows.any (fun r => r.protectedObject || (r.schema == "pg_catalog" && r.oid < 12000)) then
    throw .outside
  if rows.any (·.dependents) then
    if cascade || (rows.map (·.oid)).eraseDups.length > 1 then throw .outside
    throw (.sql "2BP01")
  return removeOps s (rows.map (·.oid))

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

def asWrittenAggregate (id : AggregateIdentity DataType) : WrittenAggregateIdentity :=
  let wrap := fun (t : DataType) => RoutineTargetArg.mk none .unspecified (.named ⟨t,false,false,[]⟩)
  ⟨id.ref.schema.toList ++ [id.ref.name],id.direct.map wrap,id.ordered.map (·.map wrap)⟩

/-- LookupFuncWithArgs resolves input OIDs before looking up the qualified
aggregate name. Missing argument types end the search immediately, even
when later arguments or the aggregate name refer to inaccessible schemas.
The grammar collapses the repeated VARIADIC argument at the ORDER BY boundary. -/
def aggregateLookup (s : State) (w : WrittenAggregateIdentity) :
    ConversionContract.Lookup ConversionContract.Proc := do
  let ordered := if w.direct.getLast?.any (·.mode == .variadic) then [] else w.ordered.getD []
  let inputs := (w.direct ++ ordered).filter (·.mode != .output)
  unless inputs.length ≤ 100 do throw (.sql "54023")
  let args ← inputs.mapM fun a => argumentType s a.type
  let ref : OpMemberRef ← match w.path with
    | [name] => pure ⟨none,name⟩
    | [ns,name] => pure ⟨some ns,name⟩
    | [db,ns,name] => do
      let some scope := s.catalog.identityScope? | throw .outside
      unless scope.database == db do throw (.sql "0A000")
      pure ⟨some ns,name⟩
    | _ => throw .outside
  unless ← namespaceExists s ref.schema do throw (.sql "3F000")
  unless s.catalog.closedFunctions.contains ref.name do throw .outside
  if ref.schema.isNone && s.catalog.searchPath.any (·.startsWith "pg_temp_") then throw .outside
  let some p := procRow s ref args | throw (.sql "42883")
  unless p.kind == "a" do throw (.sql "42809")
  return p

def resolveAggregateIdentity (s : State) (guarded : Bool) (w : WrittenAggregateIdentity) :
    ConversionContract.Lookup (Option ConversionContract.Proc) :=
  match aggregateLookup s w with
  | .error (.sql code) =>
    if guarded && ["42704","3F000","42883"].contains code then .ok none else .error (.sql code)
  | .error .outside => .error .outside
  | .ok p => .ok (some p)

inductive DropWrittenAggregate (s : State) (guarded : Bool) (w : WrittenAggregateIdentity) : Option Nat → Prop where
  | skip (absent : resolveAggregateIdentity s guarded w = .ok none) : DropWrittenAggregate s guarded w none
  | bound (found : resolveAggregateIdentity s guarded w = .ok (some p))
      (metadata : s.aggregates.find? (·.oid == p.oid) = some a) (owner : p.owned || s.ownedSchemas.contains p.schema)
      (clear : !a.protectedObject && !a.dependents && !p.pinned) : DropWrittenAggregate s guarded w (some p.oid)

abbrev DropAggregate (s : State) (guarded : Bool) (id : AggregateIdentity DataType) :=
  DropWrittenAggregate s guarded (asWrittenAggregate id)

/-- Skipping an aggregate requires a guard and concrete absence evidence.
In particular, neither a permission error nor incomplete facts permit a skip. -/
theorem aggregate_skip_iff {s : State} {g : Bool} {w : WrittenAggregateIdentity} :
    DropWrittenAggregate s g w none ↔
    g = true ∧ ∃ code, aggregateLookup s w = .error (.sql code) ∧
      ["42704","3F000","42883"].contains code = true := by
  constructor
  · intro h
    cases h with
    | skip absent =>
      cases e : aggregateLookup s w with
      | ok p => simp [resolveAggregateIdentity,e] at absent
      | error issue =>
        cases issue with
        | outside => simp [resolveAggregateIdentity,e] at absent
        | sql code =>
          simp only [resolveAggregateIdentity,e] at absent
          split at absent
          · rename_i test
            have both := Bool.and_eq_true_iff.mp test
            exact ⟨both.1,code,rfl,both.2⟩
          · contradiction
  · rintro ⟨rfl,code,missing,allowed⟩
    apply DropWrittenAggregate.skip
    simp only [resolveAggregateIdentity,missing,allowed,Bool.true_and,↓reduceIte]

theorem noAggregateDrop {s : State} {g : Bool} {w : WrittenAggregateIdentity}
    (failed : resolveAggregateIdentity s g w = .error issue) :
    ¬ DropWrittenAggregate s g w out := by
  intro h
  cases h with
  | skip absent => rw [failed] at absent; contradiction
  | bound found => rw [failed] at found; contradiction

inductive Transition (s : State) : Cmd → State → Prop where
  | dropAggregateDefinitions (rows : ResolvedList (DropWrittenAggregate s guarded) targets ids) :
      Transition s (.dropAggregateDefinitions guarded cascade targets) (removeAggs s ids.reduceOption)
  | writtenDrop (step : operatorRemoval s g c targets = .ok out) :
      Transition s (.dropOperatorDefinitions g c targets) out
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
  | dropOperators (step : operatorRemoval s g c (targets.map asWritten) = .ok out) :
      Transition s (.dropOperators g c targets) out
  | dropAggregates (rows : ResolvedList (DropAggregate s guarded) targets ids) :
      Transition s (.dropAggregates guarded cascade targets) (removeAggs s ids.reduceOption)

theorem noWrittenDrop (failure : operatorRemoval s g c targets = .error (.sql code)) :
    ¬ Transition s (.dropOperatorDefinitions g c targets) out := by
  intro h
  cases h with
  | writtenDrop step => rw [failure] at step; contradiction

theorem noDropOperators {targets : List (OperatorIdentity DataType)}
    (failure : operatorRemoval s g c (targets.map asWritten) = .error (.sql code)) :
    ¬ Transition s (.dropOperators g c targets) out := by
  intro h
  cases h with
  | dropOperators step => rw [failure] at step; contradiction

structure Certificate (input : Option State) (cmd : Cmd) where
  before : State
  supplied : input = some before
  inputValid : legalFor before cmd = true
  after : State
  step : Transition before cmd after
  outputValid : legalFor after cmd = true

/-- The grammar permits a missing right operand. In PostgreSQL 16 a
postfix operator cannot have a registered identity. IF EXISTS can skip
the lookup. Operand or namespace checks may still report an earlier error. -/
def containsPostfix (xs : List WrittenOperatorIdentity) : Bool :=
  xs.any fun id => id.right.isNone

def postfixConflict : Cmd → Bool
  | .dropOperatorDefinitions g _ xs => !g && containsPostfix xs
  | .dropOperators g _ xs => !g && containsPostfix (xs.map asWritten)
  | _ => false

private theorem resolved_right {id : WrittenOperatorIdentity} (ok : dropIdentity s false id = .ok found) :
    id.right.isNone = false := by
  cases id with
  | mk path left right =>
    cases right with
    | some => rfl
    | none =>
      have absent : operand s false none = .ok 0 := rfl
      simp only [dropIdentity, absent, Bind.bind, Except.bind, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte] at ok
      repeat' first | contradiction | split at ok

private theorem resolved_list (xs : List WrittenOperatorIdentity)
    (ok : xs.mapM (dropIdentity s false) = .ok rows) : containsPostfix xs = false := by
  induction xs generalizing rows with
  | nil => rfl
  | cons x xs ih =>
    cases one : dropIdentity s false x with
    | error => simp [List.mapM_cons, one, Bind.bind, Except.bind] at ok
    | ok head =>
      cases tail : xs.mapM (dropIdentity s false) with
      | error => simp [List.mapM_cons, one, tail, Bind.bind, Except.bind] at ok
      | ok rest =>
        have h := ih tail
        simp only [containsPostfix, List.any_cons, resolved_right one, Bool.false_or] at *
        exact h

private theorem postfix_ok (ok : operatorRemoval s g c xs = .ok out) :
    (!g && containsPostfix xs) = false := by
  cases g
  case true => rfl
  cases h : xs.mapM (dropIdentity s false) with
  | error => simp [operatorRemoval, h, Bind.bind, Except.bind] at ok
  | ok rows => exact resolved_list xs h

theorem noPostfix {cmd : Cmd} (bad : postfixConflict cmd = true) :
    ¬ Nonempty (Certificate input cmd) := by
  rintro ⟨cert⟩
  obtain ⟨before,_,_,after,step,_⟩ := cert
  cases step with
  | writtenDrop step | dropOperators step => exact Bool.noConfusion (bad.symm.trans (postfix_ok step))
  | _ => contradiction

end SQLean.OperatorObjectContract
