import SQLean.ConstraintActions
import SQLean.ConversionContract.Spec
import SQLean.SelectContract.Spec

namespace SQLean.TriggerContract
open Advanced SelectContract

def profileName := "sqlean-pg16-create-trigger-v0.1"

structure Target where
  schema : Name
  name : Name
  kind : String
  privilege : Bool
  systemProtected : Bool
  child : Bool
  hasPartitions : Bool
  /-- Positive physical attnums in order, including placeholders for dropped columns. -/
  attributes : List (Option Name)
  generated : List Name
  constraints : List Name
  deriving Repr, BEq, Inhabited

structure Existing where
  schema : Name
  relation : Name
  name : Name
  internal : Bool
  clone : Bool
  constraint : Bool
  deriving Repr, BEq, Inhabited

structure State where
  database : Name
  searchPath : List Name
  usableSchemas : List Name
  targets : List Target
  closedFunctions : List Name
  functions : List ConversionContract.Proc
  triggers : List Existing
  deriving Repr, BEq, Inhabited

def legal (ts : Catalog) (s : State) : Bool :=
  !s.database.isEmpty && s.searchPath.Nodup && s.searchPath.all s.usableSchemas.contains &&
  (s.targets.map fun t => (t.schema,t.name)).Nodup && s.targets.all (fun t =>
    t.generated.Nodup && t.generated.all (t.attributes.contains ∘ some) && t.constraints.Nodup &&
    ts.any fun r => r.name == t.name && r.schema == some t.schema && r.columns.map Column.name == t.attributes.reduceOption) &&
  s.closedFunctions.Nodup && (s.functions.map fun f => (f.schema,f.name,f.args)).Nodup &&
  (s.functions.map (·.oid)).Nodup && s.functions.all (fun f => f.oid > 0 && s.closedFunctions.contains f.name) &&
  (s.triggers.map fun x => (x.schema,x.relation,x.name)).Nodup

inductive Error where
  | syntax | privilege | feature | kind | definition | unknownFunction | duplicate | column | duplicateColumn | args | outside
  deriving Repr, BEq

def resolve (s : State) (r : ConstraintRef) : Except Error Target := do
  unless r.database.all (· == s.database) && r.schema.all s.usableSchemas.contains do throw .outside
  let path := (r.schema.map List.singleton).getD s.searchPath
  let some t := path.findSome? (fun ns => s.targets.find? fun t => t.schema == ns && t.name == r.name) | throw .outside
  return t

def eventBit : TriggerEvent → Nat
  | .insert => 4 | .delete => 8 | .update _ => 16 | .truncate => 32

def columnNames (c : TriggerDefinition) := c.events.flatMap fun e => match e with
  | .update ns => ns | _ => []

def syntactic (c : TriggerDefinition) : Except Error Unit := do
  unless !c.events.isEmpty && (c.events.map eventBit).Nodup do throw .syntax
  let a := c.attributes
  if ConstraintActions.conflicts a then throw .syntax
  if c.constraint then
    if c.replace then throw .feature
    unless c.timing == .after && c.rowLevel && c.transitions.isEmpty do throw .syntax
  else unless c.fromRelation.isNone && c.attributes.isEmpty do throw .syntax
  if a.contains .notValid || a.contains .noInherit then throw .feature

def actionError (c : TriggerDefinition) : Option String :=
  match syntactic c with
  | .error .syntax => some "42601"
  | .error .feature => some "0A000"
  | _ => none

private def targetObjects (s : State) (c : TriggerDefinition) : Except Error (Target × Option Target) := do
  let t ← resolve s c.relation
  let instead := c.timing == .insteadOf
  let trunc := c.events.contains .truncate
  match t.kind with
  | "r" | "p" | "f" =>
    if instead || (t.kind == "f" && c.constraint) then throw .kind
    if t.kind == "p" && c.rowLevel && !c.transitions.isEmpty then throw .feature
  | "v" => if (c.rowLevel && !instead) || trunc then throw .kind
  | _ => throw .kind
  if t.systemProtected then throw .privilege
  let ref ← c.fromRelation.mapM (resolve s)
  unless t.privilege && ref.all (·.privilege) do throw .privilege
  return (t,ref)

def incompatibleTiming (c : TriggerDefinition) : Bool :=
  (c.events.contains .truncate && c.rowLevel) ||
    (c.timing == .insteadOf && (!c.rowLevel || c.condition.isSome || !(columnNames c).isEmpty))

/-- Check the target-specific restrictions in PostgreSQL order before
enforcing event, timing and UPDATE OF restrictions on each transition table. -/
def transitionRules (c : TriggerDefinition) (x : TriggerTransition) : Option Error := Id.run do
  if c.timing != .after then return some .definition
  if c.events.contains .truncate || c.events.length != 1 || !(columnNames c).isEmpty then return some .feature
  if x.old && c.events.contains .insert || !x.old && c.events.contains .delete then return some .definition
  return none

private def checkTransitions (c : TriggerDefinition) (t : Target) : List TriggerTransition → Option Error
  | [] => none
  | x :: xs =>
    if !x.table then some .feature
    else if ["v","f"].contains t.kind then some .kind
    else if t.child && c.rowLevel then some .feature
    else match transitionRules c x with
      | some e => some e
      | none => checkTransitions c t xs

def badTransition (c : TriggerDefinition) (x : TriggerTransition) : Bool :=
  !x.table || (transitionRules c x).isSome

def uniqueTransitions (c : TriggerDefinition) : Bool :=
  (c.transitions.map (·.name)).Nodup && (c.transitions.map (·.old)).Nodup

def targets (s : State) (c : TriggerDefinition) : Except Error (Target × Option Target) :=
  match targetObjects s c with
  | .error e => .error e
  | .ok (t,ref) =>
    if incompatibleTiming c then .error .feature
    else match checkTransitions c t c.transitions with
      | some e => .error e
      | none =>
        if !uniqueTransitions c then .error .definition
        else if t.hasPartitions && c.rowLevel then .error .outside
        else .ok (t,ref)

/-- Both the firing relation and any relation named in FROM have to resolve. -/
inductive RequiredTarget (c : TriggerDefinition) : ConstraintRef → Prop where
  | firing : RequiredTarget c c.relation
  | referenced : c.fromRelation = some r → RequiredTarget c r

private theorem requiredResolution {s c pair r} (ok : targets s c = .ok pair)
    (req : RequiredTarget c r) : ∃ t, resolve s r = .ok t := by
  cases step : targetObjects s c with
  | error _ => simp [targets,step] at ok
  | ok p =>
    cases first : resolve s c.relation with
    | error _ => simp [targetObjects,first,Bind.bind,Except.bind] at step
    | ok t =>
      cases req with
      | firing => exact ⟨t,first⟩
      | referenced present =>
        cases other : resolve s r with
        | ok ref => exact ⟨ref,rfl⟩
        | error e =>
          have miss : c.fromRelation.mapM (resolve s) = .error e := by
            simp [present,Option.mapM,other]
            rfl
          simp [targetObjects,first,miss,Bind.bind,Except.bind] at step
          split at step <;> repeat' first | contradiction | split at step

theorem requiredTarget {s c pair r} (ok : targets s c = .ok pair)
    (req : RequiredTarget c r) :
    ∃ t ∈ s.targets, t.name = r.name ∧ t.schema ∈ (r.schema.map List.singleton).getD s.searchPath := by
  obtain ⟨t,found⟩ := requiredResolution ok req
  unfold resolve at found
  split at found
  · dsimp only at found
    split at found
    · rename_i hit
      obtain ⟨_,ns,_,visible,selected,_⟩ := List.findSome?_eq_some_iff.mp hit
      have matchKey := List.find?_some selected
      simp only [Bool.and_eq_true,beq_iff_eq] at matchKey
      exact ⟨_,List.mem_of_find?_eq_some selected,matchKey.2,by simp [matchKey.1,visible]⟩
    · contradiction
  · contradiction

private theorem checkedTransitions {c t xs} (h : checkTransitions c t xs = none) :
    xs.any (badTransition c) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [checkTransitions] at h
    split at h
    · contradiction
    rename_i table
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i eligible
    simp [badTransition,table,eligible,ih h]

theorem targetRules {s c out} (h : targets s c = .ok out) :
    incompatibleTiming c = false ∧ c.transitions.any (badTransition c) = false ∧ uniqueTransitions c = true := by
  unfold targets at h
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i timing
  split at h
  · contradiction
  rename_i aliases
  split at h
  · contradiction
  rename_i unique
  exact ⟨by simpa using timing,checkedTransitions aliases,by simpa using unique⟩

def qualifiedRows (cols : List OutputColumn) := (Scope.ofOutput "old" cols).append (Scope.ofOutput "new" cols)

def permittedRows (c : TriggerDefinition) (t : Target) (cols : List OutputColumn) : Scope := Id.run do
  let old := if c.rowLevel && !c.events.contains .insert then Scope.ofOutput "old" cols else Scope.empty
  let newCols := if c.timing == .before then cols.filter (fun x => !t.generated.contains x.name) else cols
  let newScope := if c.rowLevel && !c.events.contains .delete then Scope.ofOutput "new" newCols else Scope.empty
  return old.append newScope

def wholeRowsAllowed (c : TriggerDefinition) (t : Target) :=
  c.rowLevel && !c.events.contains .insert && !c.events.contains .delete &&
  (c.timing != .before || t.generated.isEmpty)

def wholeRowAllowed (c : TriggerDefinition) (t : Target) (old : Bool) := c.rowLevel &&
  (if old then !c.events.contains .insert else !c.events.contains .delete && (c.timing != .before || t.generated.isEmpty))

inductive WhenValid (p : Profile) (c : TriggerDefinition) (t : Target) (cols : List OutputColumn) : Option TriggerWhen → Prop where
  | absent : WhenValid p c t cols none
  | expression (full : PredicateValidCore NoSubqueries p [] [] (qualifiedRows cols) (some e) [])
      (allowed : PredicateValidCore NoSubqueries p [] [] (permittedRows c t cols) (some e) []) :
      WhenValid p c t cols (some (.expression e))
  | rowNull (allowed : wholeRowAllowed c t old = true) : WhenValid p c t cols (some (.rowNull old neg))
  | rows (allowed : wholeRowsAllowed c t = true) : WhenValid p c t cols (some (.compareRows order neg))

/-- The projected pg_trigger row and referenced identities. Replacement retains the
    existing trigger identity. The condition is independently certified on the AST. -/
structure Descriptor where
  schema : Name
  relation : Name
  name : Name
  handler : Nat
  mask : Nat
  attributes : List Nat
  arguments : List String
  oldTable : Option Name
  newTable : Option Name
  fromRelation : Option (Name × Name)
  constraint : Bool
  deferrable : Bool
  initiallyDeferred : Bool
  hasCondition : Bool
  replaced : Bool
  deriving Repr, BEq, Inhabited

private def resolveHandler (s : State) (c : TriggerDefinition) (t : Target) (ref : Option Target) : Except Error Descriptor := do
  let r := c.function
  unless s.closedFunctions.contains r.name && r.database.all (· == s.database) && r.schema.all s.usableSchemas.contains do throw .outside
  let path := (r.schema.map List.singleton).getD s.searchPath
  let some f := path.findSome? (fun ns => s.functions.find? fun f => f.schema == ns && f.name == r.name && f.args.isEmpty)
    | throw .unknownFunction
  unless f.kind == "f" && !f.setResult do throw .outside
  unless f.executable do throw .privilege
  unless f.result == 2279 do throw .definition
  let prior := s.triggers.find? (fun x => x.schema == t.schema && x.relation == t.name && x.name == c.name)
  if let some x := prior then
    if !c.replace || x.internal || x.clone || x.constraint then throw .duplicate
  if c.constraint && t.constraints.contains c.name then throw .outside
  if c.arguments.length > 32767 then throw .args
  let ns := columnNames c
  let cols ← ns.mapM (fun n => do
    let some i := t.attributes.idxOf? (some n) | throw Error.column
    return i+1)
  let timing := match c.timing with | .before => 2 | .after => 0 | .insteadOf => 64
  let deferred := c.attributes.contains (.initiallyDeferred true)
  return ⟨t.schema,t.name,c.name,f.oid,(c.events.map eventBit).sum + timing + c.rowLevel.toNat,cols,c.arguments,
    (c.transitions.find? (·.old)).map (·.name),(c.transitions.find? (!·.old)).map (·.name),
    ref.map (fun x => (x.schema,x.name)),c.constraint,deferred || c.attributes.contains (.deferrable true),deferred,
    c.condition.isSome,prior.isSome⟩

/-- Lookup failures precede the duplicate-column check. A successful
installation requires distinct source names and physical attribute numbers. -/
def install (s : State) (c : TriggerDefinition) (t : Target) (ref : Option Target) : Except Error Descriptor :=
  match resolveHandler s c t ref with
  | .error e => .error e
  | .ok d =>
    if (columnNames c).Nodup ∧ d.attributes.Nodup then .ok d
    else .error .duplicateColumn

theorem distinctColumns {s c t ref d} (h : install s c t ref = .ok d) :
    (columnNames c).Nodup := by
  unfold install at h
  split at h
  · contradiction
  split at h
  · rename_i ok
    exact ok.1
  · contradiction

structure Certificate (p : Profile) (ts : Catalog) (state : Option State) (c : TriggerDefinition) where
  inventory : State
  target : Target
  referenced : Option Target
  scope : Scope
  descriptor : Descriptor
  supplied : state = some inventory
  environment : WellFormedEnvironment ts [] ∧ SupportedEnvironment ts [] ∧ CollationEnvironment p ts
  consistent : legal ts inventory = true
  parserRules : syntactic c = .ok ()
  checkedTargets : targets inventory c = .ok (target,referenced)
  source : SourceValid p ts [] [] (some (.table target.name none [] (some target.schema))) scope []
  predicate : WhenValid p c target scope.output c.condition
  installed : install inventory c target referenced = .ok descriptor

/-- The target inventory of a registration must agree with the catalog used
to type its expressions, including any referenced relation. -/
theorem Certificate.requiredTable {p ts state c r} (cert : Certificate p ts state c)
    (req : RequiredTarget c r) : ∃ t ∈ ts, t.name = r.name := by
  obtain ⟨obj,mem,named,_⟩ := requiredTarget cert.checkedTargets req
  have ok := cert.consistent
  simp only [legal,Bool.and_eq_true] at ok
  have linked := List.all_eq_true.mp ok.1.1.1.1.1.2 obj mem
  obtain ⟨t,found,info⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp linked).2
  simp only [Bool.and_eq_true,beq_iff_eq] at info
  exact ⟨t,found,info.1.1.trans named⟩

theorem not_certified_of_actionError (err : actionError c = some code) : ¬ Nonempty (Certificate p ts s c) := by
  rintro ⟨cert⟩
  simp [actionError,cert.parserRules] at err

end SQLean.TriggerContract
