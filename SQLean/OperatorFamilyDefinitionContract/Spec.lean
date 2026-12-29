import SQLean.OpFamilyContract.Spec
import SQLean.ConversionContract.Spec

namespace SQLean.OperatorFamilyDefinitionContract
open Advanced
abbrev Key := OpFamilyContract.Key
abbrev Slot := OpFamilyContract.Slot
abbrev Lookup := ConversionContract.Lookup
abbrev Types := ConversionContract.State

def profileName := "sqlean-pg16-operator-family-definitions-v0.1"

/-- The AM handler's IndexAmRoutine descriptor. Signature checks for built-in
btree and hash are selected by the actual AM OID, separately from its callback. -/
structure Method where
  name : Name
  oid : Nat
  kind : String
  strategies : Nat
  support : Nat
  optionsProc : Nat
  orderByOperator : Bool
  storage : Bool
  adjust : String
  deriving Repr, BEq, Inhabited

structure Operator where
  oid : Nat
  schema : Name
  name : Name
  left : Nat
  right : Nat
  result : Nat
  deriving Repr, BEq, Inhabited

structure Family where
  key : Key
  owner : Name
  deriving Repr, BEq, Inhabited

structure ClassRow where
  key : Key
  family : Key
  owner : Name
  input : Nat
  storage : Nat
  isDefault : Bool
  deriving Repr, BEq, Inhabited

structure Member where
  family : Key
  slot : Slot
  object : Nat
  sortFamily : Option Key
  boundClass : Option Key
  hardFamily : Bool
  /-- Object is pinned or internally belongs to an extension in this session. -/
  protectedMember : Bool
  dependents : Bool
  deriving Repr, BEq, Inhabited

structure State where
  actor : Name
  database : Name
  schemas : List Name
  ownedRoles : List Name
  ownedSchemas : List Name
  createSchemas : List Name
  creationSchema : Option Name
  methods : List Method
  closedNames : List Name
  closedOperators : List Name
  operators : List Operator
  defaults : List (Name × Nat)
  families : List Family
  classes : List ClassRow
  members : List Member
  /-- Protected (pinned/extension) and normally dependent objects. The tag denotes a class. -/
  protectedObjects : List (Bool × Key)
  restrictedObjects : List (Bool × Key)
  deriving Repr, BEq, Inhabited

/-- Namespace lookup for operator families and classes only reads this
projection before a type, operator or callable can be consulted. -/
structure NamespaceInventory where
  database : Name
  schemas : List Name
  createSchemas : List Name
  creationSchema : Option Name
  closedNames : List Name
  deriving BEq, Repr, Inhabited

def State.namespaceInventory (s : State) : NamespaceInventory :=
  ⟨s.database,s.schemas,s.createSchemas,s.creationSchema,s.closedNames⟩

def legal (s : State) (c : Types) := ConversionContract.legal c &&
  c.identityScope?.all (·.database == s.database) && c.usableSchemas.all s.schemas.contains &&
  s.ownedSchemas.all s.schemas.contains && s.createSchemas.all s.schemas.contains && s.creationSchema.all s.schemas.contains &&
  (s.actor :: s.database :: s.schemas ++ s.closedNames ++ s.closedOperators).all ConversionContract.nameOk &&
  (s.methods.map (·.name)).Nodup && (s.methods.map (·.oid)).Nodup && s.methods.all (fun m =>
    ConversionContract.oidOk m.oid && ["i","t"].contains m.kind && m.strategies ≤ 32767 &&
    m.support ≤ 32767 && m.optionsProc ≤ m.support && ["btree","hash","gist","gin","spgist","none","unmodeled"].contains m.adjust) &&
  (s.operators.map (·.oid)).Nodup && (s.operators.map (fun o => (o.schema,o.name,o.left,o.right))).Nodup &&
  s.operators.all (fun o => ConversionContract.oidOk o.oid && ConversionContract.oidOk o.result && s.schemas.contains o.schema) &&
  (s.families.map (·.key)).Nodup && (s.classes.map (·.key)).Nodup && s.defaults.Nodup &&
  (s.members.map (fun m => (m.family,m.slot))).Nodup &&
  s.families.all (fun f => s.schemas.contains f.key.schema && s.methods.any (·.name == f.key.method)) &&
  s.classes.all (fun cl => cl.key.method == cl.family.method && s.families.any (·.key == cl.family) &&
    (!cl.isDefault || s.defaults.contains (cl.key.method,cl.input))) &&
  s.members.all (fun m => s.families.any (·.key == m.family) && m.boundClass.all (fun k =>
    s.classes.any (fun cl => cl.key == k && cl.family == m.family)))

private def ensure (yes : Bool) (code : String) : Lookup Unit := unless yes do throw (.sql code)
private def within (yes : Bool) : Lookup Unit := unless yes do throw .outside

private def split (s : NamespaceInventory) (xs : List Name) : Lookup (Option Name × Name) := do
  match xs with
  | [n] => return (none,n)
  | [ns,n] => return (some ns,n)
  | [db,ns,n] => ensure (s.database == db) "0A000"; return (some ns,n)
  | _ => throw (.sql "42601")

private def typeId (c : Types) (t : RoutineTargetType) : Lookup Nat := return (← ConversionContract.resolveType c t).oid
private def associated (c : Types) (ts : List RoutineTargetType) : Lookup (Nat × Nat) := do
  match ts with
  | [t] => let i ← typeId c t; return (i,i)
  | l :: r :: rest =>
    let pair := (← typeId c l,← typeId c r)
    ensure rest.isEmpty "42601"
    return pair
  | [] => throw .outside

private def destination (s : NamespaceInventory) (method : Name) (xs : List Name) : Lookup Key := do
  let (ns,n) ← split s xs
  let some schema := ns <|> s.creationSchema | throw (.sql "3F000")
  ensure (s.schemas.contains schema) "3F000"
  ensure (s.createSchemas.contains schema) "42501"
  within (s.closedNames.contains n && !schema.startsWith "pg_temp_")
  return ⟨schema,n,method⟩

private def search (s : State) (c : Types) (ns : Option Name) : Lookup (List Name) := do
  if let some schema := ns then
    ensure (s.schemas.contains schema) "3F000"
    ensure (c.usableSchemas.contains schema) "42501"
    return [schema]
  within (!c.searchPath.any (·.startsWith "pg_temp_"))
  return c.searchPath

private def lookupFamily (s : State) (c : Types) (method : Name) (xs : List Name) : Lookup Key := do
  let (ns,n) ← split s.namespaceInventory xs
  let path ← search s c ns
  within (s.closedNames.contains n)
  let some key := path.map (fun a => OpFamilyContract.Key.mk a n method) |>.find?
    (fun k => s.families.any (·.key == k)) | throw (.sql "42704")
  return key

private def lookupMethod (s : State) (name : Name) : Lookup Method := do
  let some m := s.methods.find? (·.name == name) | throw (.sql "42704")
  ensure (m.kind == "i") "55000"
  return m

private def number (m : Method) (fn : Bool) (n : Nat) : Lookup Unit :=
  ensure (0 < n && n ≤ (if fn then m.support else if m.strategies == 0 then 32767 else m.strategies)) "42P17"

private def operatorMember (s : State) (c : Types) (family : Key) (m : Method) (input : Option Nat) (n : Nat)
    (path : List Name) (arguments : Option (Option RoutineTargetType × Option RoutineTargetType))
    (sort : Option (List Name)) : Lookup Member := do
  number m false n
  let (l,r) ← match arguments with
    | some (a,b) => do
      let left ← a.mapM (typeId c)
      let right ← b.mapM (typeId c)
      pure (left.getD 0,right.getD 0)
    | none => do
      let some i := input | throw (.sql "42601")
      pure (i,i)
  ensure (r != 0) "42601"
  let (ns,name) ← split s.namespaceInventory path
  let schemas ← search s c ns
  within (s.closedOperators.contains name)
  let some op := schemas.findSome? (fun schema => s.operators.find? (fun o =>
    o.schema == schema && o.name == name && o.left == l && o.right == r)) | throw (.sql "42883")
  let order ← sort.mapM (lookupFamily s c "btree")
  ensure (l != 0 && r != 0 && (if order.isSome then m.orderByOperator else op.result == 16)) "42P17"
  return ⟨family,⟨false,n,l,r⟩,op.oid,order,none,false,false,false⟩

private def procTypes (m : Method) (input : Option Nat) (n : Nat) (p : ConversionContract.Proc)
    (explicit : Option (Nat × Nat)) : Lookup (Nat × Nat) := do
  let mut inferred := none
  if n == m.optionsProc then
    ensure (explicit.all (fun (l,r) => l == r && input.all (· == l)) && p.args == [2281] && p.result == 2278) "42P17"
  else if m.oid == 403 then
    match n with
    | 1 => ensure (p.args.length == 2 && p.result == 23) "42P17"; inferred := p.args[0]?.bind fun l => p.args[1]?.map (l,·)
    | 2 => ensure (p.args == [2281] && p.result == 2278) "42P17"
    | 3 => ensure (p.args.length == 5 && p.result == 16) "42P17"; inferred := p.args[0]?.bind fun l => p.args[2]?.map (l,·)
    | 4 => ensure (p.args.length == 1 && p.result == 16 && explicit.all (fun (l,r) => l == r)) "42P17"
    | _ => throw .outside
  else if m.oid == 405 then
    ensure ((n == 1 && p.args.length == 1 && p.result == 23) || (n == 2 && p.args.length == 2 && p.result == 20)) "42P17"
    inferred := p.args.head?.map fun i => (i,i)
  let some ids := explicit <|> inferred <|> input.map (fun i => (i,i)) | throw (.sql "42P17")
  return ids

private def collectMembers (s : State) (c : Types) (f : Key) (m : Method) (input : Option Nat)
    (storage : Option Nat) (entries : List Member) :
    List OperatorFamilyMember → Lookup (Nat × List Member)
  | [] => do
    let physical := if input == storage then 0 else storage.getD 0
    ensure (physical == 0 || m.storage) "42P17"
    return (physical,entries)
  | .storage t :: rest => do
    ensure input.isSome "42601"
    ensure storage.isNone "42P17"
    let oid ← typeId c t
    collectMembers s c f m input (some oid) entries rest
  | .operator n op args sort :: rest => do
    let entry ← operatorMember s c f m input n op args sort
    ensure (!entries.any (fun old => old.slot == entry.slot)) "42P17"
    collectMembers s c f m input storage (entries ++ [entry]) rest
  | .support n types fn :: rest => do
    number m true n
    let p ← ConversionContract.resolveFunction c fn
    let (l,r) ← procTypes m input n p (← types.mapM (associated c))
    let entry := Member.mk f ⟨true,n,l,r⟩ p.oid none none false false false
    ensure (!entries.any (fun old => old.slot == entry.slot)) "42P17"
    collectMembers s c f m input storage (entries ++ [entry]) rest

private def bindMembers (s : State) (c : Types) (f : Key) (m : Method) (input : Option Nat)
    (items : List OperatorFamilyMember) : Lookup (Nat × List Member) :=
  collectMembers s c f m input none [] items

private def addMembers (s : State) (family : Key) (m : Method) (creating : Option ClassRow) (rows : List Member) : Lookup State := do
  let mut entries := s.members
  for row in rows.filter (!·.slot.isFunction) ++ rows.filter (·.slot.isFunction) do
    let slot := row.slot
    let mut bound := creating.map (·.key)
    let mut hardFamily := false
    if ["btree","hash"].contains m.adjust then
      if slot.left != slot.right || (slot.isFunction && slot.number != 1) then bound := none
      else if !creating.any (·.input == slot.left) then
        let stockOid := if m.adjust == "btree" then 403 else 405
        let candidates := s.classes.filter (fun cl => m.oid == stockOid && cl.family == family && cl.input == slot.left)
        within (candidates.length ≤ 1)
        bound := candidates.head?.map (·.key)
    else if ["gist","gin","spgist"].contains m.adjust then
      let required := match m.adjust with
        | "gist" => [1,2,5,6,7] | "gin" => [2,3] | _ => [1,2,3,4,5]
      if slot.isFunction && required.contains slot.number then hardFamily := creating.isNone
      else bound := none
    else within (m.adjust == "none")
    ensure (!entries.any (fun e => e.family == family && e.slot == slot)) (if creating.isNone then "42710" else "23505")
    ensure (slot.isFunction || !entries.any (fun e => e.family == family && !e.slot.isFunction &&
      e.object == row.object && e.sortFamily.isSome == row.sortFamily.isSome)) "23505"
    entries := entries ++ [{row with boundClass := bound, hardFamily}]
  return {s with members := entries}

private def removeMembers (s : State) (c : Types) (f : Key) (m : Method) (items : List (DropFamilyItem RoutineTargetType)) : Lookup State := do
  let mut slots : List Slot := []
  for x in items do
    number m x.isFunction x.number
    let (l,r) ← associated c x.types
    let slot : Slot := ⟨x.isFunction,x.number,l,r⟩
    ensure (!slots.contains slot) "42P17"
    slots := slots ++ [slot]
  let mut members := s.members
  for slot in slots.filter (!·.isFunction) ++ slots.filter (·.isFunction) do
    let some row := members.find? (fun x => x.family == f && x.slot == slot) | throw (.sql "42704")
    ensure (row.boundClass.isNone && !row.hardFamily && !row.protectedMember && !row.dependents) "2BP01"
    members := members.filter (fun x => !(x.family == f && x.slot == slot))
  return {s with members}

private def dropObject (s : State) (c : Types) (method : Name) (path : List Name)
    (isClass guarded cascade : Bool) : Lookup State := do
  let _ ← lookupMethod s method
  let (ns,n) ← split s.namespaceInventory path
  if guarded && ns.any (!s.schemas.contains ·) then return s
  let schemas ← search s c ns
  within (s.closedNames.contains n)
  let keys := if isClass then s.classes.map (·.key) else s.families.map (·.key)
  let some k := schemas.map (fun schema => OpFamilyContract.Key.mk schema n method) |>.find? keys.contains
    | if guarded then return s else throw (.sql "42704")
  let owner := if isClass then (s.classes.find? (·.key == k)).map (·.owner)
    else (s.families.find? (·.key == k)).map (·.owner)
  ensure (c.superuser || s.ownedSchemas.contains k.schema || owner.any (fun r => r == s.actor || s.ownedRoles.contains r)) "42501"
  let deleted := s.classes.filter (fun cl => if isClass then cl.key == k else cl.family == k)
  let dropsClass := fun (v : Key) => deleted.any (·.key == v)
  let touched := (if isClass then [] else [(false,k)]) ++ deleted.map (fun cl => (true,cl.key))
  within (!touched.any s.protectedObjects.contains)
  let removedMember := fun (e : Member) => (!isClass && e.family == k) || e.boundClass.any dropsClass
  let blocked := touched.any s.restrictedObjects.contains || s.members.any (fun e =>
    (removedMember e && (e.dependents || e.protectedMember)) || (!isClass && e.sortFamily == some k && !removedMember e))
  if blocked then
    if cascade then throw .outside else throw (.sql "2BP01")
  return {s with
    classes := s.classes.filter (fun cl => !dropsClass cl.key),
    members := s.members.filter (!removedMember ·),
    families := s.families.filter (fun f => isClass || f.key != k),
    defaults := s.defaults.filter (fun (m,i) => !deleted.any (fun cl => cl.isDefault && cl.key.method == m && cl.input == i)),
    protectedObjects := s.protectedObjects.filter (!touched.contains ·),
    restrictedObjects := s.restrictedObjects.filter (!touched.contains ·)}

def apply (s : State) (c : Types) (cmd : OperatorFamilyDefinition) : Lookup State := do
  match cmd.change with
  | .drop cls guarded cascade => dropObject s c cmd.method cmd.name cls guarded cascade
  | .createFamily =>
    let k ← destination s.namespaceInventory cmd.method cmd.name
    let _ ← lookupMethod s cmd.method
    ensure c.superuser "42501"
    ensure (!s.families.any (·.key == k)) "42710"
    return {s with families := s.families ++ [⟨k,s.actor⟩]}
  | .createClass defaultClass t family items =>
    let k ← destination s.namespaceInventory cmd.method cmd.name
    let m ← lookupMethod s cmd.method
    ensure c.superuser "42501"
    let i ← typeId c t
    let f ← (family.mapM (lookupFamily s c m.name)).map (·.getD k)
    let withFamily := if s.families.any (·.key == f) then s else {s with families := s.families ++ [⟨f,s.actor⟩]}
    let (storage,rows) ← bindMembers withFamily c f m (some i) items
    ensure (!s.classes.any (·.key == k) && (!defaultClass || !s.defaults.contains (m.name,i))) "42710"
    let cl : ClassRow := ⟨k,f,s.actor,i,storage,defaultClass⟩
    let withClass := {withFamily with classes := s.classes ++ [cl], defaults := if defaultClass then s.defaults ++ [(m.name,i)] else s.defaults}
    addMembers withClass f m (some cl) rows
  | .add items =>
    let m ← lookupMethod s cmd.method
    let f ← lookupFamily s c m.name cmd.name
    ensure c.superuser "42501"
    addMembers s f m none (← bindMembers s c f m none items).2
  | .remove items =>
    let m ← lookupMethod s cmd.method
    let f ← lookupFamily s c m.name cmd.name
    ensure c.superuser "42501"
    removeMembers s c f m items

private def legacyPath (r : OpMemberRef) := r.schema.toList ++ [r.name]
private def legacyType (t : DataType) := RoutineTargetType.named ⟨t,false,false,[]⟩

private def legacyMember : OpFamilyItem DataType → Option OperatorFamilyMember
  | .search n r none => some (.operator n (legacyPath r) none none)
  | .search n r (some [l,v]) => some (.operator n (legacyPath r) (some (some (legacyType l),some (legacyType v))) none)
  | .search .. => none
  | .storage t => some (.storage (legacyType t))
  | .support n types r args => some (.support n (types.map (·.map legacyType))
      ⟨legacyPath r,some (args.map (fun a => ⟨none,.unspecified,legacyType a⟩)),[]⟩)

def ofLegacy (cmd : OpFamilyContract.Cmd) : Option OperatorFamilyDefinition := do
  let ch ← match cmd.action with
    | .createFamily => pure .createFamily
    | .createClass b t f xs => pure (.createClass b (legacyType t) (f.map legacyPath) (← xs.mapM legacyMember))
    | .add xs => pure (.add (← xs.mapM legacyMember))
    | .remove xs => pure (.remove (xs.map (fun x => ⟨x.isFunction,x.number,x.types.map legacyType⟩)))
    | .drop cls guarded cascade => pure (.drop cls guarded cascade)
  return ⟨legacyPath cmd.object,cmd.method,ch⟩

structure Certificate (context : Option State) (types : Option Types) (cmd : OperatorFamilyDefinition) where
  before : State
  catalog : Types
  supplied : context = some before ∧ types = some catalog
  input : legal before catalog = true
  after : State
  step : apply before catalog cmd = .ok after
  output : legal after catalog = true

theorem sqlstate_excludes_certificate (s : State) (c : Types) (cmd : OperatorFamilyDefinition) (code : String)
    (err : apply s c cmd = .error (.sql code)) (cert : Certificate (some s) (some c) cmd) : False := by
  have pairs : (s,c) = (cert.before,cert.catalog) := Prod.ext (Option.some.inj cert.supplied.1) (Option.some.inj cert.supplied.2)
  have equal := congrArg (fun sc : State × Types => apply sc.1 sc.2 cmd) pairs
  have impossible := err.symm.trans (equal.trans cert.step)
  contradiction

namespace Prerequisites

inductive Defect where
  | familyStorage | repeatedStorage | operatorTypes
  deriving DecidableEq, Repr

/-- A class has an input type to supply omitted operator arguments.
ALTER FAMILY ADD has no such type. A class may also have one STORAGE
declaration, regardless of where it appears in the member list. -/
private def memberDefect (creating seenStorage : Bool) : List OperatorFamilyMember → Option Defect
  | [] => none
  | .storage _ :: rest =>
    if !creating then some .familyStorage
    else if seenStorage then some .repeatedStorage
    else memberDefect true true rest
  | .operator _ _ args _ :: rest =>
    if !creating && args.isNone then some .operatorTypes
    else memberDefect creating seenStorage rest
  | .support .. :: rest => memberDefect creating seenStorage rest

def defect : OperatorFamilyChange → Option Defect
  | .createClass _ _ _ items => memberDefect true false items
  | .add items => memberDefect false false items
  | _ => none

private theorem success {x : Lookup α} {f : α → Lookup β} (step : (x >>= f) = .ok out) :
    ∃ a, x = .ok a ∧ f a = .ok out := by
  cases x with
  | ok v => exact ⟨v,rfl,step⟩
  | error => contradiction

private theorem operators {input : Option Nat} {args : Option (Option RoutineTargetType × Option RoutineTargetType)}
    (step : operatorMember s c f m input n op args order = .ok item) :
    (!input.isSome && args.isNone) = false := by
  cases input <;> cases args <;> try rfl
  unfold operatorMember at step
  obtain ⟨_,_,step⟩ := success step
  contradiction

private theorem collected {items : List OperatorFamilyMember}
    (step : collectMembers s c f m input storage entries items = .ok rows) :
    memberDefect input.isSome storage.isSome items = none := by
  induction items generalizing storage entries with
  | nil => rfl
  | cons item rest ih =>
    cases item with
    | storage t =>
      simp only [collectMembers] at step
      obtain ⟨_,eligible,second⟩ := success step
      obtain ⟨_,fresh,third⟩ := success second
      obtain ⟨_,_,later⟩ := success third
      cases input <;> cases storage <;> try contradiction
      exact ih later
    | operator n op args sort =>
      simp only [collectMembers] at step
      obtain ⟨_,bound,step⟩ := success step
      obtain ⟨_,_,step⟩ := success step
      simp only [memberDefect,operators bound, Bool.false_eq_true,ite_false,ih step]
    | support n types fn =>
      simp only [collectMembers] at step
      obtain ⟨_,_,step⟩ := success step
      obtain ⟨_,_,step⟩ := success step
      obtain ⟨_,_,step⟩ := success step
      obtain ⟨⟨l,r⟩,_,step⟩ := success step
      obtain ⟨_,_,step⟩ := success step
      exact ih step

/-- Successful definitions resolve the requested index method, even
when a guarded DROP skips a missing object. -/
theorem methodRequired (cert : Certificate state catalog cmd) :
    ∃ method : Method, cert.before.methods.find? (·.name == cmd.method) = some method ∧ method.kind = "i" := by
  have h := cert.step
  have present : ∃ method, lookupMethod cert.before cmd.method = .ok method := by
    rcases cmd with ⟨path,m,change⟩
    cases change with
    | createFamily | createClass =>
      simp only [apply] at h
      obtain ⟨_,_,h⟩ := success h
      obtain ⟨method,found,_⟩ := success h
      exact ⟨method,found⟩
    | add | remove | drop =>
      simp only [apply,dropObject] at h
      obtain ⟨method,found,_⟩ := success h
      exact ⟨method,found⟩
  obtain ⟨method,h⟩ := present
  cases found : cert.before.methods.find? (·.name == cmd.method) with
  | none => simp only [lookupMethod,found] at h; contradiction
  | some v =>
    refine ⟨v,rfl,?_⟩
    simp only [lookupMethod,found] at h
    obtain ⟨_,eligible,_⟩ := success h
    cases kind : v.kind == "i" with
    | false => simp only [kind] at eligible; contradiction
    | true => exact eq_of_beq kind

private theorem legalChange (h : apply s c cmd = .ok out) : defect cmd.change = none := by
  rcases cmd with ⟨path,m,change⟩
  cases change with
  | createClass =>
    simp only [apply] at h
    obtain ⟨_,_,h⟩ := success h
    obtain ⟨_,_,h⟩ := success h
    obtain ⟨_,_,h⟩ := success h
    obtain ⟨_,_,h⟩ := success h
    obtain ⟨_,_,h⟩ := success h
    obtain ⟨_,collectedRows,_⟩ := success h
    exact collected collectedRows
  | add =>
    simp only [apply] at h
    obtain ⟨_,_,h⟩ := success h
    obtain ⟨_,_,h⟩ := success h
    obtain ⟨_,_,h⟩ := success h
    obtain ⟨_,collectedRows,_⟩ := success h
    exact collected collectedRows
  | _ => rfl

theorem excludes (bad : defect cmd.change = some why)
    (cert : Certificate state catalog cmd) : False := by
  rw [legalChange cert.step] at bad
  contradiction

private theorem legacyClean (step : OpFamilyContract.Added family input s items out)
    (converted : items.mapM legacyMember = some written) :
    memberDefect input.isSome false written = none := by
  induction step generalizing written with
  | nil => cases converted; rfl
  | @cons _ item _ _ rest _ builtin _ _ _ ih =>
    rw [List.mapM_cons] at converted
    cases result : legacyMember item with
    | none => rw [result] at converted; contradiction
    | some member =>
      cases tail : rest.mapM legacyMember with
      | none => rw [result,tail] at converted; contradiction
      | some ws =>
        rw [result,tail] at converted
        cases converted
        have later := ih tail
        cases item with
        | storage => contradiction
        | support => cases result; exact later
        | search n ref args =>
          match args with
          | none =>
            cases result
            cases input with
            | none =>
              simp [OpFamilyContract.prototype] at builtin
            | some => exact later
          | some [_,_] => cases result; simp [memberDefect,later]
          | some [] | some [_] | some (_::_::_::_) => contradiction

private theorem legacyTransition (step : OpFamilyContract.Transition s cmd out)
    (translated : ofLegacy cmd = some rich) : defect rich.change = none := by
  cases step with
  | @createClass _ _ _ _ _ _ _ _ _ items _ _ _ _ _ _ _ _ members _ =>
    cases rows : items.mapM legacyMember with
    | none => simp only [ofLegacy,rows] at translated; contradiction
    | some _ => simp only [ofLegacy,rows] at translated; cases translated; exact legacyClean members rows
  | @add _ _ _ items _ _ _ members =>
    cases rows : items.mapM legacyMember with
    | none => simp only [ofLegacy,rows] at translated; contradiction
    | some _ => simp only [ofLegacy,rows] at translated; cases translated; exact legacyClean members rows
  | _ => cases translated; rfl

theorem excludesLegacy (translated : ofLegacy cmd = some rich)
    (bad : defect rich.change = some why)
    (cert : OpFamilyContract.Certificate state cmd) : False := by
  rw [legacyTransition cert.step translated] at bad
  contradiction

end Prerequisites

/-- A partial catalog for errors that precede member binding. Unlisted
methods are unknown unless their spellings are explicitly closed. -/
structure Access where
  namespaces : NamespaceInventory
  closedMethods : List Name
  indexMethods : List Name
  tableMethods : List Name
  deriving BEq, Repr, Inhabited

namespace Access

variable {a : Access} {m ns n : Name} {s : State} {c : Types}
  {cmd : OperatorFamilyDefinition} {code : String} {path : List Name}

def wellFormed (a : Access) : Bool :=
  let n := a.namespaces
  let methods := a.indexMethods ++ a.tableMethods
  n.schemas.Nodup && n.createSchemas.Nodup && n.closedNames.Nodup &&
  n.createSchemas.all n.schemas.contains && n.creationSchema.all n.schemas.contains &&
  a.closedMethods.Nodup && methods.Nodup && methods.all a.closedMethods.contains &&
  (n.database :: n.schemas ++ n.closedNames ++ a.closedMethods).all ConversionContract.nameOk

def kind (a : Access) (m : Name) : Option String :=
  if a.indexMethods.contains m then some "i"
  else if a.tableMethods.contains m then some "t"
  else none

/-- Agreement only concerns the namespace projection and the requested
pg_am entry. Other methods, objects, ownership, members and the entire
conversion catalog remain universally quantified. -/
structure Agrees (a : Access) (m : Name) (s : State) : Prop where
  names : s.namespaceInventory = a.namespaces
  method : ((s.methods.find? (·.name == m)).map Method.kind) = a.kind m

inductive Decision where
  | reject (code : String)
  | skip
  deriving BEq, Repr

def Decision.result (s : State) : Decision → Lookup State
  | .reject code => .error (.sql code)
  | .skip => .ok s

def Forced (a : Access) (cmd : OperatorFamilyDefinition) (out : Decision) : Prop :=
  ∀ (s : State) (c : Types), a.Agrees cmd.method s → apply s c cmd = out.result s

theorem Forced.excludes (h : Forced a cmd (.reject code)) (agrees : Agrees a cmd.method s)
    (cert : Certificate (some s) (some c) cmd) : False :=
  sqlstate_excludes_certificate s c cmd code (h s c agrees) cert

theorem Forced.unchanged (h : Forced a cmd .skip) (agrees : Agrees a cmd.method s)
    (cert : Certificate (some s) (some c) cmd) : cert.after = s := by
  have before := Option.some.inj cert.supplied.1
  have catalog := Option.some.inj cert.supplied.2
  have same : (s,c) = (cert.before,cert.catalog) := Prod.ext before catalog
  have step := congrArg (fun sc : State × Types => apply sc.1 sc.2 cmd) same
  exact Except.ok.inj ((step.trans cert.step).symm.trans (h s c agrees))

private def creating : OperatorFamilyChange → Bool
  | .createFamily | .createClass .. => true
  | _ => false

private theorem destinationFailed
    (create : creating cmd.change = true)
    (err : destination a.namespaces cmd.method cmd.name = .error (.sql code)) :
    Forced a cmd (.reject code) := by
  intro s c agree
  rw [← agree.names] at err
  rcases cmd with ⟨path,m,change⟩
  cases change <;> try contradiction
  all_goals simp only [apply,err] <;> rfl

private theorem methodFailed
    (ready : creating cmd.change = true → ∃ k, destination a.namespaces cmd.method cmd.name = .ok k)
    (err : ∀ s, Agrees a cmd.method s → lookupMethod s cmd.method = .error (.sql code)) :
    Forced a cmd (.reject code) := by
  intro s c agree
  have method := err s agree
  rw [← agree.names] at ready
  rcases cmd with ⟨path,m,change⟩
  cases change with
  | createFamily | createClass =>
    obtain ⟨k,dest⟩ := ready rfl
    simp only [apply,dest,method]
    rfl
  | add | remove => simp only [apply,method]; rfl
  | drop => simp only [apply,dropObject,method]; rfl

private theorem absent (agree : Agrees a m s) (miss : kind a m = none) :
    lookupMethod s m = .error (.sql "42704") := by
  have h := agree.method.trans miss
  cases found : s.methods.find? (·.name == m) with
  | none => simp only [lookupMethod,found]; rfl
  | some method => rw [found] at h; contradiction

private theorem table (agree : Agrees a m s) (present : kind a m = some "t") :
    lookupMethod s m = .error (.sql "55000") := by
  have h := agree.method.trans present
  cases found : s.methods.find? (·.name == m) with
  | none => rw [found] at h; contradiction
  | some method =>
    rw [found] at h
    have type : method.kind = "t" := Option.some.inj h
    simp only [lookupMethod,found,type]
    rfl

private theorem index (agree : Agrees a m s) (present : kind a m = some "i") :
    ∃ method, lookupMethod s m = .ok method := by
  have h := agree.method.trans present
  cases found : s.methods.find? (·.name == m) with
  | none => rw [found] at h; contradiction
  | some method =>
    rw [found] at h
    have type : method.kind = "i" := Option.some.inj h
    refine ⟨method,?_⟩
    simp only [lookupMethod,found,type]
    rfl

variable {change : OperatorFamilyChange} {answer : Decision}

private def whenMissing : OperatorFamilyChange → Option Decision
  | .drop _ true _ => some .skip
  | .drop .. | .add .. | .remove .. => some (.reject "3F000")
  | _ => none

private theorem unavailable (idx : kind a m = some "i")
    (resolved : split a.namespaces path = .ok (some ns,n))
    (unknown : a.namespaces.schemas.contains ns = false)
    (tag : whenMissing change = some answer) :
    Forced a ⟨path,m,change⟩ answer := by
  intro s c agree
  obtain ⟨method,found⟩ := index agree idx
  rw [← agree.names] at resolved unknown
  change s.schemas.contains ns = false at unknown
  have bad : search s c (some ns) = .error (.sql "3F000") := by
    simp only [search,unknown]
    rfl
  have missing : lookupFamily s c method.name path = .error (.sql "3F000") := by
    simp only [lookupFamily,resolved,bad,Bind.bind,Except.bind]
  cases change with
  | createClass | createFamily => contradiction
  | add | remove =>
    cases tag
    simp only [apply,found,missing,Decision.result,Bind.bind,Except.bind]
  | drop cls guarded cascade =>
    cases guarded <;> cases tag
    · simp only [apply,dropObject,found,resolved,Bool.false_and,bad,Decision.result,Bind.bind,Except.bind]
      rfl
    · simp only [apply,dropObject,found,resolved,Option.any,unknown,Decision.result,Bind.bind,Except.bind]
      rfl

abbrev Answer (a : Access) (cmd : OperatorFamilyDefinition) := {out // Forced a cmd out}

private def bound (a : Access) (cmd : OperatorFamilyDefinition)
    (ready : creating cmd.change = true → ∃ k, destination a.namespaces cmd.method cmd.name = .ok k) :
    Option (Answer a cmd) := do
  guard (a.closedMethods.contains cmd.method)
  match evidence : a.kind cmd.method with
  | none => return ⟨.reject "42704",methodFailed ready (fun _ agrees => absent agrees evidence)⟩
  | some "t" => return ⟨.reject "55000",methodFailed ready (fun _ agrees => table agrees evidence)⟩
  | some "i" =>
    match resolved : split a.namespaces cmd.name, tag : whenMissing cmd.change with
    | .ok (some ns,_), some answer =>
      if unknown : a.namespaces.schemas.contains ns = false then
        return ⟨answer,unavailable evidence resolved unknown tag⟩
      else none
    | _,_ => none
  | _ => none

/-- CREATE checks its destination before its index access method. DROP
and ALTER instead look up the access method before the object name. -/
def decide? (a : Access) (cmd : OperatorFamilyDefinition) : Option (Answer a cmd) := do
  guard a.wellFormed
  guard (ConversionContract.nameOk cmd.method && cmd.name.all ConversionContract.nameOk &&
    !cmd.name.any (·.startsWith "pg_temp"))
  if create : creating cmd.change = true then
    match dest : destination a.namespaces cmd.method cmd.name with
    | .error (.sql code) => return ⟨.reject code,destinationFailed create dest⟩
    | .error .outside => none
    | .ok k => bound a cmd (fun _ => ⟨k,dest⟩)
  else bound a cmd (fun h => False.elim (create h))

end Access

end SQLean.OperatorFamilyDefinitionContract
