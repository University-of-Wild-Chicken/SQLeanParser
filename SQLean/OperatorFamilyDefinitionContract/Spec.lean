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

private def split (s : State) (xs : List Name) : Lookup (Option Name × Name) := do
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

private def destination (s : State) (method : Name) (xs : List Name) : Lookup Key := do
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
  let (ns,n) ← split s xs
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
  let (ns,name) ← split s path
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

private def bindMembers (s : State) (c : Types) (f : Key) (m : Method) (input : Option Nat)
    (items : List OperatorFamilyMember) : Lookup (Nat × List Member) := do
  let mut storage := 0
  let mut entries : List Member := []
  for item in items do
    let entry ← match item with
      | .storage t => do
        ensure input.isSome "42601"
        ensure (storage == 0) "42P17"
        storage ← typeId c t
        continue
      | .operator n op args sort => operatorMember s c f m input n op args sort
      | .support n types fn => do
        number m true n
        let p ← ConversionContract.resolveFunction c fn
        let (l,r) ← procTypes m input n p (← types.mapM (associated c))
        pure (Member.mk f ⟨true,n,l,r⟩ p.oid none none false false false)
    ensure (!entries.any (fun old => old.slot == entry.slot)) "42P17"
    entries := entries ++ [entry]
  if input == some storage then storage := 0
  ensure (storage == 0 || m.storage) "42P17"
  return (storage,entries)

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
  let (ns,n) ← split s path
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
    let k ← destination s cmd.method cmd.name
    let _ ← lookupMethod s cmd.method
    ensure c.superuser "42501"
    ensure (!s.families.any (·.key == k)) "42710"
    return {s with families := s.families ++ [⟨k,s.actor⟩]}
  | .createClass defaultClass t family items =>
    let k ← destination s cmd.method cmd.name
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

def ofLegacy (cmd : OpFamilyContract.Cmd) : Option OperatorFamilyDefinition := do
  let path := fun (r : OpMemberRef) => r.schema.toList ++ [r.name]
  let ty := fun t => RoutineTargetType.named ⟨t,false,false,[]⟩
  let member : OpFamilyItem DataType → Option OperatorFamilyMember
    | .search n r none => some (.operator n (path r) none none)
    | .search n r (some [l,v]) => some (.operator n (path r) (some (some (ty l),some (ty v))) none)
    | .search .. => none
    | .storage t => some (.storage (ty t))
    | .support n types r args => some (.support n (types.map (·.map ty))
        ⟨path r,some (args.map (fun a => ⟨none,.unspecified,ty a⟩)),[]⟩)
  let ch ← match cmd.action with
    | .createFamily => pure .createFamily
    | .createClass b t f xs => pure (.createClass b (ty t) (f.map path) (← xs.mapM member))
    | .add xs => pure (.add (← xs.mapM member))
    | .remove xs => pure (.remove (xs.map (fun x => ⟨x.isFunction,x.number,x.types.map ty⟩)))
    | .drop cls guarded cascade => pure (.drop cls guarded cascade)
  return ⟨path cmd.object,cmd.method,ch⟩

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

end SQLean.OperatorFamilyDefinitionContract
