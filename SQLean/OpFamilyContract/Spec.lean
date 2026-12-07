import SQLean.OpFamilySyntax
import SQLean.OpFamilyContract.IntegerCatalog
import SQLean.SelectContract.Spec

namespace SQLean.OpFamilyContract
open Advanced
abbrev Cmd := OpFamilyDDL DataType

def profileName := "sqlean-pg16-operator-classes-v0.1"

structure Key where
  schema : Name
  name : Name
  method : Name
  deriving Repr, BEq, DecidableEq, Inhabited

structure Family where
  key : Key
  owner : Name
  protectedObject : Bool
  normalDependents : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure Class where
  key : Key
  family : Key
  owner : Name
  input : Nat
  isDefault : Bool
  protectedObject : Bool
  normalDependents : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure Slot where
  isFunction : Bool
  number : Nat
  left : Nat
  right : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A member of the stock pg_catalog.integer_ops btree/hash family with its
actual pg_operator or pg_proc identity and signature. -/
structure Prototype where
  method : Name
  slot : Slot
  oid : Nat
  symbol : Name
  args : List Nat
  result : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

structure Member where
  family : Key
  slot : Slot
  oid : Nat
  /-- A class reference is internal. An absent class denotes an automatic family dependency. -/
  boundClass : Option Key
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  actor : Name
  superuser : Bool
  ownedRoles : List Name
  ownedSchemas : List Name
  schemas : List Name
  usableSchemas : List Name
  createSchemas : List Name
  creationSchema : Option Name
  searchPath : List Name
  methods : List Name
  closedNames : List Name
  prototypes : List Prototype
  defaults : List (Name × Nat)
  families : List Family
  classes : List Class
  members : List Member
  deriving Repr, BEq, DecidableEq, Inhabited

def supportedMethod (m : Name) := m == "btree" || m == "hash"
def integerOid (t : DataType) : Option Nat :=
  if !t.modifierValues.isEmpty then none else match t.name with
  | .smallInt => some 21 | .int => some 23 | .bigInt => some 20 | _ => none

def methodSlot (m : Name) (fn : Bool) (n : Nat) := 0 < n && n ≤
  (if m == "hash" then (if fn then 3 else 1) else 5)

def stock (p : Prototype) := [20,21,23].contains p.slot.left && [20,21,23].contains p.slot.right &&
  supportedMethod p.method && methodSlot p.method p.slot.isFunction p.slot.number && p.oid > 0 &&
  (if p.slot.isFunction then stockRoutine p.method p.slot.number p.slot.left p.slot.right == some (p.symbol,p.oid)
   else (stockOperators p.slot.left p.slot.right)[if p.method == "hash" then 2 else p.slot.number-1]? == some p.oid) &&
  if p.slot.isFunction then
    (p.method == "btree" && p.slot.number == 1 && p.args == [p.slot.left,p.slot.right] && p.result == 23) ||
    (p.method == "hash" && p.slot.left == p.slot.right && ((p.slot.number == 1 && p.args == [p.slot.left] && p.result == 23) ||
    (p.slot.number == 2 && p.args == [p.slot.left,20] && p.result == 20)))
  else p.args == [p.slot.left,p.slot.right] && p.result == 16 &&
    (if p.method == "hash" then p.symbol == "=" else ["<","<=","=",">=",">"][p.slot.number-1]? == some p.symbol)

private def exactId (n : Name) := !n.isEmpty && !n.toList.contains '\u0000' && n.utf8ByteSize ≤ 63

def legal (s : State) := s.closedNames.all exactId && s.schemas.all exactId && s.usableSchemas.all s.schemas.contains &&
  s.schemas.Nodup && s.searchPath.Nodup && s.searchPath.head? == some "pg_catalog" &&
  s.searchPath.all s.usableSchemas.contains && s.createSchemas.all s.schemas.contains && s.ownedSchemas.all s.schemas.contains &&
  s.creationSchema.all s.schemas.contains && s.prototypes.all stock && (s.prototypes.map (fun p => (p.method,p.slot))).Nodup &&
  (s.families.map (·.key)).Nodup && (s.classes.map (·.key)).Nodup &&
  (s.members.map (fun x => (x.family,x.slot))).Nodup && s.families.all (fun x => s.schemas.contains x.key.schema) &&
  s.classes.all (fun c => s.schemas.contains c.key.schema && c.family.method == c.key.method &&
    s.families.any (·.key == c.family) && (!c.isDefault || s.defaults.contains (c.key.method,c.input))) &&
  s.members.all (fun x => s.prototypes.any (fun p => p.method == x.family.method && p.slot == x.slot && p.oid == x.oid) &&
    s.families.any (·.key == x.family) && x.boundClass.all (fun k =>
    s.classes.any (fun c => c.key == k && c.family == x.family)))

def destination (s : State) (m : Name) (r : OpMemberRef) := (r.schema <|> s.creationSchema).map (fun ns => Key.mk ns r.name m)
def resolveKey (s : State) (m : Name) (r : OpMemberRef) (keys : List Key) :=
  (r.schema.map List.singleton |>.getD s.searchPath).map (fun ns => Key.mk ns r.name m) |>.find? keys.contains

def createAllowed (s : State) (k : Key) := s.superuser && s.createSchemas.contains k.schema && s.closedNames.contains k.name &&
  supportedMethod k.method && s.methods.contains k.method && !k.schema.startsWith "pg_" && k.schema != "information_schema"

def addFamily (s : State) (k : Key) := {s with families := s.families ++ [Family.mk k s.actor false false]}
def familyKeys (s : State) := s.families.map (·.key)
def classKeys (s : State) := s.classes.map (·.key)
def existingFamily (s : State) (m : Name) (r : OpMemberRef) := resolveKey s m r (familyKeys s)
def existingClass (s : State) (m : Name) (r : OpMemberRef) := resolveKey s m r (classKeys s)

inductive ClassFamily (s : State) (k : Key) : Option OpMemberRef → Key → State → Prop where
  | named (found : existingFamily s k.method r = some f) : ClassFamily s k (some r) f s
  | existing (present : (familyKeys s).contains k) : ClassFamily s k none k s
  | implicitFamily (absent : !(familyKeys s).contains k) : ClassFamily s k none k (addFamily s k)

def addClass (s : State) (k f : Key) (input : Nat) (d : Bool) := {s with
  classes := s.classes ++ [Class.mk k f s.actor input d false false],
  defaults := if d then s.defaults ++ [(k.method,input)] else s.defaults}

def associated (xs : List Nat) : Option (Nat × Nat) := match xs with
  | [a] => some (a,a) | [a,b] => some (a,b) | _ => none

def pinnedName (r : OpMemberRef) := r.schema.all (· == "pg_catalog")

def prototype (s : State) (m : Name) (input : Option Nat) : OpFamilyItem DataType → Option Prototype
  | .search n r args => do
    guard (pinnedName r)
    let types ← match args with
      | some ts => ts.mapM integerOid
      | none => input.map (fun i => [i,i])
    s.prototypes.find? (fun p => p.method == m && !p.slot.isFunction && p.slot.number == n &&
      p.symbol == r.name && p.args == types)
  | .support n types r args => do
    guard (pinnedName r)
    let args ← args.mapM integerOid
    let p ← s.prototypes.find? (fun p => p.method == m && p.slot.isFunction && p.slot.number == n &&
      p.symbol == r.name && p.args == args)
    if let some ts := types then
      let assoc ← (ts.mapM integerOid).bind associated
      guard (assoc == (p.slot.left,p.slot.right))
    return p
  | .storage _ => none

def binding (s : State) (family : Key) (slot : Slot) : Option (Option Key) :=
  if slot.left != slot.right || (slot.isFunction && slot.number != 1) then some none
  else match s.classes.filter (fun c => c.family == family && c.input == slot.left) with
    | [] => some none | [c] => some (some c.key) | _ => none

def haveSlot (s : State) (family : Key) (slot : Slot) := s.members.any (fun x => x.family == family && x.slot == slot)
def addMember (s : State) (family : Key) (p : Prototype) (bound : Option Key) :=
  {s with members := s.members ++ [Member.mk family p.slot p.oid bound]}

inductive Added (family : Key) (input : Option Nat) : State → List (OpFamilyItem DataType) → State → Prop where
  | nil : Added family input s [] s
  | cons (builtin : prototype s family.method input item = some p)
      (fresh : !haveSlot s family p.slot) (dep : binding s family p.slot = some owner)
      (tail : Added family input (addMember s family p owner) rest result) :
      Added family input s (item :: rest) result

def dropSlot (m : Name) (d : DropFamilyItem DataType) : Option Slot := do
  guard (methodSlot m d.isFunction d.number)
  let (l,r) ← (d.types.mapM integerOid).bind associated
  return ⟨d.isFunction,d.number,l,r⟩

def eraseMember (s : State) (f : Key) (d : Slot) :=
  {s with members := s.members.filter (fun x => !(x.family == f && x.slot == d))}

inductive Removed (f : Key) : State → List (DropFamilyItem DataType) → State → Prop where
  | nil : Removed f s [] s
  | cons (slot : dropSlot f.method item = some d)
      (loose : s.members.any (fun x => x.family == f && x.slot == d && x.boundClass.isNone))
      (tail : Removed f (eraseMember s f d) xs result) : Removed f s (item :: xs) result

def dropOwned (s : State) (key : Key) (owner : Name) := s.superuser || s.actor == owner ||
  s.ownedRoles.contains owner || s.ownedSchemas.contains key.schema

def removeClass (s : State) (c : Class) := {s with
  classes := s.classes.filter (·.key != c.key),
  members := s.members.filter (·.boundClass != some c.key),
  defaults := if c.isDefault then s.defaults.filter (· != (c.key.method,c.input)) else s.defaults}

def removeFamily (s : State) (f : Key) :=
  let dropped := (s.classes.filter (·.family == f)).foldl removeClass s
  {dropped with families := dropped.families.filter (·.key != f), members := dropped.members.filter (·.family != f)}

def canDropFamily (s : State) (f : Family) := !f.protectedObject && !f.normalDependents &&
  (s.classes.filter (·.family == f.key)).all (fun c => !c.protectedObject && !c.normalDependents)

/-- Required single-type strategies and the primary support routine must point
to the witnessed stock integer operations before certifying a new class. -/
def classComplete (s : State) (f : Key) (i : Nat) :=
  let required := (if f.method == "btree" then [1,2,3,4,5] else [1]).map (fun n => Slot.mk false n i i) ++ [Slot.mk true 1 i i]
  required.all fun k => s.prototypes.any fun p => p.method == f.method && p.slot == k &&
    s.members.any (fun x => x.family == f && x.slot == k && x.oid == p.oid)

inductive Transition (s : State) : Cmd → State → Prop where
  | createFamily (addr : destination s m r = some k) (allowed : createAllowed s k)
      (fresh : !(familyKeys s).contains k) : Transition s ⟨r,m,.createFamily⟩ (addFamily s k)
  | createClass (addr : destination s m r = some k) (allowed : createAllowed s k)
      (fresh : !(classKeys s).contains k) (type : integerOid decl = some input)
      (consistent : !d || !s.defaults.contains (m,input)) (family : ClassFamily s k ref f mid)
      (nonempty : items ≠ []) (members : Added f (some input) (addClass mid k f input d) items out)
      (complete : classComplete out f input) :
      Transition s ⟨r,m,.createClass d decl ref items⟩ out
  | add (admin : s.superuser) (found : existingFamily s m r = some f)
      (items : Added f none s xs out) : Transition s ⟨r,m,.add xs⟩ out
  | remove (admin : s.superuser) (found : existingFamily s m r = some f)
      (items : Removed f s xs out) : Transition s ⟨r,m,.remove xs⟩ out
  | absent (closed : s.closedNames.contains r.name) (known : s.methods.contains m)
      (missing : resolveKey s m r (if cls then classKeys s else familyKeys s) = none) :
      Transition s ⟨r,m,.drop cls true cascade⟩ s
  | dropClass (addr : existingClass s m r = some k) (found : s.classes.find? (·.key == k) = some c)
      (owner : dropOwned s k c.owner) (clear : !c.protectedObject && !c.normalDependents) :
      Transition s ⟨r,m,.drop true guarded cascade⟩ (removeClass s c)
  | dropFamily (addr : existingFamily s m r = some k) (found : s.families.find? (·.key == k) = some f)
      (owner : dropOwned s k f.owner) (clear : canDropFamily s f) :
      Transition s ⟨r,m,.drop false guarded cascade⟩ (removeFamily s k)

structure Certificate (input : Option State) (cmd : Cmd) where
  before : State
  supplied : input = some before
  inputValid : legal before = true
  after : State
  step : Transition before cmd after
  outputValid : legal after = true
end SQLean.OpFamilyContract
