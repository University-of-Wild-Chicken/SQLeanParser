import SQLean.AlterObjectContract.Spec
import SQLean.GucContract.Spec

namespace SQLean.RoutinePropertyContract
open Advanced

def profileName := "sqlean-pg16-routine-properties-v0.1"

structure Attributes where
  oid : Nat
  returnsSet : Bool
  volatility : String
  strict : Bool
  securityDefiner : Bool
  leakproof : Bool
  parallelSafety : String
  cost : Nat
  rows : Nat
  support : Option Nat
  supportDependency : Option Nat
  config : List (Name × String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Rows for installed functions taking a single internal argument. A pinned target
is referenced by prosupport but receives no normal pg_depend edge. -/
structure SupportFunction where
  oid : Nat
  schema : Name
  name : Name
  returnsInternal : Bool
  pinned : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  attributes : List Attributes
  supports : List SupportFunction
  current : List (Name × Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

def keys := [GucContract.Key.seqscan.name,GucContract.Key.indexscan.name,GucContract.Key.hashjoin.name]

def legal (objects : AlterObjectContract.State) (s : State) : Bool :=
  AlterObjectContract.legal objects && (s.attributes.map Attributes.oid).Nodup &&
  (s.current.map Prod.fst).Nodup && s.current.all (fun v => keys.contains v.1) &&
  (s.supports.map SupportFunction.oid).Nodup && (s.supports.map (fun f => (f.schema,f.name))).Nodup &&
  s.supports.all (fun f => f.oid > 0 && f.oid < 4294967296 && objects.schemas.contains f.schema && AlterObjectContract.regular f.name) &&
  s.attributes.all (fun r => objects.objects.any (fun o => o.kind.className == "pg_proc" && o.oid == r.oid) &&
    ["immutable","stable","volatile"].contains r.volatility && ["safe","restricted","unsafe"].contains r.parallelSafety &&
    r.cost > 0 && r.cost ≤ 16777216 && (if r.returnsSet then 0 < r.rows && r.rows ≤ 16777216 else r.rows == 0) &&
    (r.config.map Prod.fst).Nodup && r.config.all (fun (n,v) => keys.contains n &&
      (GucContract.accepts v true || GucContract.accepts v false)) &&
    r.support.all (fun oid => s.supports.any (fun f => f.oid == oid && f.returnsInternal)) &&
    r.supportDependency == r.support.bind (fun oid => if s.supports.any (fun f => f.oid == oid && !f.pinned) then some oid else none))

def tag : RoutineProperty → Option String
  | .volatility _ => some "volatility" | .strict _ => some "strict" | .security _ => some "security"
  | .leakproof _ => some "leakproof" | .parallelSafety _ => some "parallel" | .cost _ => some "cost"
  | .rows _ => some "rows" | .support _ => some "support" | .config _ => none

def procOK : RoutineProperty → Bool | .security _ | .config _ => true | _ => false

def putConfig (r : Attributes) (key : Name) (value : Option String) : Attributes :=
  let present := r.config.any (·.1 == key)
  let cfg := r.config.filterMap (fun (n,v) => if n == key then value.map (key,·) else some (n,v))
  {r with config := if present then cfg else cfg ++ (value.map (key,·)).toList}

def configResult (s : State) (r : Attributes) : PersistentEdit → Option Attributes
  | .configuration (.special .implicit (.names none)) => some (putConfig r "client_encoding" none)
  | .configuration _ => none
  | .resetAll => some {r with config := []}
  | .reset n | .set n none => if keys.contains n.toLower then some (putConfig r n.toLower none) else none
  | .set n (some v) => if keys.contains n.toLower && (GucContract.accepts v true || GucContract.accepts v false)
      then some (putConfig r n.toLower (some v)) else none
  | .fromCurrent n => (s.current.lookup n.toLower).map (fun b => putConfig r n.toLower (some (if b then "on" else "off")))

def supportLookup (objects : AlterObjectContract.State) (s : State) (r : ConstraintRef) : Option SupportFunction := do
  guard (r.database.all (· == objects.database) && r.schema.all (AlterObjectContract.canUse objects))
  let path := r.schema.map (fun n => [n]) |>.getD objects.searchPath
  path.findSome? (fun ns => s.supports.find? (fun f => f.schema == ns && f.name == r.name))

def exactNumber (literal : String) : Option Nat := do
  let n ← (literal.dropPrefix "+").toString.toInt?
  guard (0 < n && n ≤ 16777216)
  return n.toNat

inductive Property (objects : AlterObjectContract.State) (s : State) (r : Attributes) : RoutineProperty → Attributes → Prop where
  | volatility (ok : v ∈ ["immutable","stable","volatile"]) : Property objects s r (.volatility v) {r with volatility := v}
  | strict : Property objects s r (.strict b) {r with strict := b}
  | security : Property objects s r (.security b) {r with securityDefiner := b}
  | leakproof (allowed : b = false ∨ objects.superuser = true) : Property objects s r (.leakproof b) {r with leakproof := b}
  | parallelSafety (ok : p ∈ ["safe","restricted","unsafe"]) : Property objects s r (.parallelSafety p) {r with parallelSafety := p}
  | cost (exact : exactNumber literal = some n) : Property objects s r (.cost literal) {r with cost := n}
  | rows (set : r.returnsSet = true) (exact : exactNumber literal = some n) : Property objects s r (.rows literal) {r with rows := n}
  | support (found : supportLookup objects s ref = some f) (owned : objects.superuser = true)
      (result : f.returnsInternal = true) :
      Property objects s r (.support ref) {r with support := some f.oid, supportDependency := if f.pinned then none else some f.oid}
  | config (edit : configResult s r c = some after) : Property objects s r (.config c) after

inductive Properties (objects : AlterObjectContract.State) (s : State) : Attributes → List RoutineProperty → Attributes → Prop where
  | nil : Properties objects s r [] r
  | cons (edit : Property objects s r a mid) (tail : Properties objects s mid as after) : Properties objects s r (a::as) after

def updated (s : State) (r : Attributes) : State := {s with attributes := s.attributes.map fun old => if old.oid == r.oid then r else old}

structure Certificate (catalog : Option AlterObjectContract.State) (facts : Option State) (cmd : AlterRoutineProperties) where
  objects : AlterObjectContract.State
  supplied : catalog = some objects
  before : State
  attributesSupplied : facts = some before
  input : legal objects before = true
  target : AlterObjectContract.Object
  signature : AlterObjectContract.signatureOK (.routine cmd.kind cmd.identity) = true
  location : AlterObjectContract.locationOK objects (.routine cmd.kind cmd.identity) = true
  resolved : AlterObjectContract.candidates objects (.routine cmd.kind cmd.identity) = [target]
  kind : AlterObjectContract.rightKind (.routine cmd.kind cmd.identity) target = true
  owner : AlterObjectContract.owns objects target = true
  source : Attributes
  registered : before.attributes.find? (·.oid == target.oid) = some source
  nonempty : cmd.properties ≠ []
  unique : (cmd.properties.filterMap tag).Nodup
  applicable : target.kind ≠ .procedure ∨ cmd.properties.all procOK = true
  updatedRow : Attributes
  valid : Properties objects before source cmd.properties updatedRow
  after : State
  transition : after = updated before updatedRow
  output : legal objects after = true

end SQLean.RoutinePropertyContract
