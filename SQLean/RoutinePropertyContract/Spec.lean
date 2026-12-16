import SQLean.AlterObjectContract.Spec
import SQLean.GucContract.Spec

namespace SQLean.RoutinePropertyContract
open Advanced

def profileName := "sqlean-pg16-routine-properties-v0.1"

/-- A nonnegative PostgreSQL real, counted in units of the least
binary32 subnormal. Infinity can result from a positive overflow. -/
inductive Estimate where
  | finite (units : Nat)
  | infinity
  deriving Repr, BEq, DecidableEq, Inhabited

instance : OfNat Estimate n := ⟨.finite (n * 2^149)⟩
instance : Coe Nat Estimate := ⟨fun n => .finite (n * 2^149)⟩

namespace Estimate

/-- Exact round to nearest, breaking ties toward an even significand. -/
def nearest (n d : Nat) : Nat :=
  let q := n / d
  let r := 2 * (n % d)
  if d < r || (d == r && q % 2 == 1) then q+1 else q

private def shift (e : Int) : Nat := 2 ^ e.toNat

private def binade (n d : Nat) : Int :=
  let e := Int.ofNat n.log2 - Int.ofNat d.log2
  if n * shift (-e) < d * shift e then e - 1 else e

private def significand (n d : Nat) (e : Int) : Nat :=
  nearest (n * shift (-e)) (d * shift e)

/-- defGetNumeric returns a double. The finite positive values passed to
this intermediate stage are strictly inside the binary64 normal range. -/
def binary64 (n d : Nat) : Nat × Nat :=
  if n == 0 then (0,1) else
  let e := binade n d - 52
  (significand n d e * shift e,shift (-e))

def ofRatio (n d : Nat) : Estimate := Id.run do
  if n * 10^100 < d then return 0
  if n > d * 10^100 then return .infinity
  let (a,b) := binary64 n d
  let e := max (-149) (binade a b - 23)
  let u := significand a b e * shift (e+149)
  return if u < 2^277 then .finite u else .infinity

def positive : Estimate → Bool
  | .infinity => true
  | .finite u => u != 0 && u < 2^277 && ofRatio u (2^149) == .finite u

/-- Decimal tokens with bounded spelling and exponent size. The lexer
checks separator placement before handing a number to this contract. -/
def decimal (token : String) : Option (Nat × Nat) := do
  guard (token.utf8ByteSize ≤ 256)
  let (raw,exp) ← match token.toLower.splitOn "e" with
    | [m] => some (m, (0 : Int))
    | [m,e] => do
      let digits := if e.startsWith "+" || e.startsWith "-" then (e.drop 1).toString else e
      let v ← digits.toNat?
      let n := if e.startsWith "-" then -(Int.ofNat v) else Int.ofNat v
      guard (n.natAbs ≤ 512)
      pure (m,n)
    | _ => none
  let (whole,part) ← match raw.splitOn "." with
    | [m] => some (m,"")
    | [m,f] => some (m,f)
    | _ => none
  let m ← (whole ++ part).toNat?
  let power := exp - Int.ofNat part.length
  return (m * 10^power.toNat,10^(-power).toNat)

private def digits (base : Nat) (s : String) : Option Nat := do
  guard (!s.isEmpty)
  let mut n := 0
  for ch in s.toList do
    let v ← if ch.isDigit then some (ch.toNat - '0'.toNat)
      else if 'a' ≤ ch && ch ≤ 'f' then some (ch.toNat - 'a'.toNat + 10) else none
    guard (v < base)
    n := n * base + v
  return n

/-- scan.l emits an Integer for integral tokens in the signed int32
range. Otherwise defGetNumeric uses floatVal, whose atof conversion
consumes only the numeric prefix before a separator. The input here is
a numeric token already recognized by the PostgreSQL grammar. -/
private def tokenValue (raw : String) : Option (Nat × Nat) := do
  guard (raw.utf8ByteSize ≤ 256)
  let token := raw.toLower
  let first := (token.splitOn "_").headD ""
  let base := if token.startsWith "0x" then 16 else if token.startsWith "0o" then 8
    else if token.startsWith "0b" then 2 else 10
  if base != 10 then
    let n ← digits base ((token.drop 2).toString.replace "_" "")
    if n ≤ 2147483647 then return (n,1)
    -- The C floating conversion accepts hexadecimal but stops after
    -- the leading zero of an octal or binary prefixed number.
    if base != 16 || first == "0x" then return (0,1)
    return (← digits 16 (first.drop 2).toString,1)
  if let some n := (token.replace "_" "").toNat? then
    if n ≤ 2147483647 then return (n,1)
  decimal first

/-- Negative inputs and inputs that round to zero have the same SQLSTATE. -/
def parse (literal : String) : Option Estimate := do
  let raw := if literal.startsWith "-" || literal.startsWith "+" then (literal.drop 1).toString else literal
  let (n,d) ← tokenValue raw
  return if literal.startsWith "-" then 0 else ofRatio n d

end Estimate

def exactNumber (literal : String) : Option Estimate := do
  let value ← Estimate.parse literal
  guard value.positive
  return value

inductive Current where
  | flag (enabled : Bool)
  | display (value : String)
  deriving Repr, BEq, DecidableEq, Inhabited

instance : Coe Bool Current := ⟨Current.flag⟩

structure Attributes where
  oid : Nat
  returnsSet : Bool
  volatility : String
  strict : Bool
  securityDefiner : Bool
  leakproof : Bool
  parallelSafety : String
  cost : Estimate
  rows : Estimate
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
  current : List (Name × Current)
  deriving Repr, BEq, DecidableEq, Inhabited

def keys := [GucContract.Key.seqscan.name,GucContract.Key.indexscan.name,GucContract.Key.hashjoin.name,
  "enable_bitmapscan","enable_hashagg","enable_indexonlyscan","enable_mergejoin","enable_nestloop",
  "enable_partition_pruning","enable_sort","jit"]

def settingName (key : Name) : Name :=
  match key.toLower with
  | "sort_mem" => "work_mem"
  | "vacuum_mem" => "maintenance_work_mem"
  | name => name

private def memoryKey (key : Name) := ["work_mem","maintenance_work_mem"].contains key

private def timeKey (key : Name) :=
  ["statement_timeout","lock_timeout","idle_session_timeout","idle_in_transaction_session_timeout"].contains key

def knownKey (key : Name) := keys.contains key || memoryKey key || timeKey key

/-- parse_int first rounds units to the next smaller unit, then to kB.
The binary memory factors preserve the binary64 significand. -/
def kilobytes (unit : String) (n d : Nat) : Option Nat := do
  let (a,b) := Estimate.binary64 n d
  let smaller := Estimate.nearest (a * 1024) b
  match unit with
  | "" => some (Estimate.nearest a b)
  | "B" => some (Estimate.nearest a (b * 1024))
  | "kB" => some (Estimate.nearest smaller 1024)
  | "MB" => some smaller
  | "GB" => some (smaller * 1024)
  | "TB" => some (smaller * 1024^2)
  | _ => none

/-- Millisecond GUCs first round to the next smaller named unit.
The microsecond conversion factor is not exact in binary64, so each
multiply and divide has its own binary64 rounding step. -/
private def milliseconds (unit : String) (n d : Nat) : Option Nat := do
  let us := Estimate.binary64 1 1000
  let (factor,next) ← match unit with
    | "" => some ((1,1),none)
    | "us" => some (us,none)
    | "ms" => some ((1,1),some us)
    | "s" => some ((1000,1),some (1,1))
    | "min" => some ((60000,1),some (1000,1))
    | "h" => some ((3600000,1),some (60000,1))
    | "d" => some ((86400000,1),some (3600000,1))
    | _ => none
  let (a,b) := Estimate.binary64 n d
  let (x,y) := Estimate.binary64 (a * factor.1) (b * factor.2)
  let some (p,q) := next | return Estimate.nearest x y
  let (u,v) := Estimate.binary64 (x * q) (y * p)
  let (r,s) := Estimate.binary64 (Estimate.nearest u v * p) q
  return Estimate.nearest r s

private def quantity (key value : String) : Option (Except Unit Nat) := do
  guard (value.utf8ByteSize ≤ 128 && value.toList.all (·.toNat < 128))
  let raw := value.trimAscii.toString
  let suffix := String.ofList (raw.toList.reverse.takeWhile Char.isAlpha).reverse
  let num := (raw.dropEnd suffix.length).trimAscii.toString
  let token := if num.startsWith "+" || num.startsWith "-" then (num.drop 1).toString else num
  -- GUC parsing also accepts C-style octal and hexadecimal numbers.
  -- These are outside the decimal unit rule.
  let unsigned := if raw.startsWith "+" || raw.startsWith "-" then (raw.drop 1).toString else raw
  guard (!(unsigned.startsWith "0" && (unsigned.toList[1]?).any
    (fun c => c.isDigit || c.toLower == 'x' || (c.toLower == 'b' && unsigned.length > 2))))
  -- strtol returns the original pointer for a sign with no integer
  -- digits, so a signed fraction here requires a leading zero.
  if num.isEmpty || num.startsWith "+." || num.startsWith "-." then return .error ()
  let (n,d) ← Estimate.decimal token
  guard (d ≤ 10^200 && n ≤ 10^200)
  let count ← if memoryKey key then pure (kilobytes suffix n d) else do
    guard (timeKey key)
    pure (milliseconds suffix n d)
  let some amount := count | return .error ()
  if num.startsWith "-" && amount != 0 then return .error ()
  let minimum := if key == "work_mem" then 64 else if key == "maintenance_work_mem" then 1024 else 0
  return if minimum ≤ amount && amount ≤ 2147483647 then .ok amount else .error ()

def accepts (key value : String) : Option Bool := do
  if keys.contains key then return GucContract.accepts value true || GucContract.accepts value false
  guard (memoryKey key || timeKey key)
  return (← quantity key value).isOk

private def displayed (key : String) (n : Nat) : String := Id.run do
  if n == 0 then return "0"
  let scales := if memoryKey key then [(1024^3,"TB"),(1024^2,"GB"),(1024,"MB"),(1,"kB")]
    else [(86400000,"d"),(3600000,"h"),(60000,"min"),(1000,"s"),(1,"ms")]
  for (factor,unit) in scales do
    if n % factor == 0 then return toString (n / factor) ++ unit
  return ""

def effective (key : Name) (v : Current) : Option String := do
  match v with
  | .flag b =>
    guard (keys.contains key)
    return if b then "on" else "off"
  | .display value =>
    let .ok amount ← quantity key value | none
    guard (displayed key amount == value)
    return value

def legal (objects : AlterObjectContract.State) (s : State) : Bool :=
  AlterObjectContract.legal objects && (s.attributes.map Attributes.oid).Nodup &&
  (s.current.map Prod.fst).Nodup && s.current.all (fun (k,v) => (effective k v).isSome) &&
  (s.supports.map SupportFunction.oid).Nodup && (s.supports.map (fun f => (f.schema,f.name))).Nodup &&
  s.supports.all (fun f => f.oid > 0 && f.oid < 4294967296 && objects.schemas.contains f.schema && AlterObjectContract.regular f.name) &&
  s.attributes.all (fun r => objects.objects.any (fun o => o.kind.className == "pg_proc" && o.oid == r.oid) &&
    ["immutable","stable","volatile"].contains r.volatility && ["safe","restricted","unsafe"].contains r.parallelSafety &&
    r.cost.positive && (if r.returnsSet then r.rows.positive else r.rows == 0) &&
    (r.config.map Prod.fst).Nodup && r.config.all (fun (n,v) => accepts n v == some true) &&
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
  | .reset n | .set n none =>
    if knownKey (settingName n) then some (putConfig r (settingName n) none) else none
  | .set n (some v) =>
    if accepts (settingName n) v == some true then some (putConfig r (settingName n) (some v)) else none
  | .fromCurrent n => do
    let key := settingName n
    let value ← effective key (← s.current.lookup key)
    return putConfig r key (some value)

def supportLookup (objects : AlterObjectContract.State) (s : State) (r : ConstraintRef) : Option SupportFunction := do
  guard (r.database.all (· == objects.database) && r.schema.all (AlterObjectContract.canUse objects))
  let path := r.schema.map (fun n => [n]) |>.getD objects.searchPath
  path.findSome? (fun ns => s.supports.find? (fun f => f.schema == ns && f.name == r.name))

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

/-- For a name without an argument list, pg_proc candidates with identical
argument types are hidden by the first schema on the effective search path.
PostgreSQL filters by requested kind only after this shadowing step. With
an explicit signature a wrong-kind candidate must survive for the error. -/
def routineCandidates (s : AlterObjectContract.State) (cmd : AlterRoutineProperties) :
    List AlterObjectContract.Object := Id.run do
  let ref := AlterIdentity.routine cmd.kind cmd.identity
  let named := AlterObjectContract.candidates s ref
  if cmd.identity.arguments.isSome then return named
  let mut visible : List AlterObjectContract.Object := []
  for candidate in named do
    unless visible.any (fun o => o.arguments == candidate.arguments) do
      visible := candidate :: visible
  return visible.reverse.filter (AlterObjectContract.rightKind ref)

structure Certificate (catalog : Option AlterObjectContract.State) (facts : Option State) (cmd : AlterRoutineProperties) where
  objects : AlterObjectContract.State
  supplied : catalog = some objects
  before : State
  attributesSupplied : facts = some before
  input : legal objects before = true
  target : AlterObjectContract.Object
  signature : AlterObjectContract.signatureOK (.routine cmd.kind cmd.identity) = true
  location : AlterObjectContract.locationOK objects (.routine cmd.kind cmd.identity) = true
  resolved : routineCandidates objects cmd = [target]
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
