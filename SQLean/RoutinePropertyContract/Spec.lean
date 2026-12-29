import SQLean.RoutinePropertyContract.Estimate
import SQLean.AlterObjectContract.Spec
import SQLean.GucContract.Spec
import SQLean.InitialCatalog.ParameterNames
import SQLean.PostgresGrammar.Generated.Symbols

namespace SQLean.RoutinePropertyContract
open Advanced

def profileName := "sqlean-pg16-routine-properties-v0.1"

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

/-- ALTER stores text assignments in proconfig. An unknown role may fail
later at invocation. Zone names are checked at ALTER time. -/
private def simple (v : String) : Bool :=
  AlterObjectContract.regular v && v.toList.head?.any (fun c => c.isLower || c == '_') &&
    v.toList.all (fun c => c.isLower || c.isDigit || c == '_')

/-- Recognized stock names and the POSIX abbreviation_offset fragment
also admitted by the fresh-session checker. Unknown names need zone data. -/
def knownZone (v : String) : Bool := Id.run do
  if ["utc","gmt","etc/utc","etc/gmt","europe/helsinki","europe/london","europe/moscow",
      "america/new_york","america/chicago","asia/tokyo"].contains v.toLower then return true
  let [word,h] := v.splitOn "_" | return false
  return 3 ≤ word.length && word.length ≤ 9 && word.toList.all Char.isAlpha &&
    h.length == 1 && h.toList.all Char.isDigit

def stored (key value : String) : Bool :=
  if key == "TimeZone" then simple value || knownZone value
  else if ["role","session_authorization"].contains key then simple value
  else if key == "xmloption" then ["DOCUMENT","CONTENT"].contains value
  else if key == "search_path" then simple value && (PostgresGrammar.Generated.keyword value).isNone
  else accepts key value == some true

/-- The server passes the spelling TRANSACTION SNAPSHOT to GUC lookup
for this ALTER form. It does not import a snapshot. Unknown dotted
placeholders and optional build parameters stay open. -/
def absentParameter : PersistentEdit → Bool
  | .set n none | .fromCurrent n => InitialCatalog.ParameterNames.registered? n == some false
  | .configuration (.special .implicit (.snapshot _)) => true
  | _ => false

def needsInstaller : PersistentEdit → Bool
  | .configuration (.special .implicit (.names none)) => false
  | .configuration (.special .implicit _) => true
  | _ => false

def validConfig (cfg : List (Name × String)) : Bool :=
  (cfg.map Prod.fst).Nodup && cfg.all (fun (n,v) => stored n v)

def validRow (objects : AlterObjectContract.State) (s : State) (r : Attributes) : Bool :=
  objects.objects.any (fun o => o.kind.className == "pg_proc" && o.oid == r.oid) &&
    ["immutable","stable","volatile"].contains r.volatility && ["safe","restricted","unsafe"].contains r.parallelSafety &&
    r.cost.positive && (if r.returnsSet then r.rows.positive else r.rows == 0) &&
    validConfig r.config &&
    r.support.all (fun oid => s.supports.any (fun f => f.oid == oid && f.returnsInternal)) &&
    r.supportDependency == r.support.bind (fun oid => if s.supports.any (fun f => f.oid == oid && !f.pinned) then some oid else none)

def legal (objects : AlterObjectContract.State) (s : State) : Bool :=
  AlterObjectContract.legal objects && (s.attributes.map Attributes.oid).Nodup &&
  (s.current.map Prod.fst).Nodup && s.current.all (fun (k,v) => (effective k v).isSome) &&
  (s.supports.map SupportFunction.oid).Nodup && (s.supports.map (fun f => (f.schema,f.name))).Nodup &&
  s.supports.all (fun f => f.oid > 0 && f.oid < 4294967296 && objects.schemas.contains f.schema && AlterObjectContract.regular f.name) &&
  s.attributes.all (validRow objects s)

def tag : RoutineProperty → Option String
  | .volatility _ => some "volatility" | .strict _ => some "strict" | .security _ => some "security"
  | .leakproof _ => some "leakproof" | .parallelSafety _ => some "parallel" | .cost _ => some "cost"
  | .rows _ => some "rows" | .support _ => some "support" | .config _ => none

def procOK : RoutineProperty → Bool | .security _ | .config _ => true | _ => false

/-- Update in place, delete on RESET, or append a new assignment. A legal
proconfig contains each key at most once. -/
def writeConfig (key : Name) (value : Option String) :
    List (Name × String) → List (Name × String)
  | [] => (value.map (key,·)).toList
  | (k,v) :: rest =>
    if k == key then (value.map (key,·)).toList ++ rest
    else (k,v) :: writeConfig key value rest

def putConfig (r : Attributes) (key : Name) (value : Option String) : Attributes :=
  {r with config := writeConfig key value r.config}

inductive ConfigChange where
  | clear
  | put (key : Name) (value : Option String)
  deriving Repr, DecidableEq

def ConfigChange.apply (r : Attributes) : ConfigChange → Attributes
  | .clear => {r with config := []}
  | .put k v => putConfig r k v

def fixedConfig : PersistentEdit → Option ConfigChange
  | .configuration (.special .implicit (.names none)) => some (.put "client_encoding" none)
  | .configuration (.special .implicit (.timeZone (.value (.text n)))) =>
    if knownZone n then some (.put "TimeZone" (some n)) else none
  | .configuration (.special .implicit (.schema n)) =>
    if stored "search_path" n then some (.put "search_path" (some n)) else none
  | .configuration (.special .implicit (.role n)) =>
    if stored "role" n then some (.put "role" (some n)) else none
  | .configuration (.special .implicit (.authorization n)) =>
    if n.all (stored "session_authorization") then some (.put "session_authorization" n) else none
  | .configuration (.special .implicit (.xmlOption doc)) =>
    some (.put "xmloption" (some (if doc then "DOCUMENT" else "CONTENT")))
  | .configuration _ => none
  | .resetAll => some .clear
  | .reset n | .set n none =>
    if knownKey (settingName n) then some (.put (settingName n) none) else none
  | .set n (some v) =>
    if accepts (settingName n) v == some true then some (.put (settingName n) (some v)) else none
  | .fromCurrent _ => none

def configResult (s : State) (r : Attributes) (edit : PersistentEdit) : Option Attributes := do
  if let some change := fixedConfig edit then return change.apply r
  match edit with
  | .fromCurrent n => do
    let key := settingName n
    let value ← effective key (← s.current.lookup key)
    return putConfig r key (some value)
  | _ => none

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
  | config (registered : absentParameter c = false)
      (installer : needsInstaller c = false ∨ objects.superuser = true)
      (edit : configResult s r c = some after) : Property objects s r (.config c) after

inductive Properties (objects : AlterObjectContract.State) (s : State) : Attributes → List RoutineProperty → Attributes → Prop where
  | nil : Properties objects s r [] r
  | cons (edit : Property objects s r a mid) (tail : Properties objects s mid as after) : Properties objects s r (a::as) after

def updated (s : State) (r : Attributes) : State := {s with attributes := s.attributes.map fun old => if old.oid == r.oid then r else old}

/-- Share visibility, input-signature shadowing and kind resolution
with routine schema moves and extension dependencies. -/
def routineCandidates (s : AlterObjectContract.State) (cmd : AlterRoutineProperties) :
    List AlterObjectContract.Object :=
  AlterObjectContract.visibleCandidates s (.routine cmd.kind cmd.identity)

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
