import SQLean.GucContract.Spec
import SQLean.TransactionControl.Spec

namespace SQLean.SystemConfigContract
open Advanced

def profileName := "sqlean-pg16-alter-system-v0.1"

inductive Domain where
  | boolean
  | integer (low high : Int)
  | enumerated (values : List String)
  | opaque
  deriving Repr, BEq, DecidableEq, Inhabited

structure Parameter where
  name : String
  fileAllowed : Bool
  mayAlter : Bool
  domain : Domain
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  superuser : Bool
  parameters : List Parameter
  entries : List (String × String)
  deriving Repr, BEq, DecidableEq, Inhabited

def nameOK (s : String) : Bool := !s.isEmpty && s.toList.all (fun c => c.toNat < 128 && c != '\u0000')
def wellFormed (s : State) := (s.parameters.map (·.name)).Nodup &&
  s.parameters.all (fun p => nameOK p.name && p.name == p.name.toLower && match p.domain with
    | .integer lo hi => lo <= hi | .enumerated vs => !vs.isEmpty && vs.Nodup | _ => true) &&
  s.entries.all (fun (k,v) => nameOK k && !v.toList.contains '\u0000' && !v.toList.contains '\n')

inductive Error where | lookup | value | uncertain | permission | fixed | active | failed
  deriving Repr, BEq, DecidableEq

def spelling : ConfigValue → String
  | .text s | .numeric s => s | .integer i => toString i

def validated (d : Domain) (args : List ConfigValue) : Except Error String := do
  let [v] := args | if d == .opaque then throw .uncertain else throw .value
  let t := spelling v
  if t.toList.contains '\n' then throw .value
  match d with
  | .boolean =>
    unless GucContract.accepts t true || GucContract.accepts t false do throw .value
  | .integer lo hi =>
    let some n := t.toInt? | throw .uncertain
    -- Base prefixes, octal spelling and unit conversions have separate GUC rules.
    unless t == toString n do throw .uncertain
    unless lo ≤ n && n ≤ hi do throw .value
  | .enumerated vs =>
    unless t.toList.all (fun c => c.toNat < 128) && vs.any (·.toLower == t.toLower) do throw .value
  | .opaque => throw .uncertain
  return t

def change (s : State) (path : List String) (args : Option (List ConfigValue)) : Except Error State := do
  let name := String.intercalate "." path
  unless nameOK name do throw .uncertain
  let some p := s.parameters.find? (·.name == name.toLower) | throw .lookup
  unless s.superuser || p.mayAlter do throw .permission
  unless p.fileAllowed do throw .fixed
  let values ← args.mapM (validated p.domain)
  let other := s.entries.filter (fun (k,_) => k.toLower != name.toLower)
  return {s with entries := other ++ values.toList.map (name,·)}

def transition (s : State) (phase : TransactionControlContract.Phase) (cmd : SystemConfig) : Except Error State := do
  if phase == .failed then throw .failed
  if phase != .idle then throw .active
  match cmd with
  | .resetAll =>
    unless s.superuser do throw .permission
    return {s with entries := []}
  | .reset path => change s path none
  | .set path values => change s path values

structure Certificate (state : Option State) (phase : TransactionControlContract.Phase) (cmd : SystemConfig) where
  before : State
  after : State
  supplied : state = some before
  inventory : wellFormed before = true
  step : transition before phase cmd = .ok after
  output : wellFormed after = true

end SQLean.SystemConfigContract
