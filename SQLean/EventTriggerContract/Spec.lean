import SQLean.EventTriggerSyntax
import SQLean.EventTriggerContract.Tags

namespace SQLean.EventTriggerContract
open Advanced

def profileName := "sqlean-pg16-event-trigger-v0.1"

structure Function where
  schema : Name
  name : Name
  eventResult : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure Trigger where
  name : Name
  owner : Name
  event : Name
  function : Function
  filters : List String
  mode : EventEnable
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  actor : Name
  superuser : Bool
  searchPath : List Name
  usableSchemas : List Name
  functions : List Function
  triggers : List Trigger
  deriving Repr, BEq, DecidableEq, Inhabited

def idOK (s : Name) := !s.isEmpty && !s.toList.contains '\u0000' && s.utf8ByteSize < 64
def events := ["ddl_command_start","ddl_command_end","sql_drop","table_rewrite"]

inductive Error where | permission | syntax | tag | duplicate | missing | resultType | absentFunction | lookup
  deriving Repr, BEq, DecidableEq

def tag (event value : String) : Except Error String := do
  let key := value.toUpper
  if !value.toList.all (fun c => c.toNat < 128) then
    if event == "table_rewrite" then throw .tag else throw .syntax
  let some (_,ddl,rewrite) := tags.find? (·.1 == key) | if event == "table_rewrite" then throw .tag else throw .syntax
  unless (if event == "table_rewrite" then rewrite else ddl) do throw .tag
  return key

def wellFormed (s : State) : Bool :=
  idOK s.actor && s.searchPath.Nodup && s.searchPath.all s.usableSchemas.contains &&
    s.usableSchemas.Nodup && s.usableSchemas.all idOK &&
    (s.functions.map (fun f => (f.schema,f.name))).Nodup &&
    s.functions.all (fun f => idOK f.schema && idOK f.name) &&
    (s.triggers.map Trigger.name).Nodup && s.triggers.all (fun t =>
      idOK t.name && idOK t.owner && events.contains t.event && s.functions.contains t.function && t.function.eventResult &&
      t.filters.all (fun v => (tag t.event v).toOption == some v))

def handler (s : State) (ref : List Name) : Except Error Function := do
  let (path,n) ← match ref with
    | [n] => pure (s.searchPath,n)
    | [schema,n] => if s.usableSchemas.contains schema then pure ([schema],n) else throw .lookup
    | _ => throw .lookup
  let some f := path.findSome? (fun ns => s.functions.find? (fun f => f.name == n && f.schema == ns)) | throw .absentFunction
  unless f.eventResult do throw .resultType
  return f

/-- Check the event and WHEN tags after privilege admission and
before checking the registration name or zero-argument handler. -/
def validateFilters (ev : Name) (fs : List EventFilter) : Except Error (List String) := do
  unless events.contains ev do throw .syntax
  match fs with
  | [] => pure []
  | [f] => if f.name == "tag" then f.values.mapM (tag ev) else throw .syntax
  | _ => throw .syntax

def transition (s : State) : EventTriggerDDL → Except Error State
  | .create n ev fs fn => do
    unless s.superuser do throw .permission
    let values ← validateFilters ev fs
    if s.triggers.any (·.name == n) then throw .duplicate
    let function ← handler s fn
    return {s with triggers := s.triggers ++ [⟨n,s.actor,ev,function,values,.origin⟩]}
  | .alter n mode => do
    let some item := s.triggers.find? (·.name == n) | throw .missing
    unless s.superuser || s.actor == item.owner do throw .permission
    return {s with triggers := s.triggers.map (fun t => if t.name == n then {t with mode := mode} else t)}

structure Certificate (state : Option State) (cmd : EventTriggerDDL) where
  before : State
  after : State
  supplied : state = some before
  input : wellFormed before = true
  step : transition before cmd = .ok after
  output : wellFormed after = true

end SQLean.EventTriggerContract
