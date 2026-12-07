import SQLean.DatabaseState
import SQLean.RoleSettingSyntax
import SQLean.GucContract.Spec
import SQLean.SchemaContract.Spec

namespace SQLean.RoleContract
open Advanced GucContract

structure ConfigRow where
  role : Option Name
  database : Option Name
  values : List (Name × String)
  deriving Repr, BEq, DecidableEq

/-- Per-name evidence that this dotted GUC is unregistered or a placeholder.
Installed extension parameters require their own value/check-hook contract. -/
structure CustomParameter where
  name : String
  reservedPrefix : Bool
  setGranted : Bool
  current : Option String
  deriving Repr, BEq, DecidableEq

structure Settings where
  databases : List Name
  rows : List ConfigRow
  current : Option Values := none
  databaseInfo : Option DatabaseInventory := none
  customParameters : Option (List CustomParameter) := none
  deriving Repr, BEq, DecidableEq

def Settings.wellFormed (s : Settings) (roles : List Name) :=
  s.customParameters.all (fun ps => (ps.map (·.name)).Nodup && ps.all (fun p => GucContract.customName p.name &&
    p.name == p.name.toLower && p.name.toList.all (fun c => c.toNat < 128) &&
    (!p.reservedPrefix || p.current.isNone) && p.current.all (fun v => !v.contains (Char.ofNat 0)))) &&
  s.databaseInfo.all (·.wellFormed s.databases roles) && s.databases.all SchemaContract.catalogName && s.databases.Nodup &&
    (s.rows.map (fun r => (r.role,r.database))).Nodup &&
    s.rows.all fun r => r.role.all roles.contains && r.database.all s.databases.contains &&
      !r.values.isEmpty && decide (r.values.map Prod.fst).Nodup &&
      r.values.all (fun (n,v) => !n.isEmpty && !n.contains '=' && !n.contains (Char.ofNat 0) && !v.contains (Char.ofNat 0) &&
        [Key.seqscan,.indexscan,.hashjoin].all fun k => n.toLower != k.name || (n == k.name && (accepts v true || accepts v false)))

def Settings.renamed (s : Settings) (change : Name → Name) : Settings :=
  {s with rows := s.rows.map (fun r => {r with role := r.role.map change}), databaseInfo := s.databaseInfo.map (·.renameRole change)}

def Settings.dropRole (s : Settings) (name : Name) : Settings := {s with rows := s.rows.filter (·.role != some name)}

def Settings.config (s : Settings) (role db : Option Name) : List (Name × String) :=
  ((s.rows.find? (fun r => r.role == role && r.database == db)).map (·.values)).getD []

def Settings.put (s : Settings) (role db : Option Name) (values : List (Name × String)) : Settings :=
  let hit := fun r : ConfigRow => r.role == role && r.database == db
  let row : ConfigRow := ⟨role,db,values⟩
  let rows := if values.isEmpty then s.rows.filter (!hit ·) else
    if s.rows.any hit then s.rows.map (fun r => if hit r then row else r) else s.rows ++ [row]
  {s with rows}

def Settings.writeName (s : Settings) (role db : Option Name) (key : Name) (value : Option String) : Settings :=
  let old := s.config role db
  let new := match value with
    | none => old.filter (·.1 != key)
    | some txt => if old.any (·.1 == key) then old.map (fun p => if p.1 == key then (key,txt) else p)
                  else old ++ [(key,txt)]
  s.put role db new

def Settings.write (s : Settings) (role db : Option Name) (key : Key) (value : Option String) : Settings :=
  s.writeName role db key.name value

inductive ConfigIssue where | sql (code : String) | outside deriving Repr, BEq

/-- Return the key and unmodified value to store. A NONE value deletes it.
AlterSetting bypasses GUCArrayDelete entirely when the selected row is absent. -/
def persistentValue (s : Settings) (role db : Option Name) (super : Bool)
    (cmd : GucCommand) : Except ConfigIssue (Name × Option String) := do
  if let some code := GucContract.actionError cmd then throw (.sql code)
  if let .special .implicit (.names none) := cmd then return ("client_encoding",none)
  if let .special .implicit (.transaction defaults _) := cmd then
    unless (s.config role db).isEmpty do throw (.sql "42704")
    return ((if defaults then "SESSION CHARACTERISTICS" else "TRANSACTION"),none)
  let (path,input) ← match cmd with
    | .assign .implicit p v => pure (p,v)
    | .readPath false p => pure (p,.defaultValue)
    | _ => throw .outside
  let n := String.intercalate "." path
  unless GucContract.customName n && n == n.toLower do throw .outside
  if input == .defaultValue && (s.config role db).isEmpty then return (n,none)
  let some e := (s.customParameters.getD []).find? (·.name == n) | throw .outside
  let value ← match input with
    | .defaultValue => pure none
    | .fromCurrent => match e.current with
      | none => throw (.sql "42704") | some v => pure (some v)
    | .values vs => do
      let [v] := vs | throw (.sql "22023")
      if e.reservedPrefix then throw (.sql "42602")
      pure (some (match v with | .integer i => toString i | .numeric t | .text t => t))
  unless super || e.setGranted do throw (.sql "42501")
  return (n,value)

/-- Validation can install a previously absent custom placeholder in this backend.
Its effective display value becomes the empty string until a session SET overrides it. -/
def afterConfig (s : Settings) (role db : Option Name) (name : Name) (value : Option String) : Settings :=
  let updated := s.writeName role db name value
  if value.isNone && (s.config role db).isEmpty then updated else
    {updated with customParameters := s.customParameters.map (·.map (fun p =>
      if p.name == name && !p.reservedPrefix && p.current.isNone then {p with current := some ""} else p))}

def settingAction : PersistentEdit → Option String
  | .configuration cmd => GucContract.actionError cmd
  | _ => none

def appName (name : String) := name.toList.all (fun c => c.toNat < 128) && name.toLower == "application_name"

def allUserSet (s : Settings) (role db : Option Name) :=
  (s.config role db).all fun p => [Key.seqscan.name,Key.indexscan.name,Key.hashjoin.name,"application_name","client_encoding"].contains p.1

/-- PostgreSQL stores the input spelling of a literal, while FROM CURRENT uses
the server's current canonical on/off spelling. DEFAULT removes the entry. -/
inductive SettingsUpdate (s : Settings) (role db : Option Name) (super : Bool) : PersistentEdit → Settings → Prop where
  | literal (key : Names n k) (ok : accepts v b = true) :
      SettingsUpdate s role db super (.set n (some v)) (s.write role db k (some v))
  | defaultValue (key : Names n k) : SettingsUpdate s role db super (.set n none) (s.write role db k none)
  | reset (key : Names n k) : SettingsUpdate s role db super (.reset n) (s.write role db k none)
  | fromCurrent (key : Names n k) (supplied : s.current = some cur) :
      SettingsUpdate s role db super (.fromCurrent n) (s.write role db k (some (if cur.get k then "on" else "off")))
  | application (key : appName n = true) :
      SettingsUpdate s role db super (.set n v) (s.writeName role db "application_name" v)
  | resetApplication (key : appName n = true) :
      SettingsUpdate s role db super (.reset n) (s.writeName role db "application_name" none)
  | configuration (extracted : persistentValue s role db super cmd = .ok (name,value)) :
      SettingsUpdate s role db super (.configuration cmd) (afterConfig s role db name value)
  | resetAll (permitted : super = true ∨ allUserSet s role db = true) :
      SettingsUpdate s role db super .resetAll (s.put role db [])

theorem SettingsUpdate.sessionPreserved (step : SettingsUpdate before role db super edit after) :
    after.current = before.current ∧ after.databases = before.databases := by
  cases step <;> first | exact ⟨rfl,rfl⟩ | (unfold afterConfig; split <;> exact ⟨rfl,rfl⟩)

end SQLean.RoleContract
