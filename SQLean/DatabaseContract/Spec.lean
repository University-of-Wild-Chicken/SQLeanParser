import SQLean.DatabaseSyntax
import SQLean.RoleContract.Spec

namespace SQLean.DatabaseContract
open Advanced RoleContract
def profileName := "sqlean-pg16-database-ddl-v0.1"

def lookup (db : DatabaseInventory) (name : Name) := db.entries.find? (·.name == name)

def canCreate (actor : Entry) := actor.flags.contains .superuser || actor.flags.contains .createdb

def canOwn (s : RoleContract.State) (actor : Entry) (owner : Name) :=
  actor.flags.contains .superuser || actor.name == owner ||
    s.roles.memberships.any (fun g => (g.closure actor.name (·.inheritRole)).contains owner)

def optionName : DatabaseOption → String
  | .argument name _ => name
  | .owner _ => "owner" | .template _ => "template" | .connectionLimit _ => "connection_limit"
  | .allowConnections _ => "allow_connections" | .isTemplate _ => "is_template"

def flagsOnly (opts : List DatabaseOption) := opts.all fun o => !(o matches .owner _ | .template _ | .argument ..)

def validLimits (opts : List DatabaseOption) := opts.all fun o => match o with
  | .connectionLimit n => decide (-1 ≤ n ∧ n ≤ 2147483647)
  | _ => true

def templateName (opts : List DatabaseOption) :=
  (opts.findSome? (fun o => match o with | .template n => some n | _ => none)).getD "template1"

def ownerName (s : RoleContract.State) (opts : List DatabaseOption) : Option Name := do
  let role := (opts.findSome? (fun o => match o with | .owner r => some r | _ => none)).getD .currentUser
  targetName s role

def attributes (row : DatabaseEntry) (opts : List DatabaseOption) := opts.foldl (fun r o => match o with
  | .connectionLimit n => {r with connectionLimit := n}
  | .allowConnections b => {r with allowConnections := b}
  | .isTemplate b => {r with isTemplate := b}
  | _ => r) row

def withSettings (s : RoleContract.State) (cfg : Settings) : RoleContract.State :=
  {s with roles := {s.roles with settings := some cfg}}

def withInventory (s : RoleContract.State) (cfg : Settings) (db : DatabaseInventory) : RoleContract.State :=
  withSettings s {cfg with databaseInfo := some db}

def withEntry (s : RoleContract.State) (cfg : Settings) (db : DatabaseInventory) (row : DatabaseEntry) :=
  withInventory s cfg {db with entries := db.entries.map (fun e => if e.name == row.name then row else e)}

def ownerDependency (s : RoleContract.State) (name : Name) : RoleContract.State :=
  {s with roles := {s.roles with
    entries := s.roles.entries.map (fun e => if e.name == name then {e with dropClear := false} else e)
    memberships := s.roles.memberships.map (fun g => {g with objectClear := g.objectClear.filter (· != name)})}}

def cloned (s : RoleContract.State) (cfg : Settings) (db : DatabaseInventory) (src : DatabaseEntry)
    (name owner : Name) (opts : List DatabaseOption) : RoleContract.State :=
  let layout := {src.layout with collationVersion := src.layout.collationVersion.orElse fun _ => src.layout.actualVersion}
  let row := attributes ⟨name,owner,false,true,-1,true,layout,true,true,true⟩ opts
  ownerDependency (withInventory s {cfg with databases := cfg.databases ++ [name]} {db with entries := db.entries ++ [row]}) owner

def withoutDb (s : RoleContract.State) (cfg : Settings) (db : DatabaseInventory) (name : Name) :=
  let cfg := {cfg with databases := cfg.databases.erase name, rows := cfg.rows.filter (·.database != some name)}
  withInventory s cfg {db with entries := db.entries.filter (·.name != name)}

def moveDb (s : RoleContract.State) (cfg : Settings) (db : DatabaseInventory) (old newName : Name) :=
  let change := fun (n : Name) => if n == old then newName else n
  let cfg := {cfg with databases := cfg.databases.map change, rows := cfg.rows.map fun r => {r with database := r.database.map change}}
  withInventory s cfg {db with entries := db.entries.map fun e => {e with name := change e.name}}

/-- Facts about the destination of a standalone database move under the effective role. -/
structure MoveSite where
  database : Name
  destination : Name
  present : Bool
  createAllowed : Bool
  occupied : Bool
  deriving Repr, BEq, Inhabited

def createOptionKnown (o : DatabaseOption) := match o with
  | .argument key _ => ["owner","template","encoding","locale","lc_collate","lc_ctype","icu_locale","icu_rules",
      "locale_provider","is_template","allow_connections","connection_limit","collation_version","tablespace",
      "location","oid","strategy"].contains key
  | _ => true

/-- Explicit encoding and libc locale options preserve this template's physical layout
when they agree with its actual catalog values. -/
def sameLayout (src : DatabaseEntry) (o : DatabaseOption) := match o with
  | .argument "encoding" (.text v) => v.toUpper == src.layout.encoding.toUpper
  | .argument "lc_collate" (.text v) => src.layout.provider == "c" && v == src.layout.collate
  | .argument "lc_ctype" (.text v) => src.layout.provider == "c" && v == src.layout.ctype
  | .argument "locale" (.text v) => src.layout.provider == "c" && v == src.layout.collate && v == src.layout.ctype
  | .argument "location" _ => true
  | .argument key .defaultValue => ["owner","template","encoding","locale","lc_collate","lc_ctype","strategy"].contains key
  | .argument "strategy" (.text v) => ["wal_log","file_copy"].contains v.toLower
  | .argument .. => false
  | _ => true

inductive Transition (s : RoleContract.State) (actor : Entry) (cfg : Settings) (db : DatabaseInventory) : DatabaseDDL → RoleContract.State → Prop where
  | settings (bound : lookup db name = some e) (permission : canOwn s actor e.owner = true)
      (step : SettingsUpdate cfg none (some name) (actor.flags.contains .superuser) edit output) :
      Transition s actor cfg db ⟨name,.settings edit⟩ (withSettings s output)
  | create (right : canCreate actor = true) (unique : (opts.map optionName).Nodup) (limits : validLimits opts = true)
      (ownerBound : ownerName s opts = some owner) (known : owner ∈ s.schema.roles)
      (settable : owner = actor.name ∨ owner ∈ s.schema.settableRoles)
      (template : lookup db (templateName opts) = some src)
      (layout : opts.all (sameLayout src) = true)
      (copy : src.isTemplate = true ∨ canOwn s actor src.owner = true)
      (quiet : src.quiet = true) (ready : src.cloneReady = true)
      (version : src.layout.collationVersion = none ∨ src.layout.collationVersion = src.layout.actualVersion)
      (fresh : name ∉ cfg.databases) (representable : SchemaContract.catalogName name = true) :
      Transition s actor cfg db ⟨name,.create opts⟩ (cloned s cfg db src name owner opts)
  | alter (bound : lookup db name = some e) (permission : canOwn s actor e.owner = true)
      (attributesOnly : flagsOnly opts = true) (unique : (opts.map optionName).Nodup) (limits : validLimits opts = true)
      (canConnect : name ≠ db.current ∨ opts.contains (.allowConnections false) = false) :
      Transition s actor cfg db ⟨name,.alter opts⟩ (withEntry s cfg db (attributes e opts))
  | refreshVersion (bound : lookup db name = some e) (permission : canOwn s actor e.owner = true)
      (sameKind : e.layout.actualVersion.isSome = e.layout.collationVersion.isSome) :
      Transition s actor cfg db ⟨name,.refreshVersion⟩
        (withEntry s cfg db {e with layout := {e.layout with collationVersion := e.layout.actualVersion}})
  | rename (bound : lookup db name = some e) (permission : canOwn s actor e.owner = true) (right : canCreate actor = true)
      (other : name ≠ db.current) (quiet : e.quiet = true) (fresh : newName ∉ cfg.databases) (ok : SchemaContract.catalogName newName = true) :
      Transition s actor cfg db ⟨name,.rename newName⟩ (moveDb s cfg db name newName)
  | ownerNoop (bound : lookup db name = some e) (same : targetName s role = some e.owner) :
      Transition s actor cfg db ⟨name,.owner role⟩ s
  | owner (bound : lookup db name = some e) (target : targetName s role = some newOwner) (known : newOwner ∈ s.schema.roles)
      (permission : canOwn s actor e.owner = true) (right : canCreate actor = true)
      (settable : newOwner = actor.name ∨ newOwner ∈ s.schema.settableRoles) (other : name ≠ db.current) (acl : e.defaultAcl = true) :
      Transition s actor cfg db ⟨name,.owner role⟩ (ownerDependency (withEntry s cfg db {e with owner := newOwner}) newOwner)
  | drop (bound : lookup db name = some e) (permission : canOwn s actor e.owner = true)
      (other : name ≠ db.current) (ordinary : e.isTemplate = false) (quiet : e.quiet = true) (ready : e.dropReady = true) :
      Transition s actor cfg db ⟨name,.drop conditional force⟩ (withoutDb s cfg db name)
  | missing (absent : name ∉ cfg.databases) : Transition s actor cfg db ⟨name,.drop true force⟩ s

/-- DefElem conversion happens before looking up the database or testing
CREATEDB. Numeric booleans accept integer tokens 0 and 1, whereas a
quoted number is a string. Signed limits are formed by applying the
sign to the scanner's nonnegative int32 token. -/
private def decodeFlag (v : DatabaseArgument) : Except String Bool := do
  match v with
  | .numeric raw =>
    match raw.toInt? with
    | some 0 => return false
    | some 1 => return true
    | _ => throw "42601"
  | .text raw =>
    if ["true","on"].contains raw.toLower then return true
    if ["false","off"].contains raw.toLower then return false
    throw "42601"
  | .defaultValue => throw "42601"

private def decodeOption : DatabaseOption → Except String DatabaseOption
  | .argument "connection_limit" _ => throw "42601"
  | .argument "is_template" v => DatabaseOption.isTemplate <$> decodeFlag v
  | .argument "allow_connections" v => DatabaseOption.allowConnections <$> decodeFlag v
  | .connectionLimit n => do
    if n.natAbs > 2147483647 then throw "42601"
    if n < -1 then throw "22023"
    return .connectionLimit n
  | opt => pure opt

/-- Convert the singleton ALTER DATABASE TABLESPACE spelling, retaining
the name that must match the supplied physical destination. Float tokens
remain strings. Ordinary integer tokens use their canonical decimal text. -/
def decodeCommand (cmd : DatabaseDDL) : Except String DatabaseDDL := do
  let some (creating,opts) := (match cmd.edit with
    | .create os => some (true,os)
    | .alter os => some (false,os)
    | _ => none) | return cmd
  unless (opts.map optionName).Nodup do throw "42601"
  if creating then
    unless opts.all createOptionKnown do throw "42601"
  else
    unless opts.all (fun o => ["is_template","allow_connections","connection_limit","tablespace"].contains (optionName o))
      do throw "42601"
    if let [.argument "tablespace" value] := opts then
      match value with
      | .defaultValue => throw "42601"
      | .text n => return ⟨cmd.name,.move n⟩
      | .numeric raw =>
        if let some n := raw.toInt? then
          if n.natAbs ≤ 2147483647 then return ⟨cmd.name,.move (toString n)⟩
        return ⟨cmd.name,.move raw⟩
  let converted ← opts.mapM decodeOption
  return ⟨cmd.name, if creating then .create converted else .alter converted⟩

inductive CheckedTransition (s : RoleContract.State) (actor : Entry) (cfg : Settings) (db : DatabaseInventory)
    (site : Option MoveSite) : DatabaseDDL → RoleContract.State → Prop where
  | ordinary (decoded : decodeCommand raw = .ok cmd) (step : Transition s actor cfg db cmd out) :
      CheckedTransition s actor cfg db site raw out
  | move (decoded : decodeCommand raw = .ok ⟨name,.move dest⟩) (bound : lookup db name = some e) (permission : canOwn s actor e.owner = true) (other : name ≠ db.current)
      (supplied : site = some d) (dbName : d.database = name) (space : d.destination = dest)
      (present : d.present = true) (authorized : d.createAllowed = true) (nonglobal : dest ≠ "pg_global")
      (idle : dest = e.layout.tablespace ∨ (e.quiet = true ∧ d.occupied = false)) :
      CheckedTransition s actor cfg db site raw (withEntry s cfg db {e with layout := {e.layout with tablespace := dest}})

theorem decode_excludes (rejected : decodeCommand raw = .error code)
    (step : CheckedTransition s actor cfg db site raw out) : False := by
  cases step with
  | ordinary decoded _ =>
    rw [rejected] at decoded
    contradiction
  | move decoded _ _ _ _ _ _ _ _ _ _ =>
    rw [rejected] at decoded
    contradiction

def actionError (cmd : DatabaseDDL) : Option String :=
  match cmd.edit with
  | .settings edit => settingAction edit
  | _ => none

structure Certificate (schemas : Option SchemaContract.Context) (roles : Option RoleContract.Catalog) (cmd : DatabaseDDL) (site : Option MoveSite := none) where
  before : RoleContract.State
  grammarAction : actionError cmd = none
  declaredSchema : schemas = some before.schema
  declaredRoles : roles = some before.roles
  inputValid : before.wellFormed = true
  actor : Entry
  actorKnown : before.lookup before.schema.currentUser = some actor
  settings : Settings
  declaredSettings : before.roles.settings = some settings
  inventory : DatabaseInventory
  declaredInventory : settings.databaseInfo = some inventory
  output : RoleContract.State
  outputValid : output.wellFormed = true
  step : CheckedTransition before actor settings inventory site cmd output

theorem not_certified_of_actionError (err : actionError cmd = some code) :
    ¬ Nonempty (Certificate sc rc cmd site) := by
  rintro ⟨c⟩
  simp [c.grammarAction] at err

end SQLean.DatabaseContract
