import Lean.Data.Json
import SQLean.InitialCatalog.Replication
import SQLean.ReplicationContract.Checker

/-! Offline subscription registration and initial publication lookups.
The conninfo checker is deliberately smaller than the libpq grammar.
Only unquoted, unescaped assignments are admitted. A detached
subscription stores the string without resolving any network endpoint. -/
namespace SQLean.InitialCatalog.PublisherAnalysis
open Advanced
open Lean (Json toJson)
open ReplicationContract (nameOK transition wellFormed)
open Replication (fresh)

def profileName := "sqlean-pg16-stock-publisher-analysis-v0.1"

def conditions := replicationConditions ++ [
  "PostgreSQL 16.15 with stock information_schema relations, each with a composite type. The local replication catalogs start empty for each statement.",
  "Disconnected subscriptions use libpq 16 keyword parsing alone. Connection values are stored locally and omitted from this report. No connection, authentication, transport, publisher reachability or remote slot is certified."]

def relevant : Advanced.Statement → Bool
  | .replicationDDL (.subscriptionCreate ..) | .replicationDDL (.subscriptionConnection ..)
  | .replicationDDL (.subscriptionOptions ..) | .replicationDDL (.publicationCreate ..)
  | .replicationDDL (.publicationMembers ..) => true
  | _ => false

inductive Keyword where
  | host | port | user | dbname | password
  deriving BEq, DecidableEq, Repr

def Keyword.label : Keyword → String
  | .host => "host"
  | .port => "port"
  | .user => "user"
  | .dbname => "dbname"
  | .password => "password"

private def keyword (entry : String) : Option Keyword := do
  let [key,value] := entry.splitOn "=" | none
  guard (nameOK value && value.toList.all fun c =>
    c.toNat < 128 && (c.isAlphanum || c == '-' || c == '_' || c == '.'))
  match key with
  | "host" => return .host
  | "user" => return .user
  | "dbname" => return .dbname
  | "password" => return .password
  | "port" =>
    -- Port range validation belongs to connection establishment.
    guard (value.toList.all Char.isDigit)
    return .port
  | _ => none

/-- PQconninfoParse accepts each of these assignments as a distinct
keyword/value pair. No service lookup, file access, URI expansion, or
pass-through of a quoted value is assumed. -/
def keys? (connection : String) : Option (List Keyword) := do
  let parts := connection.splitOn " "
  guard (parts.length ≤ 5)
  let keys ← parts.mapM keyword
  guard (!keys.isEmpty && keys.Nodup)
  return keys

private def identifier (s : Name) := nameOK s && s.toList.all fun c =>
  ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '_'

private def detachedOptions (opts : List ReplicationOption) : Bool :=
  opts.any (fun o => o.name == "connect" && o.value.map String.toLower == some "false") &&
    decide (opts.map (·.name)).Nodup &&
    opts.all (fun o => !o.integer && ["connect","binary"].contains o.name &&
      o.value.any (fun v => ["true","false"].contains v.toLower))

structure Registration where
  name : Name
  publications : List Name
  keys : List Keyword
  binary : Bool

/-- This rule concerns only the initial row, before any worker,
relation synchronization or contact with a publisher. It retains the
original connection internally, separately from the public projection. -/
def Registration.row (r : Registration) (connection : String) : ReplicationContract.Subscription :=
  {name := r.name, owner := fresh.actor, connection, publications := r.publications,
   slotName := some r.name, binary := r.binary, wal := some ⟨0,0⟩}

theorem Registration.disabled (r : Registration) (connection : String) :
    (r.row connection).enabled = false ∧ (r.row connection).syncing = false ∧
    (r.row connection).connection = connection := ⟨rfl,rfl,rfl⟩

def Registration.json (r : Registration) (connection : String) : Json :=
  let s := r.row connection
  Json.mkObj [("name",toJson s.name),("owner",toJson s.owner),("publications",toJson s.publications),
    ("slotName",toJson s.slotName),("enabled",toJson s.enabled),("binary",toJson s.binary),
    ("passwordRequired",toJson s.passwordRequired),("synchronousCommit",toJson "off"),
    ("syncing",toJson s.syncing),("wal",toJson s.wal),("localOptions",toJson (s.localOptions.getD {}))]

theorem Registration.redacted (r : Registration) (a b : String) : r.json a = r.json b := rfl

/-- Check the option, authority and default-slot premises on the
original parsed command. An absent connect flag requests a connection. -/
def detached (cmd : ReplicationDDL) : Option Registration := do
  let .subscriptionCreate n info pubs opts := cmd | none
  guard (fresh.superuser && fresh.databaseCreate && fresh.mayCreateSubscription &&
    fresh.subscriptions.isEmpty && identifier n && !pubs.isEmpty && pubs.all nameOK &&
    pubs.Nodup && detachedOptions opts && (ReplicationContract.obstruction cmd).isNone)
  let keys ← keys? info
  let binary := opts.any (fun o => o.name == "binary" && o.value.map String.toLower == some "true")
  return ⟨n,pubs,keys,binary⟩

theorem detached_requires_false {n info pubs opts row}
    (h : detached (.subscriptionCreate n info pubs opts) = some row) :
    opts.any (fun o => o.name == "connect" && o.value.map String.toLower == some "false") = true := by
  by_cases absent : opts.any (fun o => o.name == "connect" && o.value.map String.toLower == some "false") = true
  · exact absent
  have no : detachedOptions opts = false := by simp [detachedOptions,absent]
  simp [detached,no,guard] at h
  cases h

inductive Decision (cmd : ReplicationDDL) where
  | registered (row : Registration) (checked : detached cmd = some row)
  | missing (rule state detail : String) (checked : transition fresh cmd = .error (.invalid state))

private def absent (cmd : ReplicationDDL) (rule state detail : String) : Option (Decision cmd) := do
  match h : transition fresh cmd with
  | .error (.invalid code) =>
    if ok : code = state then return .missing rule state detail (by rwa [← ok])
    none
  | _ => none

private def optionOK (o : ReplicationOption) : Bool :=
  !o.integer && o.value.any fun v => match o.name with
    | "run_as_owner" => ["true","false"].contains v.toLower
    | "streaming" => ["parallel","on","off"].contains v.toLower
    | _ => false

private def derive (cmd : ReplicationDDL) : Option (Decision cmd) := do
  match cmd with
  | .subscriptionCreate .. =>
    let ⟨r,h⟩ ← (detached cmd).attach
    return .registered r h
  | .subscriptionConnection n info =>
    guard (nameOK n && (keys? info).isSome)
    absent cmd "subscription-connection" "42704" "The subscription does not exist"
  | .subscriptionOptions n opts =>
    guard (nameOK n && !opts.isEmpty && (opts.map (·.name)).Nodup && opts.all optionOK)
    absent cmd "subscription-options" "42704" "The subscription does not exist"
  | .publicationMembers n .add [.table t [] none] =>
    guard (nameOK n && nameOK t.name && t.database.isNone && t.schema == some "pg_temp")
    absent cmd "publication-lookup" "42704" "The publication does not exist"
  | .publicationCreate n false [.table t [] none] [] =>
    -- All stock information_schema relations have a row type. The
    -- converse does not hold, so never infer presence here.
    guard (nameOK n && nameOK t.name && t.database.isNone && t.schema == some "information_schema" &&
      !informationSchemaNames.contains t.name)
    absent cmd "publication-relation" "42P01" "The information_schema relation does not exist"
  | _ => none

structure Result where
  cmd : ReplicationDDL
  initial : wellFormed fresh = true
  decision : Decision cmd

def Result.issue (r : Result) : Option SelectContract.Diagnostic :=
  match r.decision with
  | .registered .. => none
  | .missing _ state message _ => some ⟨"postgresql." ++ state,message⟩

def Result.unchanged (r : Result) : Bool := r.issue.isSome

def Result.json (r : Result) : Json :=
  let (rule,state,keys,effect) := match r.decision with
    | .registered row _ =>
      let conn := match r.cmd with | .subscriptionCreate _ c .. => c | _ => ""
      ("detached-subscription","00000",row.keys.map Keyword.label,row.json conn)
    | .missing rule state _ _ => (rule,state,[],Json.null)
  Json.mkObj [("rule",toJson rule),("sqlstate",toJson state),("connectionKeys",toJson keys),
    ("effect",effect)]

def check? (reason : String) (stmt : Advanced.Statement) : Option Result := do
  guard (reason == "replication.catalog")
  let .replicationDDL cmd := stmt | none
  if wf : wellFormed fresh then return ⟨cmd,wf,← derive cmd⟩
  none

end SQLean.InitialCatalog.PublisherAnalysis
