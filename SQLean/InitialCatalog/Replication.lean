import SQLean.InitialCatalog.Query
import SQLean.ReplicationContract.Spec

/-! Logical replication in the fresh PostgreSQL 16.15 database. All
commands start from the same empty replication inventory. Existing system
relations cannot enter the ordinary missing-table judgment. -/
namespace SQLean.InitialCatalog
open Advanced ReplicationContract

def replicationConditions : List String :=
  ["The bootstrap superuser sqlean_test is connected to postgres with public as the creation schema. There are no publications, subscriptions, replication origins, slots, user tables or temporary objects.",
   "The relation projection contains only user tables. System relations have a separate exclusion check. The server has the stock WAL configuration, libpqwalreceiver and no event triggers or concurrent catalog changes.",
   "Standalone subscription checks use the stock libpq 16 keyword inventory. Only disconnected subscriptions can be accepted. No worker is started, no publisher is contacted and no remote slot or publication state is assumed."]

namespace Replication

def fresh : ReplicationContract.State :=
  { actor := "sqlean_test", superuser := true, databaseCreate := true, mayCreateSubscription := true
    ownedRoles := roleNames, database := "postgres"
    schemas := ["information_schema","pg_catalog","pg_toast","public"]
    usableSchemas := ["information_schema","pg_catalog","pg_toast","public"]
    searchPath := ["pg_catalog","public"], currentSchema := some "public"
    relations := [], publications := [], subscriptions := [] }

/-- A catalog relation with a catalog row type denotes a system table or
view, not an index. The inventory gate checks this against pg_class. Only
an isolated target without columns or row filters reaches this rule. -/
private def systemObject : PublicationObject → Bool
  | .schema (some "pg_catalog") => true
  | .table t [] none => t.database.isNone && t.schema.all (· == "pg_catalog") &&
      relationNames.contains t.name && catalogNames.contains t.name
  | _ => false

private def ordinaryObject : PublicationObject → Bool
  | .schema none => true
  | .schema (some n) => nameOK n && (n == "public" || unknownSchema n)
  | .table t _ _ => t.database.isNone && nameOK t.name && t.schema.all nameOK &&
      (t.schema == some "public" || t.schema.any unknownSchema ||
      (t.schema.all (· == "pg_catalog") && !relationNames.contains t.name))
  | .invalidContinuation .. => false

/-- In the pinned pg_catalog inventory, the only pg_class rows without
a companion row type are indexes. Opening one as a table fails before
checking whether the relation can be published. -/
private def indexObject : PublicationObject → Bool
  | .table t columns none => t.database.isNone && t.schema.all (· == "pg_catalog") &&
      columns.all nameOK && relationNames.contains t.name && !catalogNames.contains t.name
  | _ => false

/-- Local validation of a disconnected subscription's explicit slot name.
Require exactly one publication and no competing option failures. The slot
identifier is recorded locally without opening or creating a remote slot. -/
private def localSlot (pubs : List Name) (os : List ReplicationOption) : Bool :=
  pubs.length == 1 && (os.length == 2 || (os.length == 3 && os.any (fun o =>
    o.name == "binary" && !o.integer && o.value.any (fun v => ["true","false"].contains v.toLower)))) &&
    os.any (fun o => o.name == "slot_name" && !o.integer && o.value.any (fun n =>
      nameOK n && n != "none" && n.toList.all (fun c => c.toNat < 128))) &&
    os.any (fun o => o.name == "connect" && !o.integer && o.value.map String.toLower == some "false")

/-- Gate the projection by the names it can resolve. ALTER and DROP only
need a missing publication or subscription. A prospective CREATE may
neither use a publisher nor carry arbitrary libpq options. -/
def admissible : ReplicationDDL → Bool
  | .publicationCreate n _ objects _ => nameOK n && objects.all ordinaryObject
  | .subscriptionCreate n c pubs os =>
    nameOK n && pubs.all nameOK &&
    ((connOK c && slotConflict os) || (disconnectedConnOK c && decide (os.map (·.name)).Nodup &&
      os.any (fun o => o.name == "connect" && o.value.map String.toLower == some "false") &&
      (localSlot pubs os || os.all (fun o => o.name != "slot_name" || o.value == some "none"))))
  | .publicationOptions n _ | .publicationMembers n .. | .subscriptionConnection n _
  | .subscriptionEnabled n _ | .subscriptionRefresh n _ | .subscriptionSkip n _
  | .subscriptionMembers n .. | .subscriptionOptions n _ | .subscriptionDrop n .. => nameOK n

/-- Keyword entries of PQconninfoParse("") in the stock libpq 16 build,
plus the accepted legacy alias requiressl. -/
private def connKeys :=
  ["service","user","password","passfile","channel_binding","connect_timeout",
   "dbname","host","hostaddr","port","client_encoding","options","application_name",
   "fallback_application_name","keepalives","keepalives_idle","keepalives_interval",
   "keepalives_count","tcp_user_timeout","sslmode","sslcompression","sslcert","sslkey",
   "sslcertmode","sslpassword","sslrootcert","sslcrl","sslcrldir","sslsni","requirepeer",
   "require_auth","ssl_min_protocol_version","ssl_max_protocol_version","gssencmode",
   "krbsrvname","gsslib","gssdelegation","replication","target_session_attrs",
   "load_balance_hosts","requiressl"]

/-- A bare word lacks an equals sign. An unrecognized single assignment
is rejected by the connection string parser before publisher access. -/
private def malformed (info : String) : Bool :=
  let token := fun (s : String) => !s.isEmpty && s.toList.all
    (fun c => c.toNat < 128 && (c.isAlphanum || c == '_'))
  match info.splitOn "=" with
  | [key] => token key
  | [key,value] => token key && token value && !connKeys.contains key
  | _ => false

private def slotIdentifier (n : String) : Bool :=
  nameOK n && n.toList.all (fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '_')

/-- These local checks precede publisher access. Do not propagate
a duplicate-publication error past unknown option or connection syntax.
A quoted uppercase slot name is an identifier candidate, distinct from
the lowercase special value. -/
private def admissionError (n info : String) (pubs : List Name)
    (os : List ReplicationOption) : Option String := do
  guard (nameOK n && connOK info && !pubs.isEmpty && pubs.all nameOK)
  match os with
  | [] =>
    guard (!decide pubs.Nodup)
    return "42710"
  | [a,b] =>
    guard ([a,b].all fun o => o.name == "connect" && !o.integer &&
      o.value.any (fun v => ["true","false"].contains v.toLower))
    return "42601"
  | [o] =>
    guard (o.name == "slot_name" && !o.integer && pubs.length == 1)
    let v ← o.value
    guard (nameOK v && v.toList.all (fun c => c.toNat < 128) && !slotIdentifier v)
    return "42602"
  | _ => none

/-- Resolve checks that are specific to the stock catalog and installation.
General transition failures keep their own dependent evidence. -/
def special : ReplicationDDL → Option String
  | .subscriptionCreate n info pubs os =>
    if nameOK n && pubs.length == 1 && pubs.all nameOK && malformed info &&
        (os.isEmpty || (os.length == 1 && os.all (fun o =>
          o.name == "create_slot" && o.value.isNone && !o.integer))) then some "42601"
    else admissionError n info pubs os
  | .publicationCreate n false [obj] [] =>
    if nameOK n && systemObject obj then some "22023"
    else if nameOK n && indexObject obj then some "42809" else none
  | .publicationCreate n _ [] [o] =>
    if nameOK n && !["publish","publish_via_partition_root"].contains o.name then some "42601" else none
  | _ => none

inductive Rejection (cmd : ReplicationDDL) where
  | system (h : special cmd = some "22023")
  | indexSource (h : special cmd = some "42809")
  | syntaxError (h : special cmd = some "42601")
  | slotName (h : special cmd = some "42602")
  | duplicatePublication (h : special cmd = some "42710")
  | localFailure (code : String) (scope : admissible cmd = true)
      (wf : wellFormed fresh = true) (failure : transition fresh cmd = .error (.invalid code))

/-- A statically admitted subscription request. There is no successor
catalog here. Connection details are classified without copying their
values, except for a validated numeric port. -/
structure PublisherPlan where
  subscription : Name
  publications : List Name
  connectionKey : Option String
  port : Option Nat
  enabled : Bool
  createSlot : Bool
  slotName : Option Name
  copyData : Bool
  binary : Bool
  runAsOwner : Bool

def publisherProfile := "sqlean-pg16-subscription-admission-v0.1"

def publisherConditions :=
  ["Standalone CREATE SUBSCRIPTION in a fresh PostgreSQL 16.15 database postgres as the bootstrap superuser sqlean_test. No local subscriptions or event triggers.",
   "Only local names, privileges, supported options and a restricted libpq connection string are checked. The stock libpqwalreceiver and libpq 16 build with SSL are available.",
   "Execution requires a successful publisher connection. Transport, authentication, publication lookup, remote slot actions and synchronization can fail. No publisher contact or catalog successor is certified."]

private def hostToken (s : String) : Bool :=
  nameOK s && s.toList.all fun c => c.toNat < 128 && (c.isAlphanum || c == '_' || c == '-' || c == '.')

/-- libpq replaces earlier host options with the last one. Accept simple
unquoted repeated hosts only after validating each assignment. The public
plan retains the option class, never the address. -/
private def endpoint (c : String) : Option (Option String × Option Nat) := do
  if c.isEmpty then return (none,none)
  if c.contains ' ' then
    let entries := c.splitOn " "
    guard (entries.length ≤ 16 && entries.all fun entry =>
      match entry.splitOn "=" with
      | ["host",v] => hostToken v
      | _ => false)
    return (some "host",none)
  let [key,v] := c.splitOn "=" | none
  guard (nameOK v)
  match key with
  | "port" =>
    guard (v.length ≤ 5 && v.toList.all Char.isDigit)
    let p ← v.toNat?
    guard (0 < p && p ≤ 65535)
    return (some key,some p)
  | "dbname" | "host" =>
    guard (hostToken v)
    return (some key,none)
  | "requiressl" =>
    guard (v == "0" || v == "1")
    return (some key,none)
  | _ => none

/-- Validate CREATE defaults with connect=true. In particular, disabling
the slot does not disable publisher contact. With slot_name=NONE both
enabled and create_slot must be explicitly false. -/
def publisherPlan (cmd : ReplicationDDL) : Option PublisherPlan := do
  let .subscriptionCreate n c pubs os := cmd | none
  guard (fresh.superuser && fresh.subscriptions.isEmpty && nameOK n &&
    !pubs.isEmpty && pubs.all nameOK && pubs.Nodup && (os.map (·.name)).Nodup)
  let (key,port) ← endpoint c
  let mut enabled := true
  let mut createSlot := true
  let mut copyData := true
  let mut binary := false
  let mut runAsOwner := false
  let mut slotName := some n
  for o in os do
    guard (!o.integer)
    let some v := o.value | none
    if o.name == "slot_name" then
      slotName := if v == "none" then none else some v
    else
      guard (v.toLower == "false" || v.toLower == "true")
      let b := v.toLower == "true"
      match o.name with
      | "connect" => guard b
      | "enabled" => enabled := b
      | "create_slot" => createSlot := b
      | "copy_data" => copyData := b
      | "binary" => binary := b
      | "run_as_owner" => runAsOwner := b
      | _ => none
  guard (slotName.all slotIdentifier && (slotName.isSome || (!enabled && !createSlot)))
  return ⟨n,pubs,key,port,enabled,createSlot,slotName,copyData,binary,runAsOwner⟩

structure Admission (cmd : ReplicationDDL) where
  plan : PublisherPlan
  input : wellFormed fresh = true
  localChecks : publisherPlan cmd = some plan

def admission? (cmd : ReplicationDDL) : Option (Admission cmd) :=
  if wf : wellFormed fresh = true then
    match h : publisherPlan cmd with
    | some plan => some ⟨plan,wf,h⟩
    | none => none
  else none

end Replication

/-- For success, use the ordinary ReplicationContract.check certificate
on this exact state. Unsupported transitions never yield an inventory. -/
def replication (cmd : ReplicationDDL) :
    Option (Except (SelectContract.Diagnostic × Replication.Rejection cmd) ReplicationContract.State) :=
  match h : Replication.special cmd with
  | some "22023" => some (.error (⟨"postgresql.22023","System objects cannot be published"⟩,.system h))
  | some "42809" => some (.error (⟨"postgresql.42809","An index cannot be opened as a publication table"⟩,.indexSource h))
  | some "42602" => some (.error (⟨"postgresql.42602","Invalid replication slot name"⟩,.slotName h))
  | some "42710" => some (.error (⟨"postgresql.42710","A publication name was repeated"⟩,.duplicatePublication h))
  | some "42601" => some (.error (⟨"postgresql.42601","Invalid replication option or connection string"⟩,.syntaxError h))
  | _ =>
    if scope : Replication.admissible cmd = true then
      if wf : wellFormed Replication.fresh = true then
        match step : transition Replication.fresh cmd with
        | .ok _ => some (.ok Replication.fresh)
        | .error (.invalid code) =>
          some (.error (⟨"postgresql." ++ code,"A local replication precondition fails"⟩,
                        .localFailure code scope wf step))
        | .error (.outside _) => none
      else none
    else none

end SQLean.InitialCatalog
