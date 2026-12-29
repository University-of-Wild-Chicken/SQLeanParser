import SQLean.InitialCatalog.Standalone
import SQLean.ReplicationContract.Prerequisites

/-! Independent local PostgreSQL 16.15 logical replication transitions
for closed, empty user table input. An edit starts with an owned target.
Every result exposes that premise, including unsuccessful edits. -/
namespace SQLean.ReplicationContract.Transitions
open Advanced
open Lean (Json toJson)

def conditions := [
  "Each statement starts independently as sqlean_test, the PostgreSQL 16.15 bootstrap superuser in postgres. The search path is pg_catalog, public with public current. The displayed schemas and local replication inventories are complete. There are no user tables, temporary objects, event triggers or concurrent changes.",
  "CREATE starts empty. Publication edits start with an owned publication on public and pub_test1. Subscription edits and drops start with an owned, disabled, slotless subscription storing dbname=offline. No worker, synchronization, slot or remote action is assumed.",
  "Stock libpq and libpqwalreceiver, no connection defaults or service overrides, standalone top-level execution. Stored connection text is elided. A local declaration does not establish publisher reachability, remote publication or slot existence."]

private def base : State :=
  let fresh := InitialCatalog.Replication.fresh
  let schemas := fresh.schemas ++ ["sch1","sch2","pub_test","testpub_rf_schema2","pubme","pubme2",
    "addr_nsp","CURRENT_SCHEMA","alter1","alter2","pub_test2","pub_test1","testpub_rf_schema1"]
  {fresh with schemas, usableSchemas := schemas}

private def schemaObject : PublicationObject → Bool
  | .schema none => true
  | .schema (some n) => nameOK n && !n.startsWith "pg_" && n != "information_schema"
  | _ => false

private def publication (n : Name) : State :=
  let p : Publication := {name := n, owner := base.actor, allTables := false, schemas := ["public","pub_test1"]}
  {base with publications := [p]}

private def subscription (n : Name) : State :=
  let sub : Subscription := {
    name := n, owner := base.actor, connection := "dbname=offline"
    publications := ["testpub1","testpub2","remote"], slotName := none
    wal := some ⟨0,0⟩, localOptions := some {} }
  {base with subscriptions := [sub]}

def seed? (source : String) (cmd : ReplicationDDL) : Option State := do
  guard (Prerequisites.compact source && (obstruction cmd).isNone)
  let .ok obj := Json.parse source >>= Json.getObj? | none
  guard (obj.get? "tables" == some (.arr #[]))
  match cmd with
  | .publicationCreate n _ xs _ =>
    guard (nameOK n && (xs.all schemaObject || InitialCatalog.Replication.special cmd == some "22023"))
    return base
  | .publicationMembers n _ xs =>
    guard (xs.all schemaObject)
    return publication n
  | .publicationOptions n _ => return publication n
  | .subscriptionCreate _ _ _ os =>
    guard ((InitialCatalog.Replication.admissible cmd && !(Declaration.startup os).connect) ||
      (InitialCatalog.Standalone.decide? (.replicationDDL cmd)).isSome)
    return base
  | .subscriptionConnection n _ | .subscriptionMembers n .. | .subscriptionOptions n _
  | .subscriptionEnabled n _ | .subscriptionRefresh n _ | .subscriptionSkip n _ | .subscriptionDrop n .. =>
    return subscription n

/-- Extend the supplied-state rules only for single local settings on
the inactive subscription. synchronous_commit is carried separately since
the older supplied-state format does not include it. -/
def setting? (s : State) (cmd : ReplicationDDL) : Option (State × String) := do
  let .subscriptionOptions n [o] := cmd | none
  let [sub] := s.subscriptions | none
  guard (s.superuser && n == sub.name && !sub.enabled && !sub.syncing && Declaration.settings [o])
  let opts ← sub.localOptions
  let replace := fun (v : Subscription) => ({s with subscriptions := [v]}, "off")
  let update := fun (v : LocalOptions) => replace {sub with localOptions := some v}
  match o.name with
  | "password_required" => return replace {sub with passwordRequired := ← Declaration.boolean o}
  | "disable_on_error" => return update {opts with disableOnError := ← Declaration.boolean o}
  | "run_as_owner" => return update {opts with runAsOwner := ← Declaration.boolean o}
  | "streaming" =>
    let value ← if o.value == some "parallel" then pure "parallel"
      else do pure (if ← Declaration.boolean o then "on" else "off")
    return update {opts with streaming := value}
  | "origin" =>
    let value ← o.value
    guard (["any","none"].contains value)
    return update {opts with origin := value}
  | "synchronous_commit" =>
    let value ← o.value
    guard (["local","on","off","remote_write","remote_apply"].contains value)
    return (s, value)
  | _ => none

inductive Step (s : State) (cmd : ReplicationDDL) : Option String → State → String → Prop where
  | localEdit (cert : Certificate (some s) cmd) : Step s cmd none cert.after "off"
  | refused (failure : transition s cmd = .error (.invalid state)) : Step s cmd (some state) s "off"
  | system (excluded : InitialCatalog.Replication.special cmd = some "22023") :
      Step s cmd (some "22023") s "off"
  | port (excluded : InitialCatalog.Standalone.Refuted (.replicationDDL cmd) state) :
      Step s cmd (some state) s "off"
  | setting (outside : transition s cmd = .error (.outside reason))
      (edit : setting? s cmd = some (next,value)) : Step s cmd none next value

structure Receipt (source : String) (cmd : ReplicationDDL) where
  before : State
  after : State
  syncCommit : String
  issue : Option String
  seed : seed? source cmd = some before
  input : wellFormed before = true
  step : Step before cmd issue after syncCommit
  output : wellFormed after = true

theorem refused_unchanged {s cmd code next value} (h : Step s cmd (some code) next value) :
    next = s ∧ value = "off" := by
  cases h <;> exact ⟨rfl,rfl⟩

def check? (source : String) (cmd : ReplicationDDL) : Option (Receipt source cmd) := do
  match seed : seed? source cmd with
  | none => none
  | some s =>
    if input : wellFormed s then
      if excluded : InitialCatalog.Replication.special cmd = some "22023" then
        return ⟨s,s,_,_,seed,input,.system excluded,input⟩
      if let some ⟨code,proof⟩ := InitialCatalog.Standalone.decide? (.replicationDDL cmd) then
        return ⟨s,s,_,some code,seed,input,.port proof,input⟩
      match step : transition s cmd with
      | .error (.invalid code) => return ⟨s,s,_,some code,seed,input,.refused step,input⟩
      | .error (.outside _) =>
        match edit : setting? s cmd with
        | some (next,value) =>
          if output : wellFormed next then
            return ⟨s,next,value,none,seed,input,.setting step edit,output⟩
          none
        | none => none
      | .ok next =>
        if output : wellFormed next then
          return ⟨s,next,_,none,seed,input,.localEdit ⟨s,next,rfl,input,step,output⟩,output⟩
        none
    else none

private def snapshot (s : State) (syncCommit : String) : Json :=
  let subs := s.subscriptions.map fun sub => Json.mkObj [
    ("name",toJson sub.name),("owner",toJson sub.owner),("publications",toJson sub.publications),
    ("slotName",toJson sub.slotName),("enabled",toJson sub.enabled),("binary",toJson sub.binary),
    ("passwordRequired",toJson sub.passwordRequired),("synchronousCommit",toJson syncCommit),
    ("syncing",toJson sub.syncing),("wal",toJson sub.wal),("localOptions",toJson (sub.localOptions.getD {}))]
  let pubs := s.publications.map fun p => {p with schemas := p.schemas.mergeSort}
  Json.mkObj [("publications",toJson pubs),("subscriptions",toJson subs)]

def Receipt.unchanged (r : Receipt source cmd) : Bool :=
  r.before == r.after && r.syncCommit == "off"

def Receipt.json (r : Receipt source cmd) : Json :=
  Json.mkObj [("schemas",toJson r.before.schemas),("before",snapshot r.before "off"),
    ("after",snapshot r.after r.syncCommit),("sqlstate",toJson r.issue),
    ("connectionChanged",toJson (r.before.subscriptions.map (·.connection) != r.after.subscriptions.map (·.connection)))]

end SQLean.ReplicationContract.Transitions
