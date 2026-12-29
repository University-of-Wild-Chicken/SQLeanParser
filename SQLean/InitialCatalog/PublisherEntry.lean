import SQLean.InitialCatalog.PublisherAnalysis

/-! Static admission of CREATE SUBSCRIPTION with default startup options.

The stock bootstrap role can issue the request. Its local identity,
declaration and libpq keyword checks are independent of authentication.
The final evidence is a pending publisher request, never a catalog edit.
Neither connection values nor inferred transport outcomes enter the plan. -/
namespace SQLean.InitialCatalog.PublisherEntry
open Advanced
open Lean (Json toJson)
open Replication (fresh)
open ReplicationContract (nameOK transition wellFormed)

def profileName := Replication.publisherProfile

def conditions := Replication.publisherConditions ++ [
  "Standalone top-level command outside a transaction block on a writable primary with stock settings, available replication resources, and no concurrent changes.",
  "Only unquoted dbname and password assignments are admitted together. Neither the default transport endpoint nor an authentication outcome is inferred. The publisher obligation remains required."]

private def slotName (n : Name) : Bool :=
  nameOK n && n.toList.all (fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '_')

/-- Both orders have identical libpq option semantics. Paths, quoted
values, URI syntax, escapes and duplicate keys need a different proof. -/
def acceptedKeys (info : String) : Bool :=
  match PublisherAnalysis.keys? info with
  | some [.dbname,.password] | some [.password,.dbname] => true
  | _ => false

private def authorized : Bool :=
  wellFormed fresh && fresh.superuser && fresh.databaseCreate &&
    fresh.mayCreateSubscription && fresh.subscriptions.isEmpty

private def names (n : Name) (pubs : List Name) : Bool :=
  slotName n && !pubs.isEmpty && pubs.all nameOK && decide pubs.Nodup

/-- The local judgment covers the original command. In particular its
connection string is not replaced with a detached or empty endpoint. -/
inductive Admitted : Advanced.Statement → Name → List Name → Prop where
  | defaults {n info pubs}
      (authority : authorized = true)
      (identities : names n pubs = true)
      (conninfo : acceptedKeys info = true)
      (declaration : ReplicationContract.Declaration.Passed
        (ReplicationContract.Declaration.requirements (.subscriptionCreate n info pubs [])))
      (boundary : transition fresh (.subscriptionCreate n info pubs []) =
        .error (.outside "Creating this subscription requires a publisher connection")) :
      Admitted (.replicationDDL (.subscriptionCreate n info pubs [])) n pubs

structure Certificate (reason : String) (stmt : Advanced.Statement) where
  subscription : Name
  publications : List Name
  pending : reason = "replication.catalog"
  admitted : Admitted stmt subscription publications

private def requireProof (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

def check? (reason : String) (stmt : Advanced.Statement) : Option (Certificate reason stmt) := do
  let ⟨pending⟩ ← requireProof (reason = "replication.catalog")
  match parsed : stmt with
  | .replicationDDL (.subscriptionCreate n info pubs []) =>
    let cmd := ReplicationDDL.subscriptionCreate n info pubs []
    let ⟨authority⟩ ← requireProof (authorized = true)
    let ⟨identities⟩ ← requireProof (names n pubs = true)
    let ⟨keys⟩ ← requireProof (acceptedKeys info = true)
    let requirements := ReplicationContract.Declaration.requirements cmd
    let ⟨passed⟩ ← requireProof (ReplicationContract.Declaration.first requirements = none)
    match step : transition fresh cmd with
    | .error (.outside "Creating this subscription requires a publisher connection") =>
      return ⟨n,pubs,pending,parsed.symm ▸ Admitted.defaults authority identities keys
        ((ReplicationContract.Declaration.clear_iff requirements).mp passed) step⟩
    | _ => none
  | _ => none

variable {reason : String} {stmt : Advanced.Statement}

/-- The ordinary local transition has no successor for an admitted
command. In particular, the admission certificate cannot witness a
successful registration in the detached catalog. -/
theorem Certificate.noLocalSuccess {cmd : ReplicationDDL}
    (c : Certificate reason (.replicationDDL cmd)) (after : ReplicationContract.State) :
    transition fresh cmd ≠ .ok after := by
  obtain ⟨_,_,_,proof⟩ := c
  cases proof with
  | defaults _ _ _ _ boundary => simp [boundary]

def Certificate.plan (c : Certificate reason stmt) : Replication.PublisherPlan :=
  let startup := ReplicationContract.Declaration.startup []
  {subscription := c.subscription, publications := c.publications,
   connectionKey := some "dbname", port := none, enabled := startup.enabled,
   createSlot := startup.createSlot, slotName := some c.subscription,
   copyData := startup.copyData, binary := false, runAsOwner := false}

def Certificate.json (_ : Certificate reason stmt) : Json :=
  Json.mkObj [("status",toJson "required"),("connectionKeys",toJson ["dbname","password"]),
    ("publisherContacted",toJson false),("catalogCertified",toJson false),
    ("remaining",toJson ["transport","authentication","publication-lookup","remote-slot","synchronization"])]

theorem Certificate.requiresPublisher (c : Certificate reason stmt) :
    c.plan.enabled = true ∧ c.plan.createSlot = true ∧ c.plan.copyData = true :=
  ⟨rfl,rfl,rfl⟩

/-- Only the subscription and publication identifiers enter the output. -/
theorem Certificate.redaction {other : Advanced.Statement}
    (a : Certificate reason stmt) (b : Certificate reason other)
    (same : a.subscription = b.subscription) (pubs : a.publications = b.publications) :
    a.plan = b.plan ∧ a.json = b.json := by
  constructor
  · simp [plan,same,pubs]
  · rfl

end SQLean.InitialCatalog.PublisherEntry
