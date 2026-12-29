import SQLean.ReplicationContract.Checker

namespace SQLean.ReplicationContract.Prerequisites
open Advanced
open Lean (Json toJson)

def tag : Defect → String
  | .option => "option"
  | .connection => "connection"
  | .publications => "publications"
  | .defaultFilter => "default_filter"
  | .declaration .publish => "publish"
  | .declaration .objects => "objects"
  | .declaration .predicate => "row_filter"
  | .declaration .settings => "settings"
  | .declaration .slot => "startup"
  | .declaration .connection => "connection"
  | .declaration .publications => "publications"
  | .declaration .skip => "skip"

def message : Defect → String
  | .option => "An option is absent from the PostgreSQL 16 publication or subscription vocabulary"
  | .connection => "A bare keyword without an assignment is not a libpq connection string"
  | .publications => "A publication name occurs more than once"
  | .defaultFilter => "A publication row filter cannot consist of DEFAULT"
  | .declaration .publish => "The publication options cannot be applied."
  | .declaration .objects => "The publication membership conflicts with its columns, filters or schemas."
  | .declaration .predicate => "The row filter cannot be published as a simple Boolean expression."
  | .declaration .settings => "The requested subscription settings are invalid for this operation."
  | .declaration .slot => "The connection, slot and startup settings are incompatible."
  | .declaration .connection => "The connection string fails local libpq validation."
  | .declaration .publications => "The subscription lists a publication more than once."
  | .declaration .skip => "The requested skip position is not a valid LSN or NONE."

theorem noCertificate {cmd d} (bad : defect cmd = some d) (s) :
    ¬ Nonempty (Certificate s cmd) := by
  rintro ⟨c⟩
  exact defect_no_successor bad c.before c.after c.step

theorem noCompatibleCertificate {cmd d} (bad : obstruction cmd = some d) (s) :
    ¬ Nonempty (Certificate s cmd) := by
  rintro ⟨c⟩
  exact obstruction_no_successor bad c.before c.after c.step

structure Exclusion (cmd : ReplicationDDL) where
  why : Defect
  identified : obstruction cmd = some why
  impossible : ∀ s, ¬ Nonempty (Certificate s cmd)

def exclude? (cmd : ReplicationDDL) : Option (Exclusion cmd) :=
  match h : obstruction cmd with
  | some why => some ⟨why,h,noCompatibleCertificate h⟩
  | none => none

def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return (obj.get? "tables").any (·.getArr?.isOk) &&
    obj.toList.all (fun (k,v) => k == "tables" || (k == "rawModeVariables" && v == Json.arr #[]))

def conditions := [
  "PostgreSQL 16.15 with stock local replication options and libpq parsing. The first SQLSTATE can depend on object lookup, permissions or subscription state.",
  "Publisher connectivity, worker execution, remote slots, transport and synchronization require external evidence."]

private def object : PublicationObject → Json
  | .schema n => Json.mkObj [("kind","schema"),("schema",toJson n)]
  | .table t cols w => Json.mkObj [("kind","table"),("schema",toJson t.schema),("name",toJson t.name),
      ("columns",toJson cols),("filtered",toJson w.isSome)]
  | .invalidContinuation .. => Json.mkObj [("kind","invalid")]

private def edit : ReplicationMembershipEdit → String
  | .add => "add" | .drop => "drop" | .set => "set"

private structure Request where
  operation : String
  name : String
  requires : List String
  options : List ReplicationOption := []
  publications : List String := []
  objects : List PublicationObject := []
  qualifiers : List (String × Json) := []

private def request : ReplicationDDL → Request
  | .publicationCreate name allTables objects options =>
    {operation := "publicationCreate",name,options,objects,qualifiers := [("allTables",toJson allTables)]
     requires := ["database-create","fresh-publication"] ++ (if allTables then ["superuser"] else [])}
  | .publicationOptions name options =>
    {operation := "publicationOptions",name,options,requires := ["publication-owner","publication-options"]}
  | .publicationMembers name action objects =>
    {operation := "publicationMembers",name,objects,qualifiers := [("action",toJson (edit action))]
     requires := ["publication-owner","current-members","schema-and-table-visibility","eligible-columns-and-filters"]}
  | .subscriptionCreate name _ publications options =>
    {operation := "subscriptionCreate",name,publications,options
     requires := ["database-create","subscription-create","fresh-subscription","connection-syntax","slot-policy"]}
  | .subscriptionConnection name _ =>
    {operation := "subscriptionConnection",name,requires := ["subscription-owner","connection-syntax"]}
  | .subscriptionMembers name action publications options =>
    {operation := "subscriptionMembers",name,options,publications,qualifiers := [("action",toJson (edit action))]
     requires := ["subscription-owner","current-publications","refresh-policy"]}
  | .subscriptionSkip name options =>
    {operation := "subscriptionSkip",name,options,requires := ["subscription-owner","skip-and-origin-wal"]}
  | .subscriptionOptions name options =>
    {operation := "subscriptionOptions",name,options,requires := ["subscription-owner","local-options","slot-policy"]}
  | .subscriptionEnabled name enabled =>
    {operation := "subscriptionEnabled",name,qualifiers := [("enabled",toJson enabled)]
     requires := ["subscription-owner"] ++ (if enabled then ["slot-name","worker-start"] else [])}
  | .subscriptionRefresh name options =>
    {operation := "subscriptionRefresh",name,options,requires := ["subscription-owner","enabled","publisher-state"]}
  | .subscriptionDrop name ifExists cascade =>
    {operation := "subscriptionDrop",name,qualifiers := [("ifExists",toJson ifExists),("cascade",toJson cascade)]
     requires := [if ifExists then "owner-if-present" else "subscription-owner","slot-and-worker-state"]}

/-- Connection details can contain secrets. Only list the validation
requirement, public option names and publication membership here. -/
def report (cmd : ReplicationDDL) : Json :=
  let r := request cmd
  Json.mkObj ([("kind",toJson "replication-prerequisites"),("operation",toJson r.operation),("name",toJson r.name),
    ("options",toJson (r.options.map (·.name))),("publications",toJson r.publications),
    ("objects",toJson (r.objects.map object)),("obligations",toJson ("replicationState" :: r.requires)),
    ("obstruction",toJson ((obstruction cmd).map tag)),("conditions",toJson conditions)] ++ r.qualifiers)

end SQLean.ReplicationContract.Prerequisites
