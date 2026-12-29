import SQLean.ObjectPrerequisites
import SQLean.PrivilegeContract.Spec
import SQLean.ExtendedPrivilegeContract.Spec

/-! Executable binding for object, routine, large-object and parameter
privilege prerequisites. The complete snapshot check takes precedence. -/
namespace SQLean.PrivilegePrerequisites
open Advanced
open Lean (Json toJson)
open ObjectPrerequisites (Compact compact? recipient)

def objectConditions := [
  "Complete names, role bindings, expanded object and column ACLs and effective search path for the requested objects. Registered table and sequence names account for shadowing. Registered languages are trusted and registered types manage their own ACLs.",
  "Entries on the selected objects are direct owner grants. The owner's implicit grant options remain independent of the explicit ACL. Hooks, locks and concurrent changes are external."]

def extendedConditions := [
  "Complete routine overloads, rows in expanded schemas, registered large-object addresses, role memberships, parameter aliases, recognized names and prior ACLs.",
  "Direct owner grants include superusers acting as the owner. Hooks, locks and concurrent changes are external."]

def closedConditions := [
  "Each closedPrivilegeNames pair covers the catalog name across the effective lookup, including objects of other kinds, shadowing objects, row types and implicit types. No earlier issuer error, hook or concurrent change intervenes."]

private def closed? (source : String) : Option PrivilegeContract.ClosedNames := do
  let fields ← ((Json.parse source).bind Json.getObj?).toOption
  let doc ← fields.get? "closedPrivilegeNames"
  (Lean.fromJson? doc).toOption

structure Missing (source : String) (s : PrivilegeContract.State) (cmd : ObjectPrivileges) where
  names : PrivilegeContract.ClosedNames
  supplied : closed? source = some names
  code : String
  inspected : PrivilegeContract.firstMissing s names cmd = some code

def missing? (source : String) (s : PrivilegeContract.State) (cmd : ObjectPrivileges) :
    Option (Missing source s cmd) := do
  match supplied : closed? source with
  | none => none
  | some names =>
    match inspected : PrivilegeContract.firstMissing s names cmd with
    | none => none
    | some code => return ⟨names,supplied,code,inspected⟩

theorem Missing.excludes (r : Missing source s cmd) :
    ¬ Nonempty (PrivilegeContract.Certificate (some s) cmd) := by
  rintro ⟨cert⟩
  exact PrivilegeContract.missing_excludes_certificate r.names r.inspected cert

structure ObjectReport (source : String) (cmd : ObjectPrivileges) where
  context : Compact source
  kind : PrivilegeObjectKind
  inspected : PrivilegeContract.targetKind cmd.targets = kind
  issue : Option String
  checked : PrivilegeContract.maskError cmd = issue

def object? (source : String) (cmd : ObjectPrivileges) : Option (ObjectReport source cmd) := do
  return ⟨← compact? source,_,rfl,_,rfl⟩

theorem ObjectReport.excludes (r : ObjectReport source cmd) (bad : r.issue = some failureCode) :
    ¬ Nonempty (PrivilegeContract.Certificate before cmd) := by
  rintro ⟨cert⟩
  exact PrivilegeContract.mask_excludes_certificate (r.checked.trans bad) cert

structure ExtendedReport (source : String) (cmd : ExtendedPrivileges) where
  context : Compact source
  first : ExtendedPrivilegeContract.firstOidError cmd = none

def extended? (source : String) (cmd : ExtendedPrivileges) : Option (ExtendedReport source cmd) := do
  let ctx ← compact? source
  match first : ExtendedPrivilegeContract.firstOidError cmd with
  | some _ => none
  | none => return ⟨ctx,first⟩

private def request : PrivilegeSelection → Json
  | .all cols => Json.mkObj [("all",toJson true),("columns",toJson cols)]
  | .listed items =>
    Json.mkObj [("all",toJson false),("items",toJson (items.map fun x =>
      Json.mkObj [("name",toJson x.name),("columns",toJson x.columns)]))]

private def action : PrivilegeEdit → Json
  | .grant opt => Json.mkObj [("operation",toJson "grant"),("grantOption",toJson opt)]
  | .revoke opt cascade => Json.mkObj [("operation",toJson "revoke"),
      ("optionOnly",toJson opt),("cascade",toJson cascade)]

def obligation (field ty : String) := Json.mkObj [("field",toJson field),("type",toJson ty)]

def report (kind : String) (inputs : List Json) (conditions : List String)
    (edit : PrivilegeEdit) (privileges : PrivilegeSelection) (issuer : Option SchemaRole)
    (grantees : List SchemaRole) (target : Json) : Json :=
  Json.mkObj [("kind",toJson kind),("stage",toJson "catalog-check"),
    ("status",toJson "unsupported"),("resolution",toJson "registration"),
    ("obligations",toJson inputs),("conditions",toJson conditions),
    ("edit",action edit),("privileges",request privileges),("target",target),
    ("grantor",toJson (issuer.map recipient)),("grantees",toJson (grantees.map recipient))]

def ObjectReport.json (r : ObjectReport source cmd) : Json :=
  let paths := match cmd.targets with
    | .objects _ refs => ("paths",toJson (refs.map fun t => t.database.toList ++ t.schema.toList ++ [t.name]))
    | .inSchemas _ schemas => ("schemas",toJson schemas)
  let target := Json.mkObj [("catalog",toJson (PrivilegeContract.catalogOf r.kind)),
    ("kind",toJson r.kind.sql),paths]
  let result := report "object-privilege-prerequisites" [obligation "privilegeState" "PrivilegeContract.State"]
    objectConditions cmd.edit cmd.privileges cmd.grantor cmd.grantees target
  if r.issue.isSome then
    (result.setObjVal! "status" (toJson "invalid")).setObjVal! "resolution" (toJson "privilege-refutation")
  else result

private def routineKind : DroppedRoutineKind → String
  | .function => "FUNCTION" | .procedure => "PROCEDURE" | .routine => "ROUTINE"

private def extendedTarget : ExtendedPrivilegeTargets → Json
  | .routines k ids => Json.mkObj [("catalog",toJson "pg_proc"),("kind",toJson (routineKind k)),
      ("routines",toJson (ids.map fun t => Json.mkObj [("path",toJson t.path),
        ("arity",toJson (t.arguments.map List.length))]))]
  | .routinesInSchemas k schemas =>
    Json.mkObj [("catalog",toJson "pg_proc"),("kind",toJson (routineKind k)),("schemas",toJson schemas)]
  | .largeObjects ids => Json.mkObj [("catalog",toJson "pg_largeobject"),("oids",toJson ids)]
  | .parameters paths => Json.mkObj [("catalog",toJson "pg_parameter_acl"),("paths",toJson paths),
      ("customNames",toJson (paths.map fun p => GucContract.customName (String.intercalate "." p)))]

def ExtendedReport.json (_r : ExtendedReport source cmd) : Json :=
  report "extended-privilege-prerequisites"
    [obligation "routineDropState" "RoutineDropContract.State",
      obligation "extendedPrivilegeState" "ExtendedPrivilegeContract.State"]
    extendedConditions cmd.edit cmd.privileges cmd.grantor cmd.grantees (extendedTarget cmd.targets)

end SQLean.PrivilegePrerequisites
