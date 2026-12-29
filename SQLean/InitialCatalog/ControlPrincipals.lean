import SQLean.InitialCatalog.Access
import SQLean.InitialCatalog.Foreign
import SQLean.InitialCatalog.RoleDefaults
import SQLean.RoleContract.Checker
import SQLean.DatabaseContract.Spec
import SQLean.SchemaExclusions
import SQLean.SchemaContract.Checker
import SQLean.SchemaRelationTargets
import SQLean.SuppliedUtility

/-! First lookups and role edits in an independent PostgreSQL 16.15
bootstrap session. These rules consume a specific outstanding obligation.
The caller separately checks for a supplied catalog before using this
projection. In particular no handler or validator is invoked here. -/
namespace SQLean.InitialCatalog.ControlPrincipals
open Advanced
open Lean (Json toJson)

def relevant : Advanced.Statement → Bool
  | .roleDDL _ | .foreignDDL _ | .foreignTable _ | .databaseDDL _
  | .query _ | .extendedPrivileges _ | .schemaElements .. => true
  | _ => false

inductive Outcome where
  | rejected (rule code : String)
  | changed (rule : String) (after : RoleContract.State)

def Outcome.rule : Outcome → String
  | .rejected r _ | .changed r _ => r

def Outcome.code : Outcome → String
  | .rejected _ code => code
  | .changed .. => "00000"

private def simpleAttribute : RoleAttribute → Bool
  | .password style value =>
    style != .unencrypted && RoleContract.passwordKnown value &&
      value.all fun v => v.utf8ByteSize ≤ 256 && v.toList.all (fun c => ' ' ≤ c && c ≤ '~')
  | .flag .login _ | .connectionLimit _ | .validUntil _ | .sysid _ => true
  | _ => false

/-- This catalog stores only whether a password is absent. Admit fresh
registrations and absent-target ALTER with stock plaintext or NULL input,
leaving verifiers, role memberships and other password policies outside. -/
private def roleDomain (cmd : RoleDDL) : Option String := do
  match cmd.edit with
  | .declaration _ (.named n) attrs =>
    guard (cmd.alias != .group && RoleContract.ordinary n && !roleNames.contains n &&
      attrs.any (fun a => a matches .password ..) && attrs.all simpleAttribute)
    return "role-attributes"
  | .rename n _ =>
    guard (RoleContract.ordinary n && !roleNames.contains n)
    return "role-lookup"
  | .settings req =>
    match req.edit with
    | .set n _ | .reset n =>
      guard (RoleContract.plannerName n)
      return "planner-default"
    | _ => none
  | _ => none

/-- FROM CURRENT persists the displayed TimeZone at the point of the
command. Recheck it through the same stock time-zone hook and scope
authorization used by the explicit SET TIME ZONE form. -/
private def currentZone (cmd : RoleDDL) : Option RoleContract.State := do
  let .settings req := cmd.edit | none
  let .fromCurrent name := req.edit | none
  guard (name.toLower == "timezone" && (RoleContract.roleAction cmd).isNone)
  let s ← settings (.show "timezone")
  let zone ← s.entries.find? (·.name == "TimeZone")
  guard (zone.current == zone.reset && zone.current.display == "UTC")
  let form := GucSpecial.timeZone (.value (.text zone.current.display))
  let explicit := {req with edit := .configuration (.special .implicit form)}
  let .ok after ← RoleDefaults.evaluate ⟨cmd.alias,.settings explicit⟩ | none
  return after

private def role (cmd : RoleDDL) : Option Outcome := do
  if let some s := currentZone cmd then return .changed "current-time-zone" s
  let rule ← roleDomain cmd
  match RoleContract.check (some roleState.schema) (some roleState.roles) cmd with
  | .ok c =>
    guard (c.before == roleState && c.output.wellFormed)
    return .changed rule c.output
  | .error (.invalid d) =>
    guard (d.code.startsWith "postgresql.")
    return .rejected rule (d.code.dropPrefix "postgresql.").toString
  | _ => none

/-- The first named function stops the ordinary no-function walker.
A duplicate earlier in the clause list takes precedence. A present
routine name alone never proves a match for the required signature. -/
private def wrapper (n : Name) (fs : List ForeignFunction) : Option Outcome := do
  guard (ForeignContract.idOK n)
  match ForeignContract.unnamed [] fs with
  | .error .conflict => return .rejected "wrapper-clause" "42601"
  | .error .function =>
    let path ← fs.findSome? (·.function)
    match RoutineLookup.namespaceOf path with
    | .error (.sql code) => return .rejected "wrapper-namespace" code
    | .ok (ns,name) =>
      guard (ns == some "public" || !routineNames.contains name)
      return .rejected "wrapper-routine" "42883"
    | .error .outside => none
  | _ => none

private def foreign (cmd : ForeignDDL) : Option Outcome := do
  match cmd with
  | .wrapper true n fs [] => wrapper n fs
  | .serverCreate .. | .mappingCreate .. =>
    let .rejected code _ ← Foreign.decide? cmd | none
    return .rejected "foreign-dependency" code
  | _ => none

private def compact := "{\"tables\":[]}"

private def foreignTable (cmd : ForeignTableCommand DataType) : Option Outcome := do
  let .define w := cmd | none
  if let some c := SuppliedUtility.check? compact (.foreignTable cmd) then
    if c.outcome matches .reject .foreignLike then
      return .rejected "foreign-like" SuppliedUtility.Problem.foreignLike.state
  -- An absent *first* parent fails before any later parent or server.
  -- Restrict the target to an ordinary fresh name in public and require
  -- an empty list of elements so there is no prior column error.
  let .ordinary (p :: _) := w.origin | none
  let [n] := w.target.path | none
  guard (!w.guarded && TableNamespace.idOK n && w.target.indirection.isEmpty &&
    w.elements.isEmpty && p.indirection.isEmpty && p.path.all TableNamespace.idOK)
  guard (p.path matches [_] | ["public",_])
  let lookup ← SchemaRelationTargets.Foreign.check? compact cmd
  guard (lookup.missing == some p.path)
  return .rejected "foreign-parent" "42P01"

/-- A solitary index targets the newly created namespace, which still
has no tables. Check schema ownership, ACL and namespace creation first. -/
private def schemaIndex (h : CreateSchema) (es : List SchemaElement) : Option Outcome := do
  let [.index ix] := es | none
  guard (!ix.concurrently && TableNamespace.idOK ix.table &&
    SchemaExclusions.issue h es == some .standalone)
  let c ← (SchemaContract.check (some roleSchema) h).toOption
  guard (c.created && ix.schema == some (SchemaContract.schemaName h c.requestedOwner))
  return .rejected "schema-index" "42P01"

def derive? (reason : String) (stmt : Advanced.Statement) : Option Outcome := do
  match reason,stmt with
  | "role.catalog",.roleDDL cmd => role cmd
  | "foreign.catalog",.foreignDDL cmd => foreign cmd
  | "foreign_table.catalog",.foreignTable cmd => foreignTable cmd
  | "database_reference",.query q =>
    let ⟨.error e,_⟩ ← QueryLookup.databaseRange? q | none
    return .rejected "database-range" e.code
  | "database.inventory",.databaseDDL cmd =>
    let .alter [.connectionLimit _] := cmd.edit | none
    let .error code := DatabaseContract.decodeCommand cmd | none
    return .rejected "database-limit" code
  | "extended_privilege.catalog",.extendedPrivileges _ =>
    let .reject code _ ← Access.decide? stmt | none
    return .rejected "privilege-lookup" code
  | "schema.environment",.schemaElements h es => schemaIndex h es
  | _,_ => none

structure Certificate (reason : String) (stmt : Advanced.Statement) where
  outcome : Outcome
  derived : derive? reason stmt = some outcome

def check? (reason : String) (stmt : Advanced.Statement) : Option (Certificate reason stmt) :=
  match h : derive? reason stmt with
  | none => none
  | some out => some ⟨out,h⟩

theorem unique (a b : Certificate reason stmt) : a.outcome = b.outcome :=
  Option.some.inj (a.derived.symm.trans b.derived)

theorem range_failure (c : Certificate "database_reference" (.query q)) :
    ∃ error, QueryLookup.databaseRange q = some (.error error) ∧
      c.outcome = .rejected "database-range" error.code := by
  have h := c.derived
  simp only [derive?] at h
  cases lookup : QueryLookup.databaseRange? q with
  | none => rw [lookup] at h; contradiction
  | some v => cases v with
    | mk r proof =>
      rw [lookup] at h
      cases r with
      | ok _ => contradiction
      | error e => exact ⟨e,proof,(Option.some.inj h).symm⟩

def Certificate.profile {reason stmt} (_ : Certificate reason stmt) :=
  match stmt with
  | .roleDDL _ => RoleContract.profileName
  | .foreignDDL _ => ForeignContract.profileName
  | .foreignTable _ => ForeignTableContract.profileName
  | .schemaElements .. => SchemaContract.profileName
  | .databaseDDL _ => DatabaseContract.profileName
  | .extendedPrivileges _ => ExtendedPrivilegeContract.profileName
  | _ => InitialCatalog.profileName

def Certificate.conditions {reason stmt} (_ : Certificate reason stmt) : List String :=
  match stmt with
  | .roleDDL cmd =>
    if cmd.edit matches .settings _ then RoleDefaults.conditions ++
      ["The idle session has TimeZone UTC and no starting role or database defaults."]
    else roleConditions ++
      ["Stock UTF8 password processing and UTC timestamps. The catalog tracks only password absence. Authentication and credential material are outside the projection."]
  | .foreignDDL _ | .foreignTable _ => Foreign.conditions ++
    ["Stock schemas, functions and search path. No application tables, temporary namespace or installed file_fdw functions."]
  | .extendedPrivileges _ => Access.conditionsFor stmt
  | .databaseDDL _ => ["PostgreSQL 16.15 integer DefElem conversion precedes ALTER DATABASE lookup."]
  | _ => roleConditions ++
    ["Database postgres has the stock PostgreSQL 16.15 namespaces, default search path and no user tables or temporary objects."]

def Certificate.issue (c : Certificate reason stmt) : Option SelectContract.Diagnostic :=
  match c.outcome with
  | .rejected rule code => some ⟨"postgresql." ++ code,"Initial catalog check failed at " ++ rule⟩
  | .changed .. => none

def Certificate.unchanged (c : Certificate reason stmt) : Bool :=
  match c.outcome with
  | .changed _ s => s == roleState
  | .rejected .. => false

def Certificate.fields (c : Certificate reason stmt) : List (String × Json) :=
  match c.outcome with
  | .changed _ s =>
    let catalog := [("outputCatalog",RoleDefaults.report s)]
    if c.unchanged then catalog else ("catalogUnchanged",toJson false) :: catalog
  | .rejected .. => []

def Certificate.report (c : Certificate reason stmt) : Json :=
  Json.mkObj [("rule",toJson c.outcome.rule),("sqlstate",toJson c.outcome.code)]

end SQLean.InitialCatalog.ControlPrincipals
