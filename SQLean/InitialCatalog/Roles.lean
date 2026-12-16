import SQLean.InitialCatalog.Settings
import SQLean.RoleContract.Json

/-! The initial cluster-wide role catalog for a password-free PostgreSQL
16.15 bootstrap session. This projection is separate from the session GUC
registry. It includes direct membership grants, database privileges and
the effective flags needed by RoleContract's declaration and removal rules.
The native gate compares each successor with a rolled-back catalog scan. -/
namespace SQLean.InitialCatalog
open Advanced

def roleConditions : List String :=
  ["The connected database is postgres in a freshly initialized PostgreSQL 16.15 cluster with a password-free bootstrap superuser named sqlean_test.",
   "The current and session users are sqlean_test. Role attributes, memberships, database ACLs, namespaces and session settings retain their initdb defaults.",
   "Role changes are standalone. No auto_explain library is loaded. No concurrent catalog updates, authentication hooks or external password policies apply."]

private def bootstrap := "sqlean_test"

def roleSchema : SchemaContract.Context :=
  { roles := roleNames, currentUser := bootstrap, sessionUser := bootstrap
    databaseCreate := true, settableRoles := roleNames
    namespaces := [⟨"information_schema",bootstrap⟩, ⟨"pg_catalog",bootstrap⟩,
                   ⟨"pg_toast",bootstrap⟩, ⟨"public","pg_database_owner"⟩] }

private def catalogEntry (name : String) : RoleContract.Entry :=
  { name, flags := if name == bootstrap then RoleFlag.all else [.inheritRole]
    admin := true, dropClear := false, passwordFree := true
    connectionLimit := some (-1), validUntil := some none }

private def stockGrants : RoleContract.MembershipGraph :=
  { edges := ["pg_read_all_settings","pg_read_all_stats","pg_stat_scan_tables"].map
      fun role => ⟨role,"pg_monitor",bootstrap,false,true,true⟩
    objectClear := [], databaseOwner := bootstrap, databaseCreateGrantees := [bootstrap]
    publicDatabaseCreate := false }

def roleState : RoleContract.State :=
  { schema := roleSchema
    roles := { bootstrap, entries := roleNames.map catalogEntry
               memberships := some stockGrants, selfGrant := some (false,false)
               settings := some { databases := ["postgres","template0","template1"]
                                  rows := [], current := some {} } } }

/-- Installed modules have not run their initialization hooks. A
two-part auto_explain setting is an unreserved custom placeholder. -/
private def roleStateFor (cmd : RoleDDL) : RoleContract.State := Id.run do
  let .settings s := cmd.edit | return roleState
  let .configuration (.assign .implicit [p,n] _) := s.edit | return roleState
  unless p.toLower == "auto_explain" && n.toList.all (fun c => c.isAlphanum || c == '_') do return roleState
  let some cfg := roleState.roles.settings | return roleState
  let updated := {cfg with customParameters := some [⟨p.toLower ++ "." ++ n.toLower,false,false,none⟩]}
  return {roleState with roles := {roleState.roles with settings := some updated}}

private def encodeRoleState (active : RoleContract.State) : String :=
  (Lean.Json.mkObj [("tables", .arr #[]),
                    ("schemaState", RoleContract.schemaJson active.schema),
                    ("roleCatalog", RoleContract.catalogJson active.roles)]).compress

def roleSourceFor (cmd : RoleDDL) : String := encodeRoleState (roleStateFor cmd)

def roleSource : String := encodeRoleState roleState

/-- Password-bearing declarations need explicit policy and credential facts.
PASSWORD NULL is a catalog operation and supplies no credential. -/
def useRoleCatalog (cmd : RoleDDL) : Bool :=
  match cmd.edit with
  | .declaration _ _ attrs => !attrs.any (fun a => a matches .password _ (some _))
  | _ => true

end SQLean.InitialCatalog
