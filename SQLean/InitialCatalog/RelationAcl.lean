import SQLean.InitialCatalog.Access
import SQLean.InitialCatalog.SystemRelations
import SQLean.PrivilegeContract.Checker

/-! Direct owner grants on pg_catalog tables and views immediately after
initdb. Build the complete ACLs of the selected relations, including
unmentioned columns, and certify the edit with PrivilegeContract.Valid. -/
namespace SQLean.InitialCatalog.RelationAcl
open Advanced PrivilegeContract
open ConversionContract (Lookup)

private def ownerOnly : List Name :=
  ["pg_authid", "pg_config", "pg_file_settings", "pg_hba_file_rules",
   "pg_ident_file_mappings", "pg_largeobject", "pg_replication_origin_status",
   "pg_shadow", "pg_statistic", "pg_statistic_ext_data", "pg_subscription", "pg_user_mapping"]

def descriptor? (name : Name) := SystemRelations.registered.find? (·.name == name)

def relation (r : SystemRelations.Descriptor) : Object :=
  let system := if r.kind == "r" then systemAttributes else []
  ⟨⟨.table,r.name,some "pg_catalog"⟩, Access.actor, system ++ r.fields.map (·.name)⟩

private def initial (o : Object) : List Entry :=
  let entry := fun grantee p col => Entry.mk o.id col p grantee o.owner false
  let owner := (mask .table).map (fun p => entry (some o.owner) p none)
  let n := o.id.name
  if n == "pg_subscription" then
    -- These are individual attacl entries. A table-wide REVOKE visits
    -- them even though PUBLIC has no SELECT right on the relation.
    owner ++ (o.columns.filterMap fun col =>
      if col == "subconninfo" || systemAttributes.contains col then none
      else some (entry none "select" (some col)))
  else if ownerOnly.contains n then owner
  else if ["pg_shmem_allocations","pg_backend_memory_contexts"].contains n then
    owner ++ [entry (some "pg_read_all_stats") "select" none]
  else if n == "pg_settings" then
    owner ++ [entry none "select" none, entry none "update" none]
  else owner ++ [entry none "select" none]

def inventory (cmd : ObjectPrivileges) : Lookup State := do
  let .objects .table refs := cmd.targets | throw .outside
  Access.within (refs.any (fun r => (descriptor? r.name).isSome))
  Access.issuer cmd.grantor
  let targets ← refs.mapM fun ref => do
    Access.object .table ref
    let some desc := descriptor? ref.name | throw .outside
    return relation desc
  let objects := targets.eraseDups
  return {database := "postgres", currentUser := Access.actor, sessionUser := Access.actor,
          roles := roleNames, namespaces := ["pg_catalog","public"],
          searchPath := ["pg_catalog","public"], usableSchemas := ["pg_catalog","public"],
          objects, acl := objects.flatMap initial}

private def selection (o : Object) (cmd : ObjectPrivileges) : Lookup Unit := do
  let checkColumn := fun (n : Name) => do
    Access.within (TableNamespace.idOK n)
    Access.known (o.columns.contains n) "42703"
  match cmd.privileges with
  | .all cols => cols.forM checkColumn
  | .listed ps =>
    -- The top-level table mask also allows sequences. USAGE is
    -- rejected once the relation is known to be a table or view.
    Access.known (!ps.any fun p => p.columns.isEmpty && p.name == "usage") "0LP01"
    for p in ps do
      Access.within (p.name != "rule")
      unless p.columns.isEmpty do
        let allowed := columnMask.contains p.name
        Access.known (allowed || ((mask .table) ++ ["usage","execute","create",
          "temporary","temp","connect","set","alter system"]).contains p.name) "42601"
        Access.known allowed "0LP01"
        p.columns.forM checkColumn

structure Transition (cmd : ObjectPrivileges) where
  state : State
  stock : inventory cmd = .ok state
  checked : Certificate (some state) cmd

theorem Transition.valid (t : Transition cmd) : Valid t.state cmd t.checked.after := by
  have h := Option.some.inj t.checked.supplied
  exact (congrArg (fun s => Valid s cmd t.checked.after) h).mpr t.checked.valid

def evaluate (cmd : ObjectPrivileges) : Lookup (Transition cmd) :=
  match h : inventory cmd with
  | .error issue => .error issue
  | .ok s => do
    let users ← cmd.grantees.mapM Access.recipient
    if let some code := maskError cmd then throw (.sql code)
    for o in s.objects do
      selection o cmd
      Access.known (cmd.edit != .grant true || !users.contains none) "0LP01"
    let .ok checked := PrivilegeContract.check (some s) cmd 1 | throw .outside
    return ⟨s,h,checked⟩

/-- Preserve the table row even if its ACL becomes empty. A cleared
column ACL has no stored entry. Column order follows pg_attribute. -/
def rows (s : State) : List Access.Row :=
  s.objects.flatMap fun o =>
    let acl := s.acl.filter (·.object == o.id)
    let row := fun col =>
      let entries := acl.filter (·.column == col)
      Access.Row.mk "table" o.id.name o.owner
        (entries.map (fun a => ⟨a.grantee,a.privilege,a.grantable⟩)) col
    row none :: o.columns.filterMap (fun col =>
      let r := row (some col)
      if r.rights.isEmpty then none else some r)

end SQLean.InitialCatalog.RelationAcl
