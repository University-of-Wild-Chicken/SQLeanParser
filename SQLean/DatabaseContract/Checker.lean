import SQLean.DatabaseContract.Spec
import SQLean.RoleContract.Checker

namespace SQLean.DatabaseContract
open Advanced RoleContract SelectContract

private def need (p : Prop) [Decidable p] (f : Failure) : Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error f
private def missing := invalid "postgresql.3D000" "The database does not exist"
private def duplicate := invalid "postgresql.42P04" "The database name already exists"
private def denied := invalid "postgresql.42501" "The current role lacks the required database privilege"
private def unsupportedCatalog := unsupported "database.inventory" "Supply consistent roleCatalog.settings.databaseInfo and schemaState"
private def busy := unsupported "database.busy" "An idle database with declared backend and prepared-transaction clearance is required"
private def findDb (db : DatabaseInventory) (name : Name) : Except Failure {e // lookup db name = some e} := do
  match h : lookup db name with
  | none => throw missing
  | some e => return ⟨e,h⟩

private def own (s : RoleContract.State) (actor : Entry) (owner : Name) :=
  need (canOwn s actor owner = true) (if s.roles.memberships.isSome then denied
    else unsupported "database.owner" "Inherited database ownership requires the role membership graph")

private def checkEdit (s : RoleContract.State) (actor : Entry) (cfg : Settings) (db : DatabaseInventory) :
    (cmd : DatabaseDDL) → Except Failure {out // Transition s actor cfg db cmd out}
  | ⟨name,.settings edit⟩ => do
    let ⟨e,bound⟩ ← findDb db name
    let ⟨auth⟩ ← own s actor e.owner
    let updated ← RoleContract.settingsEdit cfg none (some name) (actor.flags.contains .superuser) edit
    return ⟨_,.settings bound auth updated.property⟩
  | ⟨name,.create opts⟩ => do
    unless opts.all createOptionKnown do throw (invalid "postgresql.42601" "Unrecognized database option")
    let ⟨unique⟩ ← need ((opts.map optionName).Nodup) (invalid "postgresql.42601" "Conflicting database options")
    let ⟨limits⟩ ← need (validLimits opts = true) (invalid "postgresql.22023" "Invalid database connection limit")
    match bound : ownerName s opts with
    | none => throw (invalid "database.owner" "Database owner must be an ordinary role")
    | some newOwner =>
      let ⟨known⟩ ← need (newOwner ∈ s.schema.roles) (invalid "postgresql.42704" "Unknown database owner role")
      -- CREATE looks up the named owner before testing CREATEDB.
      let ⟨right⟩ ← need (canCreate actor = true) denied
      let ⟨set⟩ ← need (newOwner = actor.name ∨ newOwner ∈ s.schema.settableRoles) denied
      let ⟨src,template⟩ ← findDb db (templateName opts)
      let ⟨layout⟩ ← need (opts.all (sameLayout src) = true)
        (unsupported "database.layout" "This option requires additional cluster encoding, locale or tablespace metadata")
      let ⟨copy⟩ ← need (src.isTemplate = true ∨ canOwn s actor src.owner = true)
        (if s.roles.memberships.isSome then denied else unsupported "database.copy" "Copying a non-template database requires ownership")
      let ⟨quiet⟩ ← need (src.quiet = true) busy
      let ⟨ready⟩ ← need (src.cloneReady = true) (unsupported "database.template" "The source template requires verified layout and copy clearance")
      let ⟨version⟩ ← need (src.layout.collationVersion = none ∨ src.layout.collationVersion = src.layout.actualVersion)
        (invalid "database.version" "Template collation version disagrees with the installed library")
      let ⟨fresh⟩ ← need (name ∉ cfg.databases) duplicate
      let ⟨ok⟩ ← need (SchemaContract.catalogName name = true) unsupportedCatalog
      return ⟨_,.create right unique limits bound known set template layout copy quiet ready version fresh ok⟩
  | ⟨name,.refreshVersion⟩ => do
    let ⟨e,bound⟩ ← findDb db name
    let ⟨permission⟩ ← own s actor e.owner
    let ⟨same⟩ ← need (e.layout.actualVersion.isSome = e.layout.collationVersion.isSome)
      (invalid "postgresql.XX000" "Cannot change between a NULL and a non-NULL collation version")
    return ⟨_,.refreshVersion bound permission same⟩
  | ⟨_,.move _⟩ => throw (unsupported "database.move_site" "Supply the destination lookup, privilege and database directory state")
  | ⟨name,.alter opts⟩ => do
    if opts.any (fun o => !(["is_template","allow_connections","connection_limit","tablespace"].contains (optionName o))) then
      throw (invalid "postgresql.42601" "Unrecognized ALTER DATABASE option")
    if opts.any (fun o => optionName o == "tablespace") then
      throw (if opts.length > 1 then invalid "postgresql.0A000" "TABLESPACE cannot be combined with other options"
             else unsupported "database.tablespace_value" "This tablespace value requires a PostgreSQL option conversion")
    if opts.any (fun o => o matches .argument ..) then
      throw (unsupported "database.option_value" "This option requires a PostgreSQL integer or boolean input conversion")
    let ⟨e,bound⟩ ← findDb db name
    let ⟨permission⟩ ← own s actor e.owner
    let ⟨only⟩ ← need (flagsOnly opts = true) (invalid "postgresql.42601" "Unsupported ALTER DATABASE option")
    let ⟨unique⟩ ← need ((opts.map optionName).Nodup) (invalid "postgresql.42601" "Conflicting database options")
    let ⟨limits⟩ ← need (validLimits opts = true) (invalid "postgresql.22023" "Invalid database connection limit")
    let ⟨con⟩ ← need (name ≠ db.current ∨ opts.contains (.allowConnections false) = false)
      (invalid "postgresql.22023" "Cannot disallow connections to the current database")
    return ⟨_,.alter bound permission only unique limits con⟩
  | ⟨name,.rename fresh⟩ => do
    let ⟨e,bound⟩ ← findDb db name
    let ⟨permission⟩ ← own s actor e.owner
    let ⟨right⟩ ← need (canCreate actor = true) denied
    let ⟨other⟩ ← need (name ≠ db.current) (invalid "postgresql.0A000" "Cannot rename the current database")
    let ⟨quiet⟩ ← need (e.quiet = true) busy
    let ⟨unused⟩ ← need (fresh ∉ cfg.databases) duplicate
    let ⟨ok⟩ ← need (SchemaContract.catalogName fresh = true) unsupportedCatalog
    return ⟨_,.rename bound permission right other quiet unused ok⟩
  | ⟨name,.owner role⟩ => do
    -- ALTER DATABASE OWNER resolves the proposed owner first.
    match target : targetName s role with
    | none => throw (invalid "database.owner" "PUBLIC cannot own a database")
    | some name' =>
      let ⟨known⟩ ← need (name' ∈ s.schema.roles) (invalid "postgresql.42704" "Unknown database owner role")
      let ⟨e,bound⟩ ← findDb db name
      if same : name' = e.owner then return ⟨s,.ownerNoop bound (same ▸ target)⟩
      let ⟨permission⟩ ← own s actor e.owner
      let ⟨right⟩ ← need (canCreate actor = true) denied
      let ⟨set⟩ ← need (name' = actor.name ∨ name' ∈ s.schema.settableRoles) denied
      let ⟨other⟩ ← need (name ≠ db.current) (unsupported "database.current_owner" "Current database ownership changes require recomputing effective privileges")
      let ⟨acl⟩ ← need (e.defaultAcl = true) (unsupported "database.acl" "An ownership transfer with explicit database ACLs requires ACL rewriting")
      return ⟨_,.owner bound target known permission right set other acl⟩
  | ⟨name,.drop cond _⟩ => do
    if absent : name ∉ cfg.databases then
      if h : cond = true then return ⟨s,h ▸ .missing absent⟩ else throw missing
    let ⟨e,bound⟩ ← findDb db name
    let ⟨permission⟩ ← own s actor e.owner
    let ⟨other⟩ ← need (name ≠ db.current) (invalid "postgresql.55006" "Cannot drop the current database")
    let ⟨regular⟩ ← need (e.isTemplate = false) (invalid "postgresql.42809" "Cannot drop a template database")
    let ⟨quiet⟩ ← need (e.quiet = true) busy
    let ⟨ready⟩ ← need (e.dropReady = true) (unsupported "database.dependencies" "DROP requires slot, subscription and dependency clearance")
    return ⟨_,.drop bound permission other regular quiet ready⟩

private def checkedEdit (s : RoleContract.State) (actor : Entry) (cfg : Settings) (db : DatabaseInventory)
    (site : Option MoveSite) (cmd : DatabaseDDL) : Except Failure {out // CheckedTransition s actor cfg db site cmd out} := do
  match shape : decodeCommand cmd with
  | .error code => throw (invalid ("postgresql." ++ code) "Invalid PostgreSQL database option")
  | .ok ⟨name,.move dest⟩ =>
    let ⟨e,bound⟩ ← findDb db name
    let ⟨permission⟩ ← own s actor e.owner
    let ⟨other⟩ ← need (name ≠ db.current) (invalid "postgresql.55006" "Cannot move the current database")
    match supplied : site with
    | none => throw (unsupported "database.move_site" "Supply databaseMove for the selected destination")
    | some d =>
      let missingSite := unsupported "database.move_site" "Destination facts must identify this database and tablespace"
      let ⟨dbName⟩ ← need (d.database = name) missingSite
      let ⟨space⟩ ← need (d.destination = dest) missingSite
      let ⟨present⟩ ← need (d.present = true) (invalid "postgresql.42704" "Unknown tablespace")
      let ⟨acl⟩ ← need (d.createAllowed = true) (invalid "postgresql.42501" "Missing tablespace CREATE privilege")
      let ⟨ordinary⟩ ← need (dest ≠ "pg_global") (invalid "postgresql.22023" "pg_global cannot be a default tablespace")
      let ⟨ready⟩ ← need (dest = e.layout.tablespace ∨ (e.quiet = true ∧ d.occupied = false))
        (if !e.quiet then invalid "postgresql.55006" "The database is in use"
         else invalid "postgresql.55000" "Database files already occupy this destination")
      return ⟨_,CheckedTransition.move shape bound permission other supplied dbName space present acl ordinary ready⟩
  | .ok reduced =>
    let checked ← checkEdit s actor cfg db reduced
    return ⟨_,.ordinary shape checked.property⟩

def check (schemas : Option SchemaContract.Context) (roles : Option RoleContract.Catalog) (cmd : DatabaseDDL) (fuel : Nat := 1024) (site : Option MoveSite := none) :
    Except Failure (Certificate schemas roles cmd site) := do
  if fuel == 0 then throw exhausted
  let ⟨raw⟩ ← (show Except Failure (PLift (actionError cmd = none)) from
    match actionError cmd with
    | none => .ok ⟨rfl⟩
    | some code => .error (invalid ("postgresql." ++ code) "PostgreSQL rejects this definition during parsing"))
  match h : schemas, k : roles with
  | some sc, some rc =>
    let s : RoleContract.State := ⟨sc,rc⟩
    let ⟨wf⟩ ← need (s.wellFormed = true) unsupportedCatalog
    match e : s.lookup sc.currentUser, cfg : rc.settings with
    | some actor, some settings =>
      match d : settings.databaseInfo with
      | none => throw unsupportedCatalog
      | some db =>
        let ⟨out,step⟩ ← checkedEdit s actor settings db site cmd
        let ⟨valid⟩ ← need (out.wellFormed = true) unsupportedCatalog
        return ⟨s,raw,h,k,wf,actor,e,settings,cfg,db,d,out,valid,step⟩
    | _, _ => throw unsupportedCatalog
  | _, _ => throw unsupportedCatalog

end SQLean.DatabaseContract
