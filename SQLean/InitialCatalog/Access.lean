import SQLean.InitialCatalog.RoutineLookup
import SQLean.InitialCatalog.ParameterNames
import SQLean.ExtendedPrivilegeContract.Spec
import SQLean.RowPolicyContract.Spec

/-! Standalone privilege changes in a stock PostgreSQL cluster. The lookup
order depends on the utility command. Only projected ACLs can supply a
success. In particular an absent role after PUBLIC in a policy is ignored. -/
namespace SQLean.InitialCatalog.Access
open Advanced
open ConversionContract (Lookup)
open DefaultPrivilegeContract (Right)

def conditions :=
  ["PostgreSQL 16.15 database postgres immediately after initdb, current and session role sqlean_test (bootstrap superuser), default search path, no temporary objects.",
   "All initial roles have PostgreSQL 16.15 OIDs below FirstUnpinnedObjectId (12000). Their ownership is pinned.",
  "Stock object owners, ACLs, parameter names, languages and roles. Empty public schema, no user-defined routines, policies, default or parameter ACLs, foreign objects or large objects."]

private def actor := "sqlean_test"

/-- Each row is a complete direct ACL at one address. A routine is
identified by OID, and a column is separate from its table's ACL. -/
structure Row where
  kind : String
  name : Name
  grantor : Name
  rights : List Right
  column : Option Name := none

structure Output where
  rows : List Row := []
  templates : List DefaultPrivilegeContract.Template := []

private def within (b : Bool) : Lookup Unit := unless b do throw .outside
private def requireName (n : Name) := within (TableNamespace.idOK n)
private def known (b : Bool) (code := "42704") : Lookup Unit := unless b do throw (.sql code)

private def role : SchemaRole → Lookup Name
  | .named n => do requireName n; known (roleNames.contains n); return n
  | .currentUser | .currentRole | .sessionUser => pure actor
  | .publicRole => throw (.sql "42704")

private def recipient : SchemaRole → Lookup (Option Name)
  | .publicRole => pure none
  | other => some <$> role other

private def issuer (r : Option SchemaRole) : Lookup Unit := do
  if let some r := r then known ((← role r) == actor) "0A000"

private def namespaceCheck (n : Name) : Lookup Unit := do
  requireName n
  if unknownSchema n then throw (.sql "3F000")
  within (schemas.contains n)

/-- PostgreSQL grants object privileges under the object's owner when the
issuer is the superuser. No delegated grant chains exist in this projection. -/
private def change (edit : PrivilegeEdit) (names : List Name) (users : List (Option Name))
    (before : List Right) : Lookup (List Right) := do
  within (!users.isEmpty)
  known (edit != .grant true || !users.contains none) "0LP01"
  return users.foldl (fun acl u => names.foldl (fun a n =>
    DefaultPrivilegeContract.applyRight edit a u n) acl) before

private def direct (kind n owner : Name) (rights : List Name) (everyone : List Name) : Row :=
  ⟨kind,n,owner,rights.map (⟨some owner,·,false⟩) ++ everyone.map (⟨none,·,false⟩),none⟩

private def defaults (cmd : DefaultPrivileges) : Lookup Output := do
  -- ExecAlterDefaultPrivilegesStmt rejects redundant clauses before
  -- grantee resolution, and column privileges after grantee resolution.
  unless (cmd.scopes.map (fun s => s matches .roles _)).Nodup do throw (.sql "42601")
  within (DefaultPrivilegeContract.scopesOK cmd)
  let users ← cmd.grantees.mapM recipient
  if cmd.kind == .tables then
    match cmd.privileges with
    | .all (_ :: _) => throw (.sql "0LP01")
    | .listed (first :: _) => unless first.columns.isEmpty do throw (.sql "0LP01")
    | _ => pure ()
  let some rights := DefaultPrivilegeContract.requested cmd | throw .outside
  let targets := cmd.scopes.findSome? (fun s => match s with | .roles rs => some rs | _ => none)
  let owners ← (targets.getD [.currentUser]).mapM role
  within (cmd.kind != .schemas || DefaultPrivilegeContract.schemas cmd == [none])
  for ns in DefaultPrivilegeContract.schemas cmd do
    if let some n := ns then namespaceCheck n
  known (cmd.edit != .grant true || !users.contains none) "0LP01"
  let registry := DefaultPrivilegeContract.applied ⟨"postgres",[],[]⟩ cmd owners rights users
  return {templates := registry.rows}

private def object (kind : PrivilegeObjectKind) (ref : ConstraintRef) : Lookup Unit := do
  within ref.database.isNone
  requireName ref.name
  let n := ref.name
  if let some ns := ref.schema then
    within (PrivilegeContract.namespaced kind)
    namespaceCheck ns
    within (ns == "public" || ns == "pg_catalog")
  match kind with
  | .table | .sequence =>
    known (ref.schema != some "public" && relationNames.contains n) "42P01"
  | .typeName | .domain => known (ref.schema != some "public" && catalogNames.contains n)
  | .schema => namespaceCheck n
  | .language => known (["c","internal","sql","plpgsql"].contains n)
  | .database => known (["postgres","template0","template1"].contains n) "3D000"
  | .tablespace => known (["pg_default","pg_global"].contains n)
  | .foreignServer | .foreignWrapper => throw (.sql "42704")

/-- pg_attribute names in attnum order. The privilege gate compares all
four projections to the server before issuing grants or revokes. -/
private def stockColumns : List (Name × List Name) :=
  [("pg_attribute", ["attrelid", "attname", "atttypid", "attlen", "attnum", "attcacheoff", "atttypmod",
      "attndims", "attbyval", "attalign", "attstorage", "attcompression", "attnotnull", "atthasdef",
      "atthasmissing", "attidentity", "attgenerated", "attisdropped", "attislocal", "attinhcount",
      "attstattarget", "attcollation", "attacl", "attoptions", "attfdwoptions", "attmissingval"]),
   ("pg_authid", ["oid", "rolname", "rolsuper", "rolinherit", "rolcreaterole", "rolcreatedb",
      "rolcanlogin", "rolreplication", "rolbypassrls", "rolconnlimit", "rolpassword",
      "rolvaliduntil"]),
   ("pg_description", ["objoid", "classoid", "objsubid", "description"]),
   ("pg_proc", ["oid", "proname", "pronamespace", "proowner", "prolang", "procost", "prorows",
      "provariadic", "prosupport", "prokind", "prosecdef", "proleakproof", "proisstrict",
      "proretset", "provolatile", "proparallel", "pronargs", "pronargdefaults", "prorettype",
      "proargtypes", "proallargtypes", "proargmodes", "proargnames", "proargdefaults", "protrftypes",
      "prosrc", "probin", "prosqlbody", "proconfig", "proacl"])]

private def objectAcl (k : PrivilegeObjectKind) (n : Name) : Lookup (Row × List Name) := do
  let mask := PrivilegeContract.mask k
  match k with
  | .language =>
    known (n == "sql" || n == "plpgsql") "42809"
    return (direct "language" n actor mask ["usage"],[])
  | .database =>
    within (n == "postgres")
    return (direct "database" n actor mask ["connect","temporary"],[])
  | .schema =>
    return (direct "schema" n (if n == "public" then "pg_database_owner" else actor) mask
      (if n == "pg_toast" then [] else ["usage"]),[])
  | .tablespace =>
    return (direct "tablespace" n actor mask [],[])
  | .table =>
    -- These stock tables have no preexisting column grants. Resolve
    -- each requested field in attnum order before applying the edit.
    let some columns := stockColumns.lookup n | throw .outside
    return (direct "table" n actor mask (if n == "pg_authid" then [] else ["select"]),columns)
  | _ => throw .outside

private def ordinary (cmd : ObjectPrivileges) : Lookup Output := do
  issuer cmd.grantor
  match cmd.targets with
  | .inSchemas _ ns =>
    ns.forM namespaceCheck
    let _ ← cmd.grantees.mapM recipient
    within (ns == ["public"])
    let kind := match cmd.targets with | .inSchemas true _ => PrivilegeObjectKind.sequence | _ => .table
    within (PrivilegeContract.privileges ⟨⟨kind,"",none⟩,actor,[]⟩ cmd.privileges).isSome
    return {}
  | .objects k refs =>
    refs.forM (object k)
    let users ← cmd.grantees.mapM recipient
    -- Resolve every object and grantee before deriving any ACL.
    -- Fresh direct ACLs have no delegated grant chains. A grantee
    -- appearing on two tables receives two independent changes.
    within (!refs.isEmpty && (refs.map (·.name)).Nodup)
    let parts ← refs.mapM fun ref => do
      let (row,cols) ← objectAcl k ref.name
      let some edits := PrivilegeContract.privileges ⟨⟨k,ref.name,ref.schema⟩,row.grantor,cols⟩ cmd.privileges
        | throw .outside
      let editsAt := fun c => edits.filterMap fun (p,col) => if c == col then some p else none
      let rights ← change cmd.edit (editsAt none) users row.rights
      let mut rows := [{row with rights}]
      for col in cols do
        let names := editsAt (some col)
        unless names.isEmpty do
          let next ← change cmd.edit names users []
          unless next.isEmpty do rows := {row with rights := next, column := some col} :: rows
      return rows
    return {rows := parts.flatten}

private def routine (kind : DroppedRoutineKind) (ref : RoutineTarget) : Lookup Row := do
  if let some state := RoutineLookup.failure ref then throw (.sql state)
  let (ns,n) ← RoutineLookup.namespaceOf ref.path
  within (ns.all (· == "pg_catalog") && kind != .procedure && ref.indirection.isEmpty)
  let some args := ref.arguments | throw .outside
  within (args.all (fun a => a.mode == .input || a.mode == .unspecified))
  let ids ← args.mapM RoutineLookup.inputOid
  if n == "abs" then
    let some oid := RoutineLookup.absOid ids | throw .outside
    return direct "routine" (toString oid) actor ["execute"] ["execute"]
  within (ids == [23])
  if n == "int8" then return direct "routine" "481" actor ["execute"] ["execute"]
  if n == "pg_log_backend_memory_contexts" then return direct "routine" "4543" actor ["execute"] []
  throw .outside

private def parameter (edit : PrivilegeEdit) (path : List Name) : Lookup Name := do
  let raw := String.intercalate "." path
  within (TableNamespace.idOK raw && raw.toList.all (·.toNat < 128))
  let n := ParameterNames.canonical raw
  if edit matches .grant _ then
    -- TRACE_SORT is conditional at build time. This stock profile
    -- requires its registration, checked against pg_settings.
    unless GucContract.customName n || n == "trace_sort" do
      let some exists_ := ParameterNames.registered? raw | throw .outside
      known exists_ "42602"
  return n

private def lookupResult (r : ExtendedPrivilegeContract.Result α) : Lookup α :=
  match r with
  | .ok value => .ok value
  | .error .outside => .error .outside
  | .error (.sql code) => .error (.sql code)

private def extended (cmd : ExtendedPrivileges) : Lookup Output := do
  issuer cmd.grantor
  let mut targets := []
  match cmd.targets with
  | .routines k refs =>
    known (refs.all (·.indirection.isEmpty)) "42601"
    let resolved ← refs.mapM (routine k)
    -- Different spellings of the same routine identity edit one ACL.
    targets := resolved.foldl (fun seen row =>
      if seen.any (·.name == row.name) then seen else seen ++ [row]) ([] : List Row)
  | .largeObjects ids =>
    let raw :: _ := ids | throw .outside
    let _ ← lookupResult (ExtendedPrivilegeContract.oid raw)
    throw (.sql "42704")
  | .routinesInSchemas _ ns =>
    ns.forM namespaceCheck
    within (ns == ["public"])
  | .parameters names =>
    let ns ← names.mapM (parameter cmd.edit)
    if cmd.edit matches .grant _ then
      targets := ns.eraseDups.map fun n => direct "parameter" n actor ["set","alter system"] []
  let users ← cmd.grantees.mapM recipient
  let rights := (← lookupResult (ExtendedPrivilegeContract.requested cmd)).map String.toLower
  let rows ← targets.mapM fun row => do
    let after ← change cmd.edit rights users row.rights
    return {row with rights := after}
  return {rows := rows.filter fun r => r.kind != "parameter" ||
    !DefaultPrivilegeContract.sameSet r.rights (direct "parameter" r.name actor ["set","alter system"] []).rights}

private def ownership (cmd : AlterOwner) : Lookup Output := do
  let _ ← role cmd.recipient
  match cmd.target with
  | .routine _ id =>
    within (id.arguments.isNone && id.schema.isNone && TableNamespace.idOK id.name && !routineNames.contains id.name)
  | .aggregate id =>
    within (id.ordered.isNone && id.ref.schema.isNone && TableNamespace.idOK id.ref.name &&
      !routineNames.contains id.ref.name && id.direct.all (fun t => t.modifiers.isEmpty &&
        (t.name == .smallInt || t.name == .named none "int2")))
  | _ => throw .outside
  throw (.sql "42883")

private def policy (cmd : PolicyDDL) : Lookup Output := do
  if let some (_,k) := cmd.definition then
    within (RowPolicyContract.allowed k cmd.usingExpr.isSome cmd.checkExpr.isSome)
  for r in cmd.roles.getD [] do
    if r == .publicRole then break
    let _ ← role r
  if let some ns := cmd.schema then namespaceCheck ns
  if cmd.definition.isNone && cmd.usingExpr.isNone && cmd.checkExpr.isNone &&
      (cmd.roles.getD []).contains .publicRole && TableNamespace.idOK cmd.table &&
      (cmd.schema == some "public" || (cmd.schema.all (· == "pg_catalog") &&
        !relationNames.contains cmd.table)) then throw (.sql "42P01")
  if cmd.table == "pg_description" && cmd.schema.all (· == "pg_catalog") then throw (.sql "42501")
  throw .outside

def conditionsFor (stmt : Advanced.Statement) : List String :=
  conditions ++ match stmt with
  | .extendedPrivileges cmd =>
    if let .parameters paths := cmd.targets then
      if paths.any (fun p => ParameterNames.canonical (String.intercalate "." p) == "trace_sort") then
        ["The installed PostgreSQL 16.15 build exposes trace_sort in pg_settings."]
      else []
    else []
  | _ => []

def evaluate : Advanced.Statement → Lookup Output
  | .objectOwner c => ownership c
  | .rowPolicy c => policy c
  | .objectPrivileges c => ordinary c
  | .extendedPrivileges c => extended c
  | .defaultPrivileges c => defaults c
  | .ownedCommand c => do
    -- Both commands resolve every RoleSpec before pg_shdepend refuses
    -- to walk dependencies of the first pinned owner. CASCADE and a
    -- destination identical to the source do not override this refusal.
    within (!c.sources.isEmpty)
    let _ ← c.sources.mapM role
    if let .reassign r := c.edit then
      let _ ← role r
    throw (.sql "2BP01")
  | _ => throw .outside

inductive Decision (s : Advanced.Statement) where
  | accept (after : Output) (proof : evaluate s = .ok after)
  | reject (code : String) (proof : evaluate s = .error (.sql code))

def decide? (s : Advanced.Statement) : Option (Decision s) :=
  match h : evaluate s with
  | .ok after => some (.accept after h)
  | .error (.sql code) => some (.reject code h)
  | .error .outside => none

theorem open_excludes_decision {s : Advanced.Statement} (h : evaluate s = .error .outside) :
    decide? s = none := by
  unfold decide?
  split <;> simp_all

end SQLean.InitialCatalog.Access
