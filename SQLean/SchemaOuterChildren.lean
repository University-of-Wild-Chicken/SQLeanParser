import SQLean.SchemaElementContract.Checker
import SQLean.DDLContract.TableStorage
import SQLean.PrivilegePrerequisites
import SQLean.PrivilegeContract.Json
import SQLean.SchemaJson

/-! Compose the CREATE SCHEMA header with one child that resolves a
dependency through the previous search path. The new namespace is
empty when the source type, partition parent or grant target is sought. -/
namespace SQLean.SchemaOuterChildren
open Advanced SelectContract

def conditions := [
  "The effective role creates its own schema. Namespace and role inventories are complete and the old search path is the effective path for external dependencies.",
  "For an OF or PARTITION OF child the supplied storage projection covers the referenced type, parent and partition tree. For grants it supplies the managed objects and expanded direct owner ACLs. The child privilege projection includes the temporary search path within CREATE SCHEMA. Default ACLs, event triggers, locks and concurrent changes are external."]

structure Tables where
  rows : Catalog
  names : TableNamespace.State
  storage : DDLContract.TableStorage.State

def readTables (source : String) : Except String (Option Tables) := do
  let some names ← DDLContract.SchemaCreate.decode source | return none
  let some storage ← DDLContract.TableStorage.decode source | return none
  return some ⟨← Advanced.decodeCatalogJson source,names,storage⟩

def Tables.coherent (t : Tables) (s : SchemaContract.Context) (ns : Name) : Bool :=
  !t.storage.schemas.contains ns && !t.names.namespaces.contains ns &&
    t.storage.schemas.all (fun n => s.namespaces.any (·.name == n)) &&
    TableNamespace.wellFormed t.names && TableNamespace.compatible t.names t.rows &&
    t.storage.coherent t.names t.rows

def Tables.install (t : Tables) (ns : Name) : TableNamespace.State :=
  {t.names with
    creationSchema := ns, namespaces := ns :: t.names.namespaces,
    searchPath := ns :: t.names.searchPath, createSchemas := ns :: t.names.createSchemas}

def Tables.storageAfter (t : Tables) (ns : Name) : DDLContract.TableStorage.State :=
  {t.storage with schemas := ns :: t.storage.schemas}

def coherent (state : PrivilegeContract.State) (s : SchemaContract.Context) (ns : Name) : Bool :=
  PrivilegeContract.wellFormed state && !state.namespaces.contains ns &&
    state.currentUser == s.currentUser && state.sessionUser == s.sessionUser &&
    state.roles.all s.roles.contains && state.namespaces.all (fun n => s.namespaces.any (·.name == n))

def install (state : PrivilegeContract.State) (ns : Name) : PrivilegeContract.State :=
  {state with
    namespaces := ns :: state.namespaces, searchPath := ns :: state.searchPath,
    usableSchemas := ns :: state.usableSchemas}

def tableChild (c : CreateTable) : Bool :=
  c.schema.isNone && c.options.persistence == .permanent && c.columns.isEmpty && c.constraints.isEmpty &&
    c.options.declarations.isEmpty && (c.options.origin matches .typed _ | .partition _ .fallback)

def grantChild (cmd : ObjectPrivileges) : Bool :=
  cmd.targets matches .objects .table [_]

def relevant : List SchemaElement → Bool
  | [.table c] => tableChild c
  | [.grant c] => grantChild c
  | _ => false

structure Output where
  tables : Catalog := []
  relations : List (Name × Name) := []
  storage : Option DDLContract.TableStorage.State := none
  privileges : Option PrivilegeContract.State := none

def fromTable (ns : Name) (result : DDLContract.TableStorage.Result) : Output :=
  {tables := result.tables.filter (·.schema == some ns),
   relations := result.namespaceState.relations.filter (·.1 == ns), storage := some result.storage}

inductive Child (p : Profile) (source ns : String) (s : SchemaContract.Context) :
    List SchemaElement → Output → Type where
  | table (t : Tables) (decoded : readTables source = .ok (some t))
      (consistent : t.coherent s ns = true) (simple : tableChild c = true)
      (step : DDLContract.TableStorage.Certificate p t.rows [] (t.install ns) (t.storageAfter ns) c) :
      Child p source ns s [.table c] (fromTable ns step.result)
  | grant (state : PrivilegeContract.State) (decoded : PrivilegeContract.decode source = .ok (some state))
      (consistent : coherent state s ns = true) (simple : grantChild c = true)
      (step : PrivilegeContract.Certificate (some (install state ns)) c) :
      Child p source ns s [.grant c] {privileges := some step.after}

structure Certificate (p : Profile) (source : String) (ctx : Option SchemaContract.Context)
    (cmd : CreateSchema) (elements : List SchemaElement) where
  header : SchemaContract.Certificate ctx cmd
  created : header.created = true
  owner : header.requestedOwner = header.before.currentUser
  action : SchemaElementContract.actionError cmd elements = none
  admitted : SchemaElementContract.defect? elements = none
  after : Output
  step : Child p source (SchemaContract.schemaName cmd header.requestedOwner) header.before elements after

private def gap := unsupported "schema_element.context" "The outer dependency needs a complete owner and object inventory"
private def malformed := invalid "schema_element.environment" "Malformed outer relation or privilege snapshot"
private def need (q : Prop) [Decidable q] : Except Failure (PLift q) :=
  if h : q then .ok ⟨h⟩ else .error gap

private def child (p : Profile) (source ns : String) (s : SchemaContract.Context) (fuel : Nat) :
    (es : List SchemaElement) → Except Failure ((out : Output) × Child p source ns s es out)
  | [.table c] => do
    let ⟨simple⟩ ← need (tableChild c = true)
    match decoded : readTables source with
    | .error _ => throw malformed
    | .ok none => throw gap
    | .ok (some t) =>
      let ⟨consistent⟩ ← need (t.coherent s ns = true)
      let cert ← DDLContract.TableStorage.check p t.rows [] (t.install ns) (t.storageAfter ns) c
      return ⟨_,.table t decoded consistent simple cert⟩
  | [.grant c] => do
    let ⟨simple⟩ ← need (grantChild c = true)
    match decoded : PrivilegeContract.decode source with
    | .error _ => throw malformed
    | .ok none => throw gap
    | .ok (some state) =>
      let ⟨consistent⟩ ← need (coherent state s ns = true)
      let acl := install state ns
      match PrivilegeContract.check (some acl) c fuel with
      | .ok cert => return ⟨_,.grant state decoded consistent simple cert⟩
      | .error (.unsupported d) =>
        if d.code == "acl.targets" then
          if let some bad := PrivilegePrerequisites.missing? source acl c then
            throw (invalid ("postgresql." ++ bad.code) "An outer grant target is absent")
        throw (.unsupported d)
      | .error e => throw e
  | _ => throw gap

def check (p : Profile) (source : String) (ctx : Option SchemaContract.Context)
    (cmd : CreateSchema) (es : List SchemaElement) (fuel : Nat) :
    Except Failure (Certificate p source ctx cmd es) := do
  let header ← SchemaContract.check ctx cmd fuel
  let ⟨created⟩ ← need (header.created = true)
  let ⟨owner⟩ ← need (header.requestedOwner = header.before.currentUser)
  let ⟨action⟩ ← need (SchemaElementContract.actionError cmd es = none)
  let ⟨admitted⟩ ← need (SchemaElementContract.defect? es = none)
  let ns := SchemaContract.schemaName cmd header.requestedOwner
  let ⟨after,step⟩ ← child p source ns header.before fuel es
  return ⟨header,created,owner,action,admitted,after,step⟩

end SQLean.SchemaOuterChildren
