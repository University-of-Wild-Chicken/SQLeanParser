import SQLean.InitialCatalog.ControlAddresses
import SQLean.InitialCatalog.SearchStock
import SQLean.MaintenanceContract.Catalog
import SQLean.WrittenDomainContract.Checker
import SQLean.EnumContract.Spec

/-! Namespace-sensitive utility statements on an independent stock catalog.
Renames preserve addresses. New type and array identities are symbolic, since
a fresh OID and the physical temporary namespace are backend-dependent. -/
namespace SQLean.InitialCatalog.NamespaceAnalysis
open Advanced
open Lean (Json toJson)

def profileName := "sqlean-pg16-initial-namespace-v0.1"

def conditions := [
  "Fresh PostgreSQL 16.15 UTF8 database postgres as bootstrap superuser sqlean_test. Default search path, empty public schema, stock catalog OIDs, roles, permissions and text search parser. No user objects, concurrent changes, hooks or extensions other than plpgsql.",
  "Each command starts independently with allow_system_table_mods off and no temporary namespace. On creation pg_temp denotes the newly allocated session schema. Fresh OIDs and physical temporary names are external.",
  "Renames project the names at stable catalog addresses. Type creation projects the type, its implicit array and the recorded base or enum labels. No subsequent lookup or invocation is assumed."]

private def reason? : Advanced.Statement → Option String
  | .objectRename _ => some "rename.catalog"
  | .schemaMove _ => some "schema_move.catalog"
  | .textSearch _ => some "textsearch.catalog"
  | .enumDDL _ => some "type_catalog_missing"
  | .typeDefinition _ => some "type_definition.catalog"
  | _ => none

def relevant (stmt : Advanced.Statement) := (reason? stmt).isSome

private abbrev Object := ObjectOwnerContract.Object
private def actor := "sqlean_test"
private def path := ["pg_catalog","public"]

private def row (catalog : String) (oid : Nat) (name : Name) (kind := "")
    (schema : Option Name := none) : Object :=
  ⟨catalog,oid,schema,name,actor,kind,[],none,none,none,false,false,none,false,false⟩

private def stock (rows : List Object) (extra : List (String × Name))
    (relations : List RenameContract.Relation := []) : RenameContract.State :=
  let roles : List ObjectOwnerContract.Role :=
    [⟨actor,true,true,true,true,path,[]⟩,⟨"pg_database_owner",false,true,true,true,[],[]⟩]
  let keys := ((rows.map fun o => (o.catalog,o.name)) ++ extra).eraseDups
  ⟨⟨"postgres",actor,actor,roles,path,path,rows,some keys⟩,relations,[],[]⟩

private def systemName : List Name → Option Name
  | [n] | ["pg_catalog",n] => some n
  | _ => none

/-- Close both sides of the pg_type.typarray link. A leading underscore
by itself is insufficient evidence of an automatically generated array. -/
private def typePair (base : Name) : Option (Object × Object) := do
  let t ← creationTypes.find? (·.name == base)
  let a ← t.arrayOid
  let item ← creationTypes.find? (·.oid == a)
  guard (item.name == "_" ++ base && t.ordinary && t.composite == some false)
  return ({row "pg_type" t.oid base "b" (some "pg_catalog") with arrayOid := some a},
          {row "pg_type" a item.name "b" (some "pg_catalog") with implicitArray := true})

private def languages := [row "pg_language" 12 "internal", row "pg_language" 13 "c",
  row "pg_language" 14 "sql",row "pg_language" 13666 "plpgsql"]

/-- Project all overloads at the selected name, using input OIDs rather
than the implicit conversions that would be available in expressions. -/
private def overloads : List Object :=
  creationTypes.filterMap fun t => do
    let oid ← RoutineLookup.absOid [t.oid]
    return {row "pg_proc" oid "abs" "f" (some "pg_catalog") with args := [t.oid]}

private def renameState (cmd : RenameCommand) : Option RenameContract.State := do
  let .rename target fresh := cmd | none
  guard (TableNamespace.idOK fresh)
  match target with
  | .catalog (.named .language [n]) =>
    guard (languages.any (·.name == n) && n != fresh && fresh.toLower == fresh)
    return stock languages [("pg_language",fresh)]
  | .catalog (.named .schema ["public"]) =>
    guard (unknownSchema fresh && !fresh.startsWith "pg_")
    let ns := {row "pg_namespace" 2200 "public" with owner := "pg_database_owner"}
    return stock [ns] [("pg_namespace",fresh)]
  | .catalog (.typeName false p) =>
    let n ← systemName p
    guard (Definitions.stockScalars.contains n && !n.endsWith "range" &&
      TableNamespace.idOK ("_" ++ fresh) && !catalogNames.contains fresh &&
      !catalogNames.contains ("_" ++ fresh))
    let (t,a) ← typePair n
    return stock [t,a] [("pg_type",fresh),("pg_type","_" ++ fresh)]
  | .routine .function names (some [⟨none,.unspecified,t⟩]) none =>
    guard (systemName names == some "abs" && !routineNames.contains fresh &&
      t.modifiers.isEmpty && !t.name.isArray)
    let (ns,n) ← ConversionContract.typeName t.name
    guard (ns.all (· == "pg_catalog"))
    let (base,arr) ← typePair n
    guard ((RoutineLookup.absOid [base.oid]).isSome)
    return stock (base :: arr :: overloads) [("pg_proc",fresh)]
  | .relation .index _ ref .relation =>
    guard (ref.database.isNone && ref.schema.all (· == "pg_catalog") && ref.name != fresh)
    let idx ← MaintenanceContract.Catalog.inventory.findSome? fun h => do
      guard (h.schema == "pg_catalog")
      h.indexes.find? (·.name == ref.name)
    return stock [row "pg_class" idx.oid idx.name "i" (some "pg_catalog")] []
      [⟨idx.oid,none,true,[],false,false⟩]
  | _ => none

structure Change where
  catalog : String
  oid : Nat
  before : Name
  after : Name
  deriving Lean.ToJson

private def edits (s : RenameContract.State) (out : RenameContract.Output) : List Change :=
  (s.owners.objects.zip out.objects).filterMap fun (a,b) =>
    if a.name == b.name then none else some ⟨a.catalog,a.oid,a.name,b.name⟩

/-- Refuse to export the effect if anything other than names changes in
the registered projection, including the OID of the companion array. -/
def onlyNames (s : RenameContract.State) (out : RenameContract.Output) : Bool :=
  s.members == out.members && s.owners.objects.length == out.objects.length &&
    (s.owners.objects.zip out.objects).all fun (a,b) => {b with name := a.name} == a

inductive Rename (cmd : RenameCommand) where
  | accepted (s : RenameContract.State) (projected : renameState cmd = some s)
      (cert : RenameContract.Certificate (some s) cmd)
      (stable : onlyNames s cert.after = true)
  | rejected (s : RenameContract.State) (projected : renameState cmd = some s)
      (code : String) (failure : RenameContract.transition s cmd = .error (.sql code))
      (impossible : ¬ Nonempty (RenameContract.Certificate (some s) cmd))

private def rename? (cmd : RenameCommand) : Option (Rename cmd) := do
  let ⟨s,projected⟩ ← (renameState cmd).attach
  guard (RenameContract.legal s)
  match failure : RenameContract.transition s cmd with
  | .error (.sql code) => return .rejected s projected code failure (RenameContract.noCertificate failure)
  | .ok _ =>
    let .ok cert := RenameContract.check (some s) cmd 1024 | none
    if unchanged : onlyNames s cert.after then
      guard (!(edits s cert.after).isEmpty)
      return .accepted s projected cert unchanged
    none
  | .error .outside => none

/-- PostgreSQL can bind this array but rejects moving it independently
of its element. No guessed pg_temp OID or dependency graph is needed. -/
theorem arrayRefusal (o : Object) (array : o.implicitArray = true)
    (ty : o.catalog = "pg_type") (s : SchemaMoveContract.State) (dst : Object) :
    SchemaMoveContract.primary s o dst true = .error (.sql "42809") := by
  simp only [SchemaMoveContract.primary,ty,ite_true,array]
  rfl

private def arrayMove? (p : List Name) :
    Option {o : Object // ∀ s dst, SchemaMoveContract.primary s o dst true = .error (.sql "42809")} := do
  let name ← systemName p
  let (base,arr) ← typePair (name.dropPrefix "_").toString
  guard (arr.name == name && base.arrayOid == some arr.oid)
  if linked : arr.implicitArray then
    if ty : arr.catalog = "pg_type" then return ⟨arr,arrayRefusal arr linked ty⟩
  none

private def search? (r : ConstraintRef) (edit : MappingEdit) :
    Option {code : String // code = "3F000" ∧ ∀ out,
      ¬ TextSearchContract.Step (SearchStock.state r.name) (.configuration r edit) out} := do
  let .assign _ [token] [dictionary] := edit | none
  guard (r.database.isNone && r.schema.all (· == "pg_catalog") && Objects.stockConfiguration r.name &&
    TableNamespace.idOK token && dictionary.database.isNone && TableNamespace.idOK dictionary.name &&
    dictionary.schema.any (fun ns => TableNamespace.idOK ns && unknownSchema ns))
  match h : TextSearchContract.changeMapping (SearchStock.state r.name) (SearchStock.config r.name) edit with
  | .error .namespace => return ⟨"3F000",rfl,fun _ => SearchStock.refused h⟩
  | _ => none

/-- A pg_catalog pseudo-type cannot occupy the public domain's slot.
Close the base, pseudo-type and generated array names independently. -/
private def domainState (name : Name) : WrittenDomainContract.State :=
  {database := "postgres", actor, superuser := true, ownedRoles := [actor], schemas,
   usableSchemas := schemas, createSchemas := schemas, creationSchema := some "public", searchPath := path,
   closedNames := [name,"_" ++ name,"int4","_int4"], temporarySchema := none, closedRoutines := [],
   routines := [], stockScalars := true, collations := [], domains := [],
   types := [⟨⟨"pg_catalog","int4"⟩,"b",some ⟨"pg_catalog","_int4"⟩,none,true⟩,
     ⟨⟨"pg_catalog","_int4"⟩,"b",none,none,true⟩,⟨⟨"pg_catalog",name⟩,"p",none,none,true⟩]}

private def domain? (d : TypeDefinition) :
    Option (Σ cmd, WrittenDomainContract.Certificate (domainState d.name) cmd) := do
  let .createDomain ⟨.int,[]⟩ [] := d.action | none
  guard (d.schema == some "public" && TableNamespace.idOK ("_" ++ d.name) &&
    !catalogNames.contains ("_" ++ d.name) &&
    creationTypes.any (fun t => t.name == d.name && !t.ordinary && t.arrayOid.isNone))
  let cmd ← WrittenDomainContract.ofTypeDefinition d
  let .accepted cert := WrittenDomainContract.decideDomain (domainState d.name) cmd | none
  let [entry] := cert.after.domains | none
  guard (entry.id == ⟨"public",d.name⟩ && entry.base == ⟨"pg_catalog","int4"⟩)
  return ⟨cmd,cert⟩

private def temporary : NominalContract.Snapshot :=
  {searchPath := ["pg_temp","pg_catalog","public"], enums := [], relations := [],
   closedNamespaces := ["pg_temp"], database := some "postgres", creationSchema := some "public"}

/-- This command initializes its own temporary namespace.
Validate the resulting identities and subsequent lookup
on the effective path with pg_temp first. -/
structure Temporary (n : Name) (labels : List String) : Type where
  valid : labels.all EnumContract.labelOK = true
  unique : labels.Nodup
  linked : NominalContract.WellFormed (EnumContract.created temporary ⟨"pg_temp",n⟩ labels)
  visible : NominalContract.lookupBase (EnumContract.created temporary ⟨"pg_temp",n⟩ labels) none n =
      some (.enumeration ⟨⟨"pg_temp",n⟩,labels⟩)

private def temp? (n : Name) (labels : List String) : Option (Temporary n labels) := do
  guard (TableNamespace.idOK n && TableNamespace.idOK ("_" ++ n))
  let out := EnumContract.created temporary ⟨"pg_temp",n⟩ labels
  if valid : labels.all EnumContract.labelOK then
    if unique : labels.Nodup then
      if linked : NominalContract.WellFormed out then
        if visible : NominalContract.lookupBase out none n = some (.enumeration ⟨⟨"pg_temp",n⟩,labels⟩) then
          return ⟨valid,unique,linked,visible⟩
  none

structure Result where
  issue : Option SelectContract.Diagnostic
  unchanged : Bool
  json : Json

private def result (rule : String) (state : Option String := none)
    (changes : List Change := []) (created : Json := .null) : Result :=
  let issue := state.map fun code =>
    ⟨"postgresql." ++ code,"PostgreSQL rejects the requested catalog name or namespace operation"⟩
  ⟨issue,false,Json.mkObj [("rule",toJson rule),("sqlstate",toJson state),
    ("changes",toJson changes),("created",created)]⟩

private def createdType (schema n : Name) (base : Option Nat) (labels : List String) : Json :=
  Json.mkObj [("schema",toJson schema),("name",toJson n),("array",toJson ("_" ++ n)),
    ("owner",toJson actor),("baseOid",toJson base),("labels",toJson labels)]

private def absent (stmt : Advanced.Statement) (rule : String) : Option Result := do
  let .reject code _ ← Definitions.decide? (Objects.evaluate stmt) | none
  return result rule (some code)

def check? (reason : String) (stmt : Advanced.Statement) : Option Result := do
  guard (reason? stmt == some reason)
  match stmt with
  | .objectRename cmd =>
    if let .rename (.catalog (.named .schema [n])) fresh := cmd then
      if unknownSchema n && TableNamespace.idOK fresh then return ← absent stmt "rename"
    match ← rename? cmd with
    | .accepted s _ cert _ => return result "rename" none (edits s cert.after)
    | .rejected _ _ code .. => return result "rename" (some code)
  | .schemaMove ⟨.typePath false p,"pg_temp"⟩ =>
    let _ ← arrayMove? p
    return result "move" (some "42809")
  | .schemaMove ⟨.catalog (.named .extension [n]),dest⟩ =>
    guard (TableNamespace.idOK n && TableNamespace.idOK dest)
    absent stmt "move"
  | .schemaMove ⟨.catalog (.routine .aggregate _ (some [⟨none,.unspecified,t⟩]) none),dest⟩ =>
    guard (TableNamespace.idOK dest && t.modifiers.isEmpty && (t.name matches .named ..))
    absent stmt "move"
  | .textSearch (.configuration r e) =>
    let failure ← search? r e
    return result "mapping" (some failure.val)
  | .typeDefinition d =>
    let _ ← domain? d
    return result "create-domain" none [] (createdType "public" d.name (some 23) [])
  | .enumDDL ⟨some "pg_temp",n,.create labels,none⟩ =>
    let _ ← temp? n labels
    return result "create-enum" none [] (createdType "pg_temp" n none labels)
  | _ => none

end SQLean.InitialCatalog.NamespaceAnalysis
