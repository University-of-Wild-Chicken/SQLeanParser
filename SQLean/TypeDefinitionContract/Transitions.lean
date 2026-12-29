import SQLean.InitialCatalog.Definitions
import SQLean.InitialCatalog.TypeCreation
import SQLean.TypeDefinitionContract.Checker
import SQLean.TypeDefinitionContract.Json
import SQLean.IndexContract.Lookup

/-! Project a stock type namespace or an explicitly described independent
composite. Resolution of an edited field always uses the pre-edit layout.
OID variables for application types stay private to the transition. -/
namespace SQLean.TypeDefinitionContract.Transitions
open Advanced
open Lean (Json toJson)

structure Report where
  issue : Option String
  conditions : List String
  json : Json

private def report (issue : Option String) (conditions : List String)
    (kind : String) (fields : List (String × Json)) : Report :=
  ⟨issue,conditions,Json.mkObj ([("kind",toJson kind),("sqlstate",toJson issue)] ++ fields)⟩

private def compact (source : String) : Bool :=
  IndexContract.Lookup.compact source && (decodeCatalogJson source).toOption == some []

private def editConditions := [
  "PostgreSQL 16.15, database postgres, bootstrap role sqlean_test owns the displayed standalone composite and has schema and type privileges. The named schema exists. The search path is pg_catalog, public.",
  "The composite initially has the displayed smallint slots, in order. No stored values, dependent relations, views, typed tables, other application types, shadowing, hooks or concurrent DDL. Null slots are dropped attributes."]

private def attributeType (oid : Nat) (name : Name) (arr : Nat) (collation := 0) :
    List BaseTypeContract.TypeRow :=
  let base : BaseTypeContract.TypeRow := {
    oid,name,schema := "pg_catalog",owner := "sqlean_test",arrayOid := arr,collation}
  [base,{base with oid := arr,name := "_" ++ name,category := "A",element := oid,arrayOid := 0}]

private def scalars :=
  attributeType 16 "bool" 1000 ++ attributeType 21 "int2" 1005 ++ attributeType 23 "int4" 1007 ++
    attributeType 20 "int8" 1016 ++ attributeType 25 "text" 1009 100 ++ attributeType 1043 "varchar" 1015 100

/-- Do not infer absence for any unprojected pg_catalog type. -/
private def fieldName? (a : CompositeAttributeDefinition) : Option Name := do
  guard (DDLContract.userColumn a.name && a.collation.isNone)
  let .named t := a.type | none
  guard (t.base.modifiers.isEmpty)
  let (ns,n) ← ConversionContract.typeName t.base.name
  guard (ns.all (· == "pg_catalog") && DDLContract.exactName n)
  guard (!InitialCatalog.catalogNames.contains n || scalars.any (·.name == n))
  return n

private def inventory (ns n : Name) (commands : List CompositeAttributeCommand) :
    Option StructuredTypeContract.State := do
  guard (DDLContract.exactName ns && !ns.startsWith "pg_" && ns != "information_schema" &&
    DDLContract.exactName n && DDLContract.exactName ("_" ++ n) &&
    !InitialCatalog.relationNames.contains n && !InitialCatalog.catalogNames.contains n &&
    !commands.isEmpty && commands.length ≤ 32)
  let mut used := []
  let mut prior := []
  for command in commands do
    match command.edit with
    | .drop a _ =>
      guard (DDLContract.userColumn a)
      prior := prior ++ [a]
    | .change a =>
      used := (← fieldName? a) :: used
      prior := prior ++ [a.name]
    | .add a => used := (← fieldName? a) :: used
  guard (!used.contains ("_" ++ n))
  let attrs : List StructuredTypeContract.Attribute := prior.eraseDups.map fun a => ⟨a,21,-1,0⟩
  let subject : BaseTypeContract.TypeRow :=
    {oid := 16384,schema := ns,name := n,owner := "sqlean_test",kind := "c",category := "C",arrayOid := 16385}
  let types := scalars ++ [subject,BaseTypeContract.companion subject 16385 ("_" ++ n)]
  let path := ["pg_catalog","public"]
  let spaces := (path ++ [ns]).eraseDups
  let catalog : BaseTypeContract.State := {
    database := "postgres",actor := "sqlean_test",superuser := true,owned := []
    namespaces := [⟨"pg_catalog",11,true,true⟩,⟨"public",2200,true,false⟩] ++
      (if ns == "public" then [] else [⟨ns,16386,true,false⟩])
    creationSchema := some "public",searchPath := path,closedTypes := (n :: used).eraseDups
    closedRoutines := [],descendants := [],freshOids := [],types,routines := []
    pinnedRoutines := [],pinnedTypes := scalars.map (·.oid)}
  return {
    catalog,collations := ⟨"postgres","UTF8",true,[],spaces,spaces,path,[]⟩
    createSchemas := [],closedCollations := [],typeUsage := types.map (·.oid)
    classes := [],closedOpclassTypes := [],binaryCoercions := [],executable := [],immutable := []
    ranges := [],constructors := [],casts := [],composites := [⟨16387,16384,attrs⟩]
    closedRelations := [n],existingRelations := [(ns,n)],freshObjects := []
    alterRelations? := some [⟨ns,n,catalog.actor,some (attrs.map some),true⟩]}

private def slots (s : StructuredTypeContract.State) : Option (List (Option StructuredTypeContract.Attribute)) := do
  let [row] ← s.alterRelations? | none
  row.layout

/-- The very same input state must justify the transition or exclude all
possible output states. A coverage failure establishes neither branch. -/
inductive Edit (s : StructuredTypeContract.State) (path : List Name) (ops : List CompositeAttributeCommand) where
  | accepted (cert : StructuredTypeContract.Certificate (some s) (.alterComposite path ops))
  | rejected (code : String)
      (failed : StructuredTypeContract.alterComposite s path ops = .error (.sql code))
      (impossible : ∀ after, ¬StructuredTypeContract.Transition s (.alterComposite path ops) after)

private def run? (s : StructuredTypeContract.State) (path : List Name)
    (ops : List CompositeAttributeCommand) : Option (Edit s path ops) := do
  guard (StructuredTypeContract.legal s && decide (StructuredTypeContract.WellShaped (.alterComposite path ops)))
  match h : StructuredTypeContract.alterComposite s path ops with
  | .ok _ => return .accepted (← (StructuredTypeContract.check (some s) (.alterComposite path ops)).toOption)
  | .error (.sql code) => return .rejected code h fun _ => StructuredTypeContract.alter_error_excludes_transition h
  | _ => none

private def edit? (path : List Name) (ops : List CompositeAttributeCommand) : Option Report := do
  let (ns,n) ← match path with
    | [n] => some ("public",n)
    | [ns,n] => some (ns,n)
    | _ => none
  let s ← inventory ns n ops
  let before ← slots s
  let fields := [("schema",toJson ns),("name",toJson n),("before",toJson before)]
  match ← run? s path ops with
  | .accepted cert => return report none editConditions "alter" (("after",toJson (← slots cert.after)) :: fields)
  | .rejected code .. => return report (some code) editConditions "alter" (("after",toJson before) :: fields)

private def asField (n : Name) (ty : DataType) : CompositeAttributeDefinition :=
  let t : ObjectTypeName := match ty.name with
    | .declaredArray el keyword bounds => ⟨{ty with name := el},false,keyword,bounds⟩
    | .array el => ⟨{ty with name := el},false,true,[]⟩
    | _ => ⟨ty,false,false,[]⟩
  ⟨n,.named t,none⟩

/-- Both public syntactic representations use the same ALTER semantics. -/
def asEdit : CompositeAlter → CompositeAttributeEdit
  | .drop n guarded => .drop n guarded
  | .add n ty => .add (asField n ty)
  | .change n ty => .change (asField n ty)

private def storage? (cmd : TypeDefinition) : Option Report := do
  guard (cmd.schema.all (· == "public") && !InitialCatalog.catalogNames.contains cmd.name &&
    DDLContract.exactName ("_" ++ cmd.name))
  let id : Id := ⟨"public",cmd.name⟩
  let base : BaseType := ⟨id,"sqlean_test",-1,"plain",true⟩
  let path := ["pg_catalog","public"]
  let s : State := {
    actor := base.owner,superuser := true,ownedRoles := [],schemas := path,usableSchemas := path
    createSchemas := ["public"],creationSchema := some "public",searchPath := path
    closedNames := [cmd.name],builtinUsage := [],otherTypes := [arrayId id],otherRelations := []
    domains := [],composites := [],bases := [base]}
  let cert ← (check (some s) cmd).toOption
  let [after] := cert.after.bases | none
  return report none [
    "PostgreSQL 16.15, public variable-length base type with plain storage, owned by bootstrap superuser sqlean_test. No domains, shadowing, concurrent DDL, event triggers or custom privilege checks."]
    "storage" [("before",toJson base),("after",toJson after)]

def definition? (source : String) (cmd : TypeDefinition) : Option Report := do
  guard (compact source)
  match cmd.action with
  | .alterComposite action cascade => edit? (cmd.schema.toList ++ [cmd.name]) [⟨asEdit action,cascade⟩]
  | .storage _ => storage? cmd
  | .createComposite _ =>
    let conditions := InitialCatalog.Definitions.conditionsFor (.typeDefinition cmd)
    match ← InitialCatalog.Definitions.decide? (InitialCatalog.Definitions.composite cmd) with
    | .reject code _ => return report (some code) conditions "type-lookup" []
    | .accept row _ => return report none conditions "create" [("composite",toJson row)]
  | _ => none

def structured? (source : String) (cmd : StructuredTypeDDL) : Option Report := do
  guard (compact source && decide (StructuredTypeContract.WellShaped cmd))
  if let .alterComposite path ops := cmd then return ← edit? path ops
  let conditions := InitialCatalog.Definitions.conditions ++ [
    "Stock btree operator classes, binary coercions and support routines. The UTF8 catalog has C, POSIX, en_US and en-x-icu collations. Fresh object identities are compared through their names and links. System catalog modifications are disabled."]
  match ← InitialCatalog.Definitions.decide? (InitialCatalog.TypeCreation.check cmd) with
  | .reject code _ => return report (some code) conditions "structured-lookup" []
  | .accept (.composite name arr fields) _ =>
    return report none conditions "create-structured"
      [("name",toJson name),("arrayName",toJson arr),("attributes",toJson fields)]
  | .accept (.range name arr multi ma sub cls coll diff constructors) _ =>
    return report none conditions "range" [
      ("name",toJson name),("arrayName",toJson arr),("multi",toJson multi),("multiArray",toJson ma),
      ("subtype",toJson sub),("opclass",toJson cls),("collation",toJson coll),
      ("difference",toJson diff),("constructors",toJson constructors)]
  | _ => none

end SQLean.TypeDefinitionContract.Transitions
