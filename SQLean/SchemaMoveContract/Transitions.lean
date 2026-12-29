import SQLean.SchemaMoveContract.Partial
import SQLean.SchemaMoveContract.Checker
import SQLean.AlterObjectContract.Json
import SQLean.ExtensionContract.Spec
import SQLean.InitialCatalog.Objects
import SQLean.IndexContract.Lookup

/-! Conditional namespace and dependency transitions. Object identities are
local to a command. For types the enclosing inventory includes the implicit
array plus the composite relation or domain constraint. The ordinary
namespace dependencies are deliberately a proper subset of the locations. -/

namespace SQLean.SchemaMoveContract.Transitions
open Advanced
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15, UTF8, database postgres, bootstrap superuser sqlean_test with effective search path pg_catalog, public. Permanent source and destination namespaces exist and permit the indicated operations. No concurrent DDL or relevant event triggers.",
  "The displayed application targets and signatures exist without competing overloads or destination collisions. The recorded OIDs are local identities. No table statistics. Stock index methods only. Application types are standalone composites with their implicit arrays or domains with one local constraint.",
  "A relocated extension is installed and relocatable with a single ordinary function and no relocation blockers. The projection records namespace columns and ordinary whole-object namespace dependencies for affected addresses."]

def dependencyConditions := [
  "PostgreSQL 16.15 as bootstrap superuser sqlean_test in postgres with path pg_catalog, public. The indicated extension is installed and the routine is uniquely visible, owned, has the displayed signature and is independent of any extension membership.",
  "The auto-extension dependency is initially present for removal and absent for addition. No relevant event triggers or concurrent changes."]

private def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return IndexContract.Lookup.compact source && obj.get? "tables" == some (.arr #[])

private def actor := "sqlean_test"
private def path := ["pg_catalog","public"]
private def app (n : Name) : Bool :=
  TableNamespace.idOK n && !n.startsWith "pg_" && n != "information_schema"
private def leaf? : List Name → Option (Name × Name)
  | [n] => do guard (app n); return ("public",n)
  | [sc,n] => do guard (app sc && app n); return (sc,n)
  | _ => none

private def row (cat : String) (schema : Option Name) (name : Name) (oid : Nat := 16384) : Object :=
  ⟨cat,oid,schema,name,actor,"",[],none,none,none,false,false,none,false,true⟩

private def namespaceId (first n : Name) : Nat :=
  if n == "public" then 2200 else if n == first then 16390 else 16391

private def initial (sc dst : Name) (objects : List Object)
    (locations dependencies : List Address) (absent : List (String × Name) := []) : State :=
  let names := (path ++ [sc,dst]).eraseDups
  let schemas := ([sc,dst].eraseDups).map fun n => row "pg_namespace" none n (namespaceId sc n)
  let owners : ObjectOwnerContract.State :=
    ⟨"postgres",actor,actor,[⟨actor,true,true,true,true,names,[]⟩],path,names,objects ++ schemas,none⟩
  let closed := (absent ++ owners.objects.map fun o => (o.catalog,o.name)).eraseDups
  let catalog : CatalogObjectContract.State :=
    ⟨⟨owners,[],[],[]⟩,closed,[],[],false,[],[],none,none⟩
  let atSource := fun (address : Address) => Location.mk address (namespaceId sc sc)
  ⟨catalog,locations.map atSource,dependencies.map atSource,[],[],InitialCatalog.Operators.methods⟩

private def address := CatalogObjectContract.address

private def single (sc dst : Name) (o : Object) (inputs : List Object := []) : State :=
  initial sc dst (o :: inputs) [address o] [address o]

private def composite (sc n : Name) : Object :=
  {row "pg_type" (some sc) n 16385 with kind := "c", arrayOid := some 16386}

private def typeState (sc dst n : Name) (domain : Bool) : State :=
  let ty := {composite sc n with kind := if domain then "d" else "c"}
  let array := {row "pg_type" (some sc) ("_" ++ n) 16386 with kind := "b", implicitArray := true}
  let addr := address ty
  if domain then
    let ck : RenameContract.Member := ⟨"pg_constraint",16387,0,"pg_type",ty.oid,"positive",0,false,none⟩
    let s := initial sc dst [ty,array] [addr,address array,⟨ck.catalog,ck.oid,0⟩] [addr]
    {s with catalog := {s.catalog with inventory := {s.catalog.inventory with members := [ck]}}}
  else
    let rel := {row "pg_class" (some sc) n 16387 with kind := "c"}
    let s := initial sc dst [ty,array,rel] [addr,address array,address rel] [addr]
    let layout : RenameContract.Relation := ⟨rel.oid,some ty.oid,false,[],false,false⟩
    {s with catalog := {s.catalog with inventory := {s.catalog.inventory with relations := [layout]}}}

private def extension (n dst : Name) : State :=
  let ext := row "pg_extension" none n
  let member := {row "pg_proc" (some "public") "relocation_member" 16385 with kind := "f"}
  let rows := [address ext,address member]
  let s := initial "public" dst [ext,member] rows rows
  {s with extensions := [⟨ext.oid,true,[address member],[]⟩]}

private def input? (sc : Name) (t : DataType) : Option Object := do
  guard (t.modifierValues.isEmpty && !t.name.isArray)
  let (schema,n) ← ConversionContract.typeName t.name
  if schema.all (· == "pg_catalog") && ["int4","text"].contains n then
    return {row "pg_type" (some "pg_catalog") n (if n == "int4" then 23 else 25) with kind := "b"}
  guard (schema == some sc && app n && TableNamespace.idOK ("_" ++ n))
  return composite sc n

private def signature (sc : Name) (args : List DataType) : Option (List Nat × List Object) := do
  let types ← args.mapM (input? sc)
  let ids := types.map (·.oid)
  guard (types.eraseDups.length ≤ 1 && [[],[23],[25],[16385,16385],[23,23]].contains ids)
  return (ids,types.eraseDups)

/-- The scope of this projection is defined by syntax, type identities,
stock presence checks and the supplied table inventory. -/
def inventory (cmd : SchemaMove) : Option State := do
  let dst := cmd.destination
  guard (app dst)
  match cmd.target with
  | .typePath domain ids =>
    let (sc,n) ← leaf? ids
    guard (!InitialCatalog.catalogNames.contains n && !n.startsWith "_" && TableNamespace.idOK ("_" ++ n))
    return typeState sc dst n domain
  | .catalog (.named .extension [n]) =>
    guard (app n && ExtensionContract.filePart n && InitialCatalog.Objects.freshName .extension n)
    return extension n dst
  | .catalog (.named k ids) =>
    let (sc,n) ← leaf? ids
    if k == .statistics then return initial sc dst [] [] [] [("pg_statistic_ext",n)]
    guard ([.tsConfig,.tsParser,.tsDictionary,.tsTemplate,.collation,.conversion].contains k &&
      InitialCatalog.Objects.freshName k n)
    return single sc dst (row (SecurityLabelContract.catalogOf k) (some sc) n)
  | .catalog (.routine k ids ds none) =>
    let (sc,n) ← leaf? ids
    guard (!InitialCatalog.routineNames.contains n)
    let args := ds.getD []
    guard (args.all fun a => [.input,.unspecified].contains a.mode)
    let (oids,types) ← signature sc (args.map (·.type))
    guard (k != .aggregate || oids == [] || oids == [23])
    let kind := if k == .aggregate then "a" else if k == .procedure then "p" else "f"
    let o := {row "pg_proc" (some sc) n with args := oids,kind}
    let s := single sc dst o types
    return {s with catalog := {s.catalog with inventory := {s.catalog.inventory with signatures := [⟨o.oid,oids⟩]}}}
  | .catalog (.operatorGroup cls r method) =>
    let sc := r.schema.getD "public"
    guard (app sc && app r.name)
    if InitialCatalog.Objects.freshName .accessMethod method then return initial sc dst [] [] []
    guard (["btree","hash"].contains method && !InitialCatalog.Operators.present cls method r)
    let cat := if cls then "pg_opclass" else "pg_opfamily"
    return single sc dst {row cat (some sc) r.name with method := some method}
  | .catalog (.operator id) =>
    let sc := id.ref.schema.getD "public"
    guard (app sc && TableNamespace.idOK id.ref.name)
    let (args,types) ← signature sc [← id.left,← id.right]
    guard ((args == [23,23] && !InitialCatalog.Operators.integerOperators.contains id.ref.name) ||
      args == [16385,16385])
    return single sc dst {row "pg_operator" (some sc) id.ref.name with args} types
  | _ => none

structure Report where
  conditions : List String
  issue : Option String
  json : Json
  unchanged : Bool

theorem determined (a b : Certificate (some s) cmd) : a.after = b.after := by
  have aa := a.resolved
  have bb := b.resolved
  have ap := a.permitted
  have bp := b.permitted
  have ha := (Option.some.inj a.supplied).symm
  have hb := (Option.some.inj b.supplied).symm
  rw [ha] at aa ap
  rw [hb] at bb bp
  rw [Except.ok.inj (aa.symm.trans bb)] at ap
  have eq := Except.ok.inj (ap.symm.trans bp)
  rw [a.transition,b.transition,ha,hb,(Prod.mk.inj eq).1,(Prod.mk.inj eq).2]

def check? (source : String) (cmd : SchemaMove) : Option Report := do
  guard (compact source)
  let s ← inventory cmd
  let (addr,after,issue) ← match check (some s) cmd with
    | .ok c => some (some c.target.address,c.after,none)
    | .error (.invalid d) => do
      guard (d.code.startsWith "postgresql.")
      pure (none,project s,some (d.code.dropPrefix "postgresql.").toString)
    | _ => none
  return ⟨conditions,issue,Json.mkObj [("sqlstate",toJson issue),("address",toJson addr),
    ("inventory",toJson s),("before",toJson (project s)),("after",toJson after)],project s == after⟩

private def dependency? (cmd : AlterObject) : Option Report := do
  let .extensionDependency remove ext := cmd.action | none
  let .routine k id := cmd.target | none
  let sc := id.schema.getD "public"
  guard (app sc && app id.name && !InitialCatalog.routineNames.contains id.name &&
    app ext && ExtensionContract.filePart ext && InitialCatalog.Objects.freshName .extension ext && (id.arguments.getD []).isEmpty)
  let names := (path ++ [sc]).eraseDups
  let fn : AlterObjectContract.Object :=
    ⟨if k == .procedure then .procedure else .function,16384,sc,id.name,actor,none,[]⟩
  let edges : List AlterObjectContract.Dependency := if remove then [⟨"pg_proc",fn.oid,ext⟩] else []
  let s : AlterObjectContract.State :=
    ⟨"postgres",actor,true,[actor],names,names,names,path,[ext],[fn],edges⟩
  let .ok cert := AlterObjectContract.check (some s) cmd 1024 | none
  return ⟨dependencyConditions,none,Json.mkObj [("sqlstate",Json.null),("inventory",toJson s),
    ("before",toJson s.dependencies),("after",toJson cert.after.dependencies)],s == cert.after⟩

def alter? (source : String) (cmd : AlterObject) : Option Report := do
  guard (compact source)
  if let some move := Partial.routine? cmd then return ← check? source move
  if let .relation .table _ false := cmd.target then
    let .setSchema _ := cmd.action | none
    let some (.error "42501") := InitialCatalog.Objects.evaluate (.alterObject cmd) | none
    return ⟨["PostgreSQL 16.15 with system catalog modifications disabled and the standard pg_catalog search path."],
      some "42501",Json.mkObj [("sqlstate",toJson "42501"),("protectedCatalog",toJson true)],true⟩
  dependency? cmd

end SQLean.SchemaMoveContract.Transitions
