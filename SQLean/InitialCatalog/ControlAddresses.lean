import SQLean.InitialCatalog.AddressLookup
import SQLean.InitialCatalog.Spec
import SQLean.RenameContract.Checker
import SQLean.SchemaMoveContract.Spec
import SQLean.ExtensionContract.Spec
import SQLean.AlterObjectContract.Spec

/-! Standalone address checks in the initial database. Only close names
whose stock inventories are known. Destination checks cannot be used to
infer that the source of a move or rename actually exists. -/
namespace SQLean.InitialCatalog.ControlAddresses
open Advanced
open Lean (Json toJson)

private def pending? : Advanced.Statement → Option String
  | .objectRename _ => some "rename.catalog"
  | .alterObject _ => some "alter_object.state"
  | .schemaMove _ => some "schema_move.catalog"
  | .catalogObject (.extensionMember "plpgsql" true (.operatorGroup ..)) => some "object_address.catalog"
  | _ => none

def relevant (stmt : Advanced.Statement) := (pending? stmt).isSome

private def obj (cat : String) (oid : Nat) (name : Name) (ns : Option Name := none)
    (kind := "") (args : List Nat := []) : ObjectOwnerContract.Object :=
  ⟨cat,oid,ns,name,"sqlean_test",kind,args,none,none,none,false,false,none,false,false⟩

private def stock (rows : List ObjectOwnerContract.Object)
    (extra : List (String × Name)) : RenameContract.State :=
  let path := ["pg_catalog","public"]
  let owner := "sqlean_test"
  let keys := (rows.map fun o => (o.catalog,o.name)) ++ extra
  ⟨⟨"postgres",owner,owner,[⟨owner,true,true,true,true,path,[]⟩],path,path,rows,some keys⟩,[],[],[]⟩

private def procs := [obj "pg_proc" 456 "hashvarlena" (some "pg_catalog") "f" [2281],
                       obj "pg_proc" 3097 "varchar_support" (some "pg_catalog") "f" [2281]]

/-- Only establish destination absence from the complete routine or
language name inventory. The small positive projection alone is insufficient. -/
private def rename? (cmd : RenameCommand) : Option (RenameContract.State × String × Nat × Name) := do
  let .rename target fresh := cmd | none
  guard (TableNamespace.idOK fresh)
  match target with
  | .routine .function ["pg_catalog",n] (some [⟨none,.unspecified,t⟩]) none =>
    let .named ns "internal" := t.name | none
    guard (ns.all (· == "pg_catalog") && t.modifiers.isEmpty && !routineNames.contains fresh)
    let row ← procs.find? (·.name == n)
    let types := [obj "pg_type" 2281 "internal" (some "pg_catalog") "p"]
    return (stock (types ++ procs) [("pg_proc",fresh)],"pg_proc",row.oid,fresh)
  | .catalog (.named .language ["plpgsql"]) =>
    guard (!["plpgsql","internal","sql","c"].contains fresh)
    return (stock [obj "pg_language" 13666 "plpgsql"] [("pg_language",fresh)],"pg_language",13666,fresh)
  | _ => none

private structure Key where
  catalog : String
  oid : Nat
  schema : Option Name
  name : Name
  kind : String
  args : List Nat
  owner : Name
  deriving DecidableEq

private def identityOf (o : ObjectOwnerContract.Object) : Key :=
  ⟨o.catalog,o.oid,o.schema,o.name,o.kind,o.args,o.owner⟩

private def renamed (s : RenameContract.State) (cat : String) (id : Nat) (fresh : Name) :=
  s.owners.objects.map fun x =>
    if x.catalog == cat && x.oid == id then {x with name := fresh} else x

private def extension (dest : Name) : SchemaMoveContract.State :=
  let keys := [("pg_namespace",dest)]
  let base := stock [obj "pg_extension" 13662 "plpgsql"] keys
  ⟨⟨base,("pg_extension","plpgsql") :: keys,[],[],false,[],[],none,none⟩,[],[],[],[],[]⟩

inductive Evidence (stmt : Advanced.Statement) where
  | lookup (code : String) (failure : Objects.evaluate stmt = some (.error code))
  | membership (code : String) (failure : AddressLookup.membership stmt = some (.error code))
  | skipped (proof : Unchanged stmt [] [])
  | crossDatabase (cmd : RenameCommand) (shape : stmt = .objectRename cmd)
      (failure : RenameContract.transition (stock [] []) cmd = .error (.sql "0A000"))
      (excluded : ¬ Nonempty (RenameContract.Certificate (some (stock [] [])) cmd))
  | move (cmd : SchemaMove) (shape : stmt = .schemaMove cmd)
      (wf : SchemaMoveContract.legal (extension cmd.destination) = true)
      (bound : CatalogObjectContract.Bound)
      (source : SchemaMoveContract.resolve (extension cmd.destination) cmd.target = .ok bound)
      (failed : SchemaMoveContract.plan (extension cmd.destination) cmd bound = .error (.sql "3F000"))
      (excluded : ¬ Nonempty (SchemaMoveContract.Certificate (some (extension cmd.destination)) cmd))
  | rename (cmd : RenameCommand) (shape : stmt = .objectRename cmd)
      (before : RenameContract.State) (cat : String) (id : Nat) (fresh : Name)
      (projection : rename? cmd = some (before,cat,id,fresh))
      (cert : RenameContract.Certificate (some before) cmd)
      (exactKeys : cert.after.objects.map identityOf = (renamed before cat id fresh).map identityOf)

private def decide? (stmt : Advanced.Statement) : Option (Evidence stmt) := do
  match shape : stmt with
  | .catalogObject (.extensionMember "plpgsql" true (.operatorGroup ..)) =>
    let .reject code failure ← Definitions.decide? (AddressLookup.membership stmt) | none
    return .membership code failure
  | .schemaMove cmd =>
    if cmd.target matches .catalog (.named .extension ["plpgsql"]) then
      guard (TableNamespace.idOK cmd.destination && unknownSchema cmd.destination)
      let s := extension cmd.destination
      if wf : SchemaMoveContract.legal s then
        match source : SchemaMoveContract.resolve s cmd.target with
        | .ok b =>
          match failed : SchemaMoveContract.plan s cmd b with
          | .error (.sql "3F000") =>
            return .move cmd shape wf b source failed (SchemaMoveContract.noMove source failed)
          | _ => none
        | _ => none
      else none
    else guard (cmd.target matches .catalog (.operatorGroup ..) | .typePath ..)
  | .alterObject ⟨.routine .., action⟩ =>
    guard (action matches .extensionDependency _ "plpgsql" | .setSchema _)
  | .objectRename cmd =>
    if let .rename (.relation _ true ref _) fresh := cmd then
      guard (ref.schema.isSome && TableNamespace.idOK fresh && TableNamespace.idOK ref.name &&
        ref.database.all TableNamespace.idOK && ref.schema.all TableNamespace.idOK)
      if ref.database.any (· != "postgres") then
        match failure : RenameContract.transition (stock [] []) cmd with
        | .error (.sql "0A000") => return .crossDatabase cmd shape failure (RenameContract.noCertificate failure)
        | _ => none
      let .unchanged proof ← analyze stmt | none
      return .skipped proof
    match projection : rename? cmd with
    | some (s,cat,id,fresh) =>
      let .ok cert := RenameContract.check (some s) cmd 1024 | none
      if exactKeys : cert.after.objects.map identityOf = (renamed s cat id fresh).map identityOf then
        return .rename cmd shape s cat id fresh projection cert exactKeys
      none
    | none => guard (cmd matches .rename (.routine .function ..) _ | .rename (.routine .aggregate ..) _)
  | _ => none
  let .reject code failed ← Definitions.decide? (Objects.evaluate stmt) | none
  return .lookup code failed

structure Certificate (schema reason : String) (stmt : Advanced.Statement) where
  compact : StandaloneUtility.accepts schema = true
  pending : pending? stmt = some reason
  proof : Evidence stmt
  selected : decide? stmt = some proof

def check? (schema reason : String) (stmt : Advanced.Statement) : Option (Certificate schema reason stmt) := do
  if pending : pending? stmt = some reason then
    if compact : StandaloneUtility.accepts schema then
      let ⟨e,h⟩ ← (decide? stmt).attach
      return ⟨compact,pending,e,h⟩
    else none
  else none

variable {schema reason : String} {stmt : Advanced.Statement}

def Certificate.profile (_ : Certificate schema reason stmt) : String :=
  match stmt with
  | .objectRename _ => RenameContract.profileName
  | .alterObject _ => AlterObjectContract.profileName
  | .schemaMove _ => SchemaMoveContract.profileName
  | _ => ExtensionContract.profileName

def Certificate.issue (c : Certificate schema reason stmt) : Option SelectContract.Diagnostic :=
  let code := match c.proof with
    | .lookup code _ | .membership code _ => some code
    | .crossDatabase .. => some "0A000"
    | .move .. => some "3F000"
    | _ => none
  code.map fun x => ⟨"postgresql." ++ x, "PostgreSQL rejected the initial catalog address lookup"⟩

def Certificate.unchanged (c : Certificate schema reason stmt) : Bool :=
  c.proof matches .skipped ..

def Certificate.conditions (_ : Certificate schema reason stmt) : List String :=
  Objects.conditionsFor stmt ++ [
    "No temporary namespace has been allocated. The stock plpgsql extension and language have OIDs 13662 and 13666.",
    "Stock routine names and signatures are complete for the projected addresses. Rename changes only the name of its addressed row. No handlers are invoked."]

def Certificate.json (c : Certificate schema reason stmt) : Json :=
  let state := c.issue.map fun d => (d.code.dropPrefix "postgresql.").toString
  let (rule,fields) := match c.proof with
    | .lookup .. => ("lookup",[])
    | .membership .. => ("membership",[])
    | .crossDatabase .. => ("crossDatabase",[])
    | .move _ _ _ b .. => ("destination",[("catalog",toJson b.address.catalog),("oid",toJson b.address.oid)])
    | .skipped .. => ("skipped",[])
    | .rename _ _ s cat id _ _ cert _ =>
      ("rename",[("before",toJson s),("after",toJson cert.after),("catalog",toJson cat),("oid",toJson id)])
  Json.mkObj ([("rule",toJson rule),("sqlstate",toJson state)] ++ fields)

end SQLean.InitialCatalog.ControlAddresses
