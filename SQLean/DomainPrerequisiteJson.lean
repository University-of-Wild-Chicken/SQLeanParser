import SQLean.DomainPrerequisites
import SQLean.DefinitionPrerequisiteJson

namespace SQLean.DomainPrerequisites
open Advanced
open Lean (Json toJson)
open WrittenDomainContract (Obstacle)

def relevant : Advanced.Statement → Bool
  | .writtenDomain _ | .typeDefinition _ => true
  | _ => false

private def target : Advanced.Statement → List Name
  | .writtenDomain cmd => cmd.path
  | .typeDefinition cmd => cmd.schema.toList ++ [cmd.name]
  | _ => []

def conditions := [
  "PostgreSQL 16.15, stable catalog and search path, standard transformation rules without custom hooks or concurrent DDL.",
  "Supplied type inventories close their declared names over the registered schemas. Ownership, type usage, schema privileges and checked constraint names must be complete."]

def diagnostic : Obstacle → String × String
  | .key => ("domain.key","A domain cannot have a key, exclusion or foreign-key constraint.")
  | .generated => ("domain.generated","A domain cannot have an identity or generated column definition.")
  | .attributes => ("domain.attributes","The constraint attributes are unavailable for this domain clause.")
  | .inheritance => ("domain.inheritance","A domain CHECK cannot be declared NO INHERIT at creation.")
  | .defaultMarker => ("domain.default_marker","DEFAULT cannot appear as a value inside this stored expression.")
  | .subquery => ("domain.subquery","A domain default or CHECK cannot contain this subquery.")
  | .defaultColumn => ("domain.default_column","A domain default has no column namespace.")
  | .missingColumn => ("domain.check_column","A domain CHECK cannot resolve the referenced column.")

private def inventory (stmt : Advanced.Statement) : String × String :=
  match stmt with
  | .writtenDomain _ => ("domainState","WrittenDomainContract.State")
  | .typeDefinition d =>
    if (WrittenDomainContract.ofTypeDefinition d).isSome then ("domainState","WrittenDomainContract.State")
    else ("typeDefinitionState","TypeDefinitionContract.State")
  | _ => ("","")

private def action (stmt : Advanced.Statement) : String :=
  match stmt with
  | .writtenDomain d => match d.edit with
    | .create .. => "create-domain"
    | .setDefault _ => "domain-default"
    | .add _ => "domain-constraint"
    | .alter _ => "alter-domain"
  | .typeDefinition d => match d.action with
    | .createDomain .. => "create-domain"
    | .alterDomain _ => "alter-domain"
    | .createComposite _ => "create-composite"
    | .alterComposite .. => "alter-composite"
    | .storage _ => "type-storage"
  | _ => ""

def report (stmt : Advanced.Statement) (result : Verdict) : Json :=
  let (field,ty) := inventory stmt
  let pending := result == .pending
  let steps := match action stmt with
    | "create-composite" =>
      ["creation schema and CREATE","name occupancy","duplicate field names","field types and USAGE"]
    | "create-domain" =>
      ["creation schema and CREATE","name occupancy","base type and USAGE","collation and declarations","stored CHECK expressions"]
    | "alter-composite" | "type-storage" =>
      ["schema access and object lookup","kind and ownership","attribute or storage changes"]
    | _ => ["schema access and object lookup","kind and ownership","constraint name and expression types","declaration checks"]
  let extras := match stmt,result with
    | .writtenDomain cmd,.impossible why =>
      [("clauseSqlstate",toJson why.state),("markerExcludesTyping",toJson (marker? cmd).isSome)]
    | _,_ => []
  Json.mkObj ([
    ("kind",toJson "type-prerequisites"),("stage",toJson "catalog-check"),
    ("action",toJson (action stmt)),("target",toJson (target stmt)),
    ("status",toJson (if pending then "unsupported" else "invalid")),
    ("resolution",toJson (if pending then "registration" else "catalog-independent-refutation")),
    ("obligations",toJson [Json.mkObj [("field",toJson field),("type",toJson ty)]]),
    ("conditions",toJson conditions),("checkOrder",toJson steps)] ++ extras)

structure Certificate (source : String) (stmt : Advanced.Statement) where
  input : Input
  decoded : DefinitionPrerequisites.decode source = some input
  coherent : input.coherent = true
  verdict : Verdict
  proof : Derives input stmt verdict

def check? (source : String) (stmt : Advanced.Statement) : Option (Certificate source stmt) := do
  match decoded : DefinitionPrerequisites.decode source with
  | none => none
  | some data =>
    if legal : data.coherent then
      let path := target stmt
      guard (!path.isEmpty && path.length ≤ 3 && path.all TableNamespace.idOK)
      -- No fallback from a detailed but incomplete type transition.
      if stmt matches .typeDefinition _ then guard (data.data == .unspecified)
      let result ← infer data stmt
      return ⟨data,decoded,legal,result.val,result.property⟩
    none

end SQLean.DomainPrerequisites
