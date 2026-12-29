import SQLean.CatalogObjectContract.Spec
import SQLean.DefinitionPrerequisiteJson

/-! Bind object-address and owner obligations to a coherent compact
descriptor. The ordered evaluators take priority on registered catalogs. -/
namespace SQLean.ObjectPrerequisites
open Advanced
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 with stable object names, implicit array identities, roles and privileges.",
  "The extension or recipient may fail to resolve before the target. A prerequisite failure leaves the first SQLSTATE open."]

structure Compact (source : String) where
  input : DefinitionPrerequisites.Input
  decoded : DefinitionPrerequisites.decode source = some input
  consistent : input.coherent = true
  compact : input.data = .unspecified

def compact? (source : String) : Option (Compact source) := do
  match decoded : DefinitionPrerequisites.decode source with
  | none => none
  | some input =>
    match compact : input.data with
    | .unspecified =>
      if consistent : input.coherent then return ⟨input,decoded,consistent,compact⟩
      none
    | _ => none

structure AddressReport (source : String) (cmd : CatalogObjectCommand) where
  context : Compact source
  invalid : Bool
  inspected : CatalogObjectContract.arrayDomain (CatalogObjectContract.target cmd) = invalid

def address? (source : String) (cmd : CatalogObjectCommand) : Option (AddressReport source cmd) := do
  return ⟨← compact? source,_,rfl⟩

theorem AddressReport.excludes (r : AddressReport source cmd) (bad : r.invalid = true) :
    ¬ Nonempty (CatalogObjectContract.Certificate snapshot cmd) :=
  CatalogObjectContract.excludesArrayDomain (r.inspected.trans bad)

structure OwnerReport (source : String) (cmd : AlterOwner) where
  context : Compact source
  oidFailure : Option String
  inspected : ObjectOwnerContract.largeTargetError cmd.target = oidFailure

def owner? (source : String) (cmd : AlterOwner) : Option (OwnerReport source cmd) := do
  return ⟨← compact? source,_,rfl⟩

theorem OwnerReport.excludes (r : OwnerReport source cmd) (bad : r.oidFailure = some code) :
    ¬ Nonempty (ObjectOwnerContract.Certificate snapshot cmd) :=
  ObjectOwnerContract.excludesIdentifier (r.inspected.trans bad)

private def typeRef : RoutineTargetType → Json
  | .columnType setOf path => Json.mkObj [("column",toJson path),("setOf",toJson setOf)]
  | .named t | .modified t .. =>
    let base := t.lookupType.name.scalarBase
    let path := match base with
      | .named schema id => schema.toList ++ [id]
      | _ => [SelectContract.typeNameLabel base]
    Json.mkObj [("base",toJson path),("array",toJson t.lookupType.name.isArray),("setOf",toJson t.setOf)]

private def path (r : OpMemberRef) := r.schema.toList ++ [r.name]
private def targetOf (catalog : String) (names : List Name) (fields : List (String × Json) := []) :=
  Json.mkObj <| [("catalog",toJson catalog),("path",toJson names)] ++ fields

private def routine (k : LabelRoutineKind) (names : List Name) (arity : Option Nat) :=
  targetOf "pg_proc" names [("routineKind",toJson k.sql),("arity",toJson arity)]

private def groupRef (cls : Bool) (r : OpMemberRef) (method : Name) :=
  targetOf (if cls then "pg_opclass" else "pg_opfamily") (path r) [("method",toJson method)]

def reference : ObjectReference → Json
  | .named k ns => targetOf (SecurityLabelContract.catalogOf k) ns
  | .routine k names args ordered =>
    routine k names (args.map fun xs => xs.length + (ordered.getD []).length)
  | .writtenRoutine k names args ordered =>
    routine k names (args.map fun xs => xs.length + (ordered.getD []).length)
  | .typeName dom ty => targetOf "pg_type" [] [("domain",toJson dom),("type",typeRef ty)]
  | .writtenOperator id => targetOf "pg_operator" id.path
  | .operator id => targetOf "pg_operator" (path id.ref)
  | .shortOperator r _ => targetOf "pg_operator" (path r)
  | .operatorGroup cls r method => groupRef cls r method
  | .attached k ns name =>
    let cat := match k with
      | .trigger => "pg_trigger" | .rule => "pg_rewrite" | .policy => "pg_policy"
    targetOf cat [name] [("parent",toJson ns)]
  | .constraint dom ns name => targetOf "pg_constraint" [name] [("parent",toJson ns),("domain",toJson dom)]
  | .largeObject token => targetOf "pg_largeobject" [token]
  | .cast a b => targetOf "pg_cast" [] [("source",typeRef a),("destination",typeRef b)]
  | .transform t lang => targetOf "pg_transform" [] [("type",typeRef t),("language",toJson lang)]

private def ownerTarget : OwnerTarget → Json
  | .named k ns => targetOf (SecurityLabelContract.catalogOf k) ns
  | .typeName dom ns => targetOf "pg_type" ns [("domain",toJson dom)]
  | .routine k ident => routine k (ident.schema.toList ++ [ident.name]) (ident.arguments.map List.length)
  | .aggregate ident => routine .aggregate (path ident.ref)
      (some (ident.direct.length + (ident.ordered.getD []).length))
  | .operator id => targetOf "pg_operator" (path id.ref)
  | .operatorGroup cls r method => groupRef cls r method
  | .largeObject id => targetOf "pg_largeobject" [toString id]
  | .writtenLargeObject token => targetOf "pg_largeobject" [token]

def recipient : SchemaRole → Json
  | .named name => Json.mkObj [("name",toJson name)]
  | .currentRole => toJson "CURRENT_ROLE"
  | .currentUser => toJson "CURRENT_USER"
  | .sessionUser => toJson "SESSION_USER"
  | .publicRole => toJson "PUBLIC"

private def report (kind field inventory : String) (failed : Bool) (fields : List (String × Json)) : Json :=
  Json.mkObj <| [("kind",toJson kind),("stage",toJson "catalog-check"),
    ("obligations",toJson [Json.mkObj [("field",toJson field),("type",toJson inventory)]]),
    ("conditions",toJson conditions),("status",toJson (if failed then "invalid" else "unsupported")),
    ("resolution",toJson (if failed then "object-refutation" else "registration"))] ++ fields

def AddressReport.json (r : AddressReport source cmd) : Json :=
  let action := match cmd with
    | .comment .. => [("operation",toJson "comment")]
    | .extensionMember ext add _ =>
      [("operation",toJson (if add then "add" else "drop")),("extension",toJson ext)]
  report "object-address-prerequisites" "catalogObjects" "CatalogObjectContract.State" r.invalid
    (("target",reference (CatalogObjectContract.target cmd)) :: action)

def OwnerReport.json (r : OwnerReport source cmd) : Json :=
  report "object-owner-prerequisites" "objectOwners" "ObjectOwnerContract.State" r.oidFailure.isSome
    [("target",ownerTarget cmd.target),("recipient",recipient cmd.recipient)]

end SQLean.ObjectPrerequisites
