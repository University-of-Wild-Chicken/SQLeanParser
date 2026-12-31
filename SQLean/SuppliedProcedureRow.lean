import SQLean.SuppliedView
import SQLean.RoutineContract.SQLRowConstructor

/-! A SQL procedure with one named INOUT row returns a record with one
composite attribute. Its final ROW expression must coerce to that attribute
as a whole, even though CALL exposes only the outer record descriptor. -/
namespace SQLean.SuppliedProcedureRow
open Advanced SelectContract RoutineContract
open Lean (Json toJson)

def conditions := [
  "The complete supplied public tables determine the row types and live field order. PostgreSQL 16.15 has stock pg_catalog before public, stock casts and no competing routines, types or temporary objects.",
  "The role may create this fresh procedure and use its language and types. The stock SQL validator runs with check_function_bodies enabled.",
  "CALL supplies a value of the declared composite type or NULL. The descriptor describes the registered procedure. Actual call resolution, privileges, data conversion and execution remain external."]

private def ordinary (schema : String) (tables : Catalog) (r : Routine) : Bool :=
  SuppliedAbsentCall.definitionInput schema &&
  (Advanced.decodeCatalogJson schema).toOption == some tables &&
  SuppliedView.ordinary tables && ViewContract.inventoryValid tables [] &&
  r.result == .procedure && r.schema.all (· == "public") && !r.replace &&
  r.properties.isEmpty && r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty

private def header (tables : Catalog) (r : Routine) : Bool :=
  headerSupportedWith r (fun a => a.mode == .inout &&
    (CompositeArguments.resolveRow? false (ViewContract.queryCatalog tables) {a with mode := .input}).isSome)

/-- Forgetting the argument for this internal result check leaves no
parameter or column that the constructor checker can bind. Consequently
only its closed literal cases can succeed. The procedure header and its
INOUT argument are checked separately against the same row identity. -/
private def projection (r : Routine) (ty : DataType) : Routine :=
  {r with arguments := [], result := .scalar ty}

structure Certificate (schema : String) (tables : Catalog) (r : Routine) where
  context : ordinary schema tables r = true
  signature : header tables r = true
  argument : Name
  declared : DataType
  single : r.arguments = [⟨some argument,declared,.inout⟩]
  body : SQLRowConstructor.Certificate (ViewContract.queryCatalog tables) (projection r declared)
  input : CompositeArguments.resolveRow? false (ViewContract.queryCatalog tables)
    ⟨some argument,declared,.input⟩ = some body.row
  publicRow : body.row.identity.schema = some "public"

def check? (schema : String) (tables : Catalog) (r : Routine) : Option (Certificate schema tables r) := do
  match single : r.arguments with
  | [⟨some arg,ty,.inout⟩] =>
    if ok : ordinary schema tables r = true ∧ header tables r = true then
      let cat := ViewContract.queryCatalog tables
      let body ← SQLRowConstructor.check? cat (projection r ty)
      if same : CompositeArguments.resolveRow? false cat ⟨some arg,ty,.input⟩ = some body.row ∧
          body.row.identity.schema = some "public" then
        return ⟨ok.1,ok.2,arg,ty,single,body,same.1,same.2⟩
    none
  | _ => none

variable {schema : String} {tables : Catalog} {r : Routine}

def Certificate.issue (c : Certificate schema tables r) : Option SelectContract.Diagnostic :=
  c.body.issue.map fun (_,problem) => ⟨"postgresql.42846",problem.message⟩

theorem Certificate.accepts (c : Certificate schema tables r) :
    c.issue = none ↔ SQLRowConstructor.Fits c.body.plan.mode c.body.sources
      (c.body.row.columns.map (·.type.base)) := by
  simp only [issue, Option.map_eq_none_iff, SQLRowConstructor.Certificate.issue,
    SQLRowConstructor.failure_none_iff]

def Certificate.output (c : Certificate schema tables r) : SystemAttributeContract.Field :=
  .composite "public" c.body.row.identity.name c.argument true

def Certificate.report (c : Certificate schema tables r) (render : ScalarType → String) :
    List (String × Json) :=
  let name := c.body.row.identity.name
  let identity := Json.mkObj [("schema",toJson "public"),("name",toJson name),("array",toJson false)]
  let decl := Json.mkObj [("schema",toJson "public"),("name",toJson r.name),("mode",toJson "inout"),
    ("argument",toJson c.argument),("typeIdentity",identity),("result",toJson "record")]
  let fields := [("procedureSignature",decl),("rowConstructor",c.body.report render)]
  if c.issue.isSome then fields else
    let ty := "\"public\".\"" ++ name.replace "\"" "\"\"" ++ "\""
    let col := Json.mkObj [("name",toJson c.argument),("type",toJson ty),("nullable",toJson true),
      ("typeIdentity",identity)]
    ("routineOutputColumns",toJson [col]) :: fields

structure Checked (schema source : String) where
  grammar : PostgresGrammar.Parsed source
  actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none
  routine : Routine
  parsed : Advanced.parse source = .ok (.routine routine)
  tables : Catalog
  proof : Certificate schema tables routine

def parsePostgreSQL? (schema source : String) : Option (Checked schema source) := do
  let grammar ← (PostgresGrammar.parse source 1000000).toOption
  if actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none then
    match parsed : Advanced.parse source with
    | .ok (.routine r) =>
      let tables ← (Advanced.decodeCatalogJson schema).toOption
      return ⟨grammar,actions,r,parsed,tables,← check? schema tables r⟩
    | _ => none
  else none

end SQLean.SuppliedProcedureRow
