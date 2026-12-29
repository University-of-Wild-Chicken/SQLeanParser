import SQLean.DestinationPrerequisites
import SQLean.PreparedMaterialization.Checker
import SQLean.MaterializationContract.Json
import SQLean.IndexContract.Lookup

/-! A conditional registry for CREATE TABLE AS EXECUTE. Construct the
prepared SELECT and validate it before binding actual parameters. The
effect is computed by the existing materialization transition. -/
namespace SQLean.PreparedMaterialization.Projection
open Advanced SelectContract
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15, database postgres with sqlean_test as superuser. Destination schemas exist, the target is free and the current temporary namespace is represented by pg_temp_1. Stock heap and tablespaces only.",
  "The displayed SELECT is the session's prepared definition. Its integer and text parameters project one row. No other objects, hooks, search-path changes or concurrent operations affect this command. Observe temporary relations before commit."]

private def type? : Advanced.Expr → Option DataType
  | .literal (.int n) => if n ≥ 0 && n ≤ 2147483647 then some ⟨.int,[]⟩ else none
  | .literal (.text _) => some ⟨.text,[]⟩
  | _ => none

def prepare (c : ExecuteInto) : Option PreparedQuery := do
  guard (c.args.length ≤ 16)
  let args ← c.args.mapM type?
  let values := if args.isEmpty then [Advanced.Expr.literal (.int 1)] else
    (List.range args.length).map fun i => Advanced.Expr.parameter (.numbered (i+1))
  let items := values.zipIdx.map fun (value,i) =>
    Advanced.SelectItem.expression value (some ("c" ++ toString (i+1)))
  return {name := c.prepared,types := args,body := .query {body := .select {items}}}

private def destination (c : ExecuteInto) : State :=
  let schemas := (["public","pg_catalog","pg_temp_1"] ++ c.target.schema.toList).eraseDups
  {actor := "sqlean_test",superuser := true,ownedRoles := [],schemas,
   usableSchemas := schemas,createSchemas := ["public","pg_temp_1"] ++ c.target.schema.toList,
   creationSchema := some "public",searchPath := ["pg_temp_1","pg_catalog","public"],
   closedNames := [c.target.name],otherRelations := [],types := [],stores := []}

private def site : Site :=
  ⟨"postgres",[],some "pg_temp_1",true,1663,1663,1663,
    [⟨"pg_default",1663,true⟩,⟨"pg_global",1664,true⟩],[("heap",true)],"heap",none⟩

structure Prepared (c : ExecuteInto) where
  definition : PreparedQuery
  recognized : prepare c = some definition
  registration : PreparedContract.Certificate .basicV37 (MaterializationContract.catalog (destination c))
    [] (.prepare definition)

structure Report where
  issue : Option String
  json : Json
  unchanged : Bool

private def report {c} (w : Prepared c) (m : QueryMaterialization.Mode) (issue : Option String)
    (after : Option State) (placement : Option Placement) : Report :=
  let params := w.definition.types.map fun t => if t.name == .int then "int4" else "text"
  let projection := "SELECT " ++ if params.isEmpty then "1 AS c1" else
    String.intercalate ", " ((List.range params.length).map fun i =>
      "$" ++ toString (i+1) ++ " AS c" ++ toString (i+1))
  ⟨issue,Json.mkObj [("prepared",toJson w.definition.name),("parameters",toJson params),
    ("projection",toJson projection),
    ("run",toJson (m != .plan)),("sqlstate",toJson issue),("site",toJson site),
    ("before",MaterializationContract.encode (destination c)),
    ("after",toJson (after.map MaterializationContract.encode)),("placement",toJson placement)],after.isNone⟩

private def observe (c : ExecuteInto) (m : QueryMaterialization.Mode) : Option Report := do
  guard (c.target.schema.all (fun n => !n.startsWith "pg_" && n != "information_schema" &&
      DDLContract.exactName n) && c.target.database.isNone && c.accessMethod.isNone &&
    c.storage.isEmpty && c.onCommit.isNone && !c.withoutOids && c.aliases.all DDLContract.userColumn)
  match h : prepare c with
  | none => none
  | some d =>
    let cert ← (PreparedContract.check .basicV37 (MaterializationContract.catalog (destination c))
      [] (.prepare d) 1024).toOption
    let w : Prepared c := ⟨d,h,cert⟩
    match check .basicV37 (some (destination c)) (some site) cert.after c (m != .plan) 1024 (m != .create) with
    | .ok result => return report w m none result.after result.physical
    | .error (.invalid reason) =>
      guard (reason.code.startsWith "postgresql.")
      return report w m (some (reason.code.dropPrefix "postgresql.").toString) none none
    | _ => none

def check? (source : String) (stmt : Advanced.Statement) : Option Report := do
  guard (IndexContract.Lookup.compact source)
  let .ok obj := Json.parse source >>= Json.getObj? | none
  guard (obj.get? "tables" == some (.arr #[]))
  let some ⟨.execute c,m⟩ := DestinationPrerequisites.identify? stmt | none
  observe c m

end SQLean.PreparedMaterialization.Projection
