import SQLean.PgCatalogContract.Inventory
import Lean.Data.Json
namespace SQLean.PgCatalogContract
open Lean

private def relationJson (r : Relation) : Json :=
  let cols := r.fields.map fun f => Json.mkObj [
    ("name",toJson f.name),("typeSchema",toJson "pg_catalog"),("type",toJson f.typname),
    ("oid",toJson f.oid),("typmod",toJson (-1 : Int)),("nullable",toJson f.nullable),
    ("collation",toJson (f.collation.map fun id => "pg_catalog." ++ id.label))]
  Json.mkObj [("name",toJson r.name),("kind",toJson r.kind),("columns",toJson cols)]

def inventory : Json := Json.mkObj [("schema",toJson "pg_catalog"),("serverMajor",toJson 16),
  ("relations",toJson (relations.map relationJson))]

def decode (source : String) : Except SelectContract.Failure Registry := do
  let err := SelectContract.Failure.unsupported ⟨"system_catalog_snapshot",
    "Supply all stock system relation fields, effective visibility, and an unshadowed pg_catalog function environment"⟩
  let doc ← (Json.parse source).mapError fun _ => err
  let data ← (doc.getObjVal? "postgresSystemCatalog").mapError fun _ => err
  unless (data.getObjVal? "inventory").toOption == some inventory do throw err
  unless (data.getObjVal? "builtinNamespace").toOption == some (toJson true) do throw err
  let exposed ← ((data.getObjVal? "visible") >>= fromJson? (α := List String)).mapError fun _ => err
  let visible := relations.filter fun r => exposed.contains r.name
  unless visible.map Relation.name == exposed do throw err
  return ⟨visible⟩

end SQLean.PgCatalogContract
