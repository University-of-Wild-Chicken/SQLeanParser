import SQLean.MaterializationContract.Spec
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Lean.Data.Json

namespace SQLean.MaterializationContract
open Lean (Json toJson)
open Advanced
deriving instance Lean.FromJson, Lean.ToJson for ViewContract.ViewName
deriving instance Lean.FromJson, Lean.ToJson for Index

private structure Field where
  name : Name
  type : String
  nullable : Bool
  collation : Option String
  deriving Lean.FromJson, Lean.ToJson

private structure Stored where
  id : Id
  owner : Name
  readers : List Name
  columns : List Field
  rows : List Row
  definition : Option String
  aliases : List Name
  populated : Bool
  indexes : List Index
  deriving Lean.FromJson, Lean.ToJson

private structure Wire where
  actor : Name
  superuser : Bool
  ownedRoles : List Name
  schemas : List Name
  usableSchemas : List Name
  createSchemas : List Name
  creationSchema : Option Name
  searchPath : List Name
  closedNames : List Name
  otherRelations : List Id
  types : List Id
  stores : List Stored
  deriving Lean.FromJson, Lean.ToJson

private def field (f : Field) : Except String StoredColumn := do
  let t ← (Advanced.parseDataType f.type).mapError toString
  let col ← f.collation.mapM fun label => match label with
    | "C" => pure CollationId.c | "default" => pure .databaseDefault | "POSIX" => pure .posix
    | _ => if label.startsWith "custom:" then pure (.custom ((label.drop 7).toString)) else throw "Unknown collation id"
  return ⟨f.name,t,f.nullable,col⟩

private def store (r : Stored) : Except String Store := do
  return ⟨r.id,r.owner,r.readers,← r.columns.mapM field,r.rows,← r.definition.mapM
    (fun src => (Advanced.parseQuery src).mapError toString),r.aliases,r.populated,r.indexes⟩

def decode (source : String) : Except String (Option State) := do
  let doc ← Json.parse source
  let .ok obj := doc.getObjVal? "materializationState" | return none
  let w : Wire ← Lean.fromJson? obj
  unless toJson w == obj do throw "Missing or unmodeled materialization state fields"
  return some ⟨w.actor,w.superuser,w.ownedRoles,w.schemas,w.usableSchemas,w.createSchemas,w.creationSchema,w.searchPath,
    w.closedNames,w.otherRelations,w.types,← w.stores.mapM store⟩

def encode (s : State) : Json := Id.run do
  let field := fun (c : StoredColumn) => Field.mk c.name c.type.toSql c.nullable (c.collation.map CollationId.label)
  let store := fun (r : Store) => Stored.mk r.id r.owner r.readers (r.columns.map field) r.rows
    (r.definition.map (fun q => q.toSql true)) r.aliases r.populated r.indexes
  return toJson (Wire.mk s.actor s.superuser s.ownedRoles s.schemas s.usableSchemas s.createSchemas s.creationSchema
    s.searchPath s.closedNames s.otherRelations s.types (s.stores.map store))
end SQLean.MaterializationContract
