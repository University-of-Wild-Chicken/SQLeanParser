import SQLean.ViewDefinitionContract.Spec
import SQLean.AdvancedParser
import Lean.Data.Json

namespace SQLean.ViewDefinitionContract
open Lean (Json toJson fromJson?)
open Advanced SelectContract

private structure Field where
  name : Name
  type : String
  collation : Option String
  deriving Lean.FromJson, Lean.ToJson

private structure Prior where
  schema : Name
  name : Name
  owned : Bool
  columns : List Field
  deriving Lean.FromJson, Lean.ToJson

private structure Wire where
  temporarySchema : Name
  canCreateTemporary : Bool
  views : List Prior
  deriving Lean.FromJson, Lean.ToJson

private def column (c : Field) : Except String OutputColumn := do
  let t ← (Advanced.parseDataType c.type).mapError toString
  let some base := concreteType t | throw "Unsupported stored view attribute type"
  let col ← c.collation.mapM fun v => match v with
    | "C" => pure CollationId.c | "POSIX" => pure .posix | "default" => pure .databaseDefault
    | _ => if v.startsWith "custom:" then pure (.custom ((v.drop 7).toString)) else throw "Unknown stored view collation"
  return ⟨c.name,⟨base,true⟩,col⟩

def decode (source : String) : Except String (Option State) := do
  let some j := (← (← Json.parse source).getObj?).get? "viewDefinitions" | return none
  let w : Wire ← fromJson? j
  unless toJson w == j do throw "Unexpected viewDefinitions fields"
  let entries ← w.views.mapM fun v => return (⟨v.schema,v.name,v.owned,← v.columns.mapM column⟩ : Entry)
  let doc ← Json.parse source
  let db ← ((← doc.getObj?).get? "currentDatabase").mapM Json.getStr?
  return some ⟨w.temporarySchema,w.canCreateTemporary,entries,db⟩
end SQLean.ViewDefinitionContract
