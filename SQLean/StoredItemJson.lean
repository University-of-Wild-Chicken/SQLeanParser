import SQLean.StoredItems
import SQLean.StoredTransform
import SQLean.DefinitionPrerequisiteJson

namespace SQLean.StoredItems
open Advanced
open Lean (Json toJson)

deriving instance Lean.FromJson, Lean.ToJson for StoredTransform.Names

def decodeNames (source : String) : Except String (Option StoredTransform.Names) := do
  let some j := (← (← Json.parse source).getObj?).get? "storedNames" | return none
  let s : StoredTransform.Names ← Lean.fromJson? j
  unless toJson s == j do throw "Unexpected or missing storedNames fields"
  return some s

def StaticShape.Defect.code : StaticShape.Defect → String
  | .contextKey => "stored.immutability"
  | .includeExpression => "stored.include_expression"
  | .storageOption => "stored.storage_option"
  | .dimensions => "stored.dimensions"

def StaticShape.Defect.message : StaticShape.Defect → String
  | .contextKey => "SQL value functions cannot supply immutable index keys."
  | .includeExpression => "INCLUDE only permits unadorned column names."
  | .storageOption => "These btree storage parameters are invalid."
  | .dimensions => "The unconditional statistics definition has invalid dimensions or kinds."

inductive Judgment (i : DefinitionPrerequisites.Input) (stmt : Advanced.Statement) where
  | missing (s : TableNamespace.State) (supplied : i.data = .tables s) (proof : Absent s stmt)
  | misplaced (proof : Refuted (fields stmt))
  | impossible (defect : StaticShape.Defect) (proof : StaticShape.defect stmt = some defect)
  | pending

structure Certificate (source : String) (stmt : Advanced.Statement) where
  inventory : DefinitionPrerequisites.Input
  decoded : DefinitionPrerequisites.decode source = some inventory
  coherent : inventory.coherent = true
  conclusion : Judgment inventory stmt

def check? (source : String) (stmt : Advanced.Statement) : Option (Certificate source stmt) := do
  match decoded : DefinitionPrerequisites.decode source with
  | none => none
  | some data =>
    if legal : data.coherent then
      match h : data.data with
      | .types _ => return ← none
      | .tables s =>
        if let some proof := absent? s stmt then
          return ⟨data,decoded,legal,.missing s h proof⟩
      | .unspecified => pure ()
      if let some bad := find (fields stmt) then
        return ⟨data,decoded,legal,.misplaced bad.down⟩
      match hd : StaticShape.defect stmt with
      | some reason => return ⟨data,decoded,legal,.impossible reason hd⟩
      | none => return ⟨data,decoded,legal,.pending⟩
    none

def conditions := [
  "PostgreSQL 16.15 on an unchanged catalog with ordinary standalone relations and standard transformation rules.",
  "A supplied storedNames inventory closes the listed spellings for relation, type, routine, collation and btree operator class lookup.",
  "A supplied tableNamespace closes relation names along the listed search path. Relation resolution can fail before expression analysis."]

def report (stmt : Advanced.Statement) (reason : Option String) : Json :=
  let denied := reason.isSome
  let index := stmt matches .indexDefinition _
  let needs := if index then
      [("indexState","IndexContract.State"),("indexLayout","IndexDefinitionContract.Layout")]
    else [("privilegeState","PrivilegeContract.State"),("statisticsState","StatisticsContract.State")]
  Json.mkObj [
    ("kind",toJson "stored-expression"),
    ("stage",toJson "catalog-check"),
    ("action",toJson (if index then "index" else "statistics")),
    ("status",toJson (if denied then "invalid" else "unsupported")),
    ("resolution",toJson (if denied then "catalog-independent-refutation" else "registration")),
    ("conditions",toJson conditions),
    ("obligations",toJson (needs.map fun (field,type) => Json.mkObj [("field",toJson field),("type",toJson type)])),
    ("markerExcludesTyping",toJson (reason == some "stored.default_marker"))]

end SQLean.StoredItems
