import Lean.Data.Json.Parser

namespace SQLean.TruncateContract

private def fieldsKnown (obj : Lean.Json) (known : List String) : Except String Unit := do
  for (field, _) in (← obj.getObj?).toList do
    unless known.contains field do throw s!"Unmodeled TRUNCATE catalog metadata '{field}'"

/-- The shared catalog decoder accepts extra application metadata. A foreign
key, partition, relation kind or inheritance field must not disappear while
projecting an input snapshot into this closed standalone-table profile. -/
def checkSnapshotFields (source : String) : Except String Unit := do
  let doc ← Lean.Json.parse source
  fieldsKnown doc ["tables", "collations", "rawModeVariables"]
  if let .ok variables := doc.getObjVal? "rawModeVariables" then
    unless variables == Lean.Json.arr #[] do
      throw "TRUNCATE requires an empty raw variable environment"
  for table in ← (← doc.getObjVal? "tables").getArr? do
    fieldsKnown table ["name", "schema", "exposeUnqualified", "columns", "uniqueKeys", "primaryKey",
      "namedKeys", "columnCollations"]
    for col in ← (← table.getObjVal? "columns").getArr? do
      fieldsKnown col ["name", "type", "modifiers", "nullable", "default"]

end SQLean.TruncateContract
