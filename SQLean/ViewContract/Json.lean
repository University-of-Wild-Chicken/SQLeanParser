import SQLean.ViewContract.Spec
import Lean.Data.Json

namespace SQLean.ViewContract

def catalogJson (views : Catalog) : Lean.Json := Lean.toJson (views.map (fun v =>
  Lean.Json.mkObj [("schema", Lean.toJson v.schema), ("name", Lean.toJson v.name)]))

/-- Independent from the base-table decoder. Only view names belong in this inventory. -/
def decodeCatalog (source : String) : Except String Catalog := do
  let json ← Lean.Json.parse source
  let obj ← json.getObj?
  let some values := obj.get? "views" | return []
  (← values.getArr?).toList.mapM fun value => do
    let fields ← value.getObj?
    for (key, _) in fields.toList do
      unless ["schema", "name"].contains key do throw s!"unexpected view inventory field {key}"
    let name ← (← value.getObjVal? "name").getStr?
    let schema ← match fields.get? "schema" with
      | none => pure "public" | some s => s.getStr?
    return ⟨schema, name⟩

end SQLean.ViewContract
