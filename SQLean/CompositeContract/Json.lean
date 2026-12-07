import SQLean.CompositeContract.Spec
import Lean.Data.Json

namespace SQLean.CompositeContract
open Lean

deriving instance FromJson, ToJson for FieldKind, Field, Entry

def decode (source : String) : Except String (Option Registry) := do
  let some j := (← (← Json.parse source).getObj?).get? "compositeTypes" | return none
  let rs ← fromJson? (α := Registry) j
  unless toJson rs == j && wellFormed rs do throw "Malformed compositeTypes registry"
  return some rs

end SQLean.CompositeContract
