import SQLean.SchemaJson
import SQLean.SelectContract.Profile

namespace SQLean.SelectContract
open Advanced

private def sqlType (value : Lean.Json) : Except String DataType := do
  (Advanced.parseDataType (← value.getStr?)).mapError toString

private def functionField (value : Lean.Json) : Except String FunctionResultColumn := do
  let name ← (← value.getObjVal? "name").getStr?
  let type ← sqlType (← value.getObjVal? "type")
  let collation ← match (value.getObjVal? "collation").toOption with
    | none => pure none
    | some path => some <$> (← path.getArr?).toList.mapM Lean.Json.getStr?
  return ⟨name,⟨type,false,false,[]⟩,collation⟩

private def functionEntry (v : Lean.Json) : Except String EffectiveTableFunction := do
  let schema ← (← v.getObjVal? "schema").getStr?
  let name ← (← v.getObjVal? "name").getStr?
  let exposeUnqualified ← match (v.getObjVal? "exposeUnqualified").toOption with
    | none => pure false | some b => b.getBool?
  let inputs ← (← (← v.getObjVal? "inputs").getArr?).toList.mapM sqlType
  let result ← v.getObjVal? "result"
  let kind ← (← result.getObjVal? "kind").getStr?
  let shape ← match kind with
    | "record" => pure TableFunctionResult.record
    | "scalar" => do
      let name ← ((result.getObjVal? "outName").toOption).mapM Lean.Json.getStr?
      pure (.scalar (← sqlType (← result.getObjVal? "type")) name)
    | "composite" => do
      let columns ← (← (← result.getObjVal? "columns").getArr?).toList.mapM functionField
      pure (.composite columns)
    | _ => throw s!"unrecognized table function result kind '{kind}'"
  return ⟨schema,name,exposeUnqualified,inputs,shape⟩

/-- Optional catalog snapshots describe effective exact positional function
signatures, as seen by this session. Missing entries leave unknown calls open. -/
def decodeProfileJson (source : String) : Except String Profile := do
  let collations ← Advanced.decodeCollationEnvJson source
  let json ← Lean.Json.parse source
  let tableFunctions ← match (json.getObjVal? "tableFunctions").toOption with
    | none => pure [] | some arr => (← arr.getArr?).toList.mapM functionEntry
  return {collations,tableFunctions}

end SQLean.SelectContract
