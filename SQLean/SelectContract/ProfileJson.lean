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
  return ⟨name,⟨type,false,false,[]⟩,collation,0⟩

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
  let closedTableFunctions ← match (json.getObjVal? "closedTableFunctions").toOption with
    | none => pure []
    | some arr => (← arr.getArr?).toList.mapM fun path => do
      let names ← (← path.getArr?).toList.mapM Lean.Json.getStr?
      unless (names.length == 1 || names.length == 2) &&
          names.all (fun n => !n.isEmpty && n.utf8ByteSize < 64 && !n.toList.contains '\u0000') do
        throw "Expected one or two table function name components"
      return names
  return {collations,tableFunctions,closedTableFunctions}

end SQLean.SelectContract
