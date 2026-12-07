import SQLean.NominalContract.Checker
import Lean
import SQLean.PostgresGrammar.TypedModes.AstJson
import SQLean.PostgresGrammar.TypedModes.Parser
import SQLean.PostgresGrammar.TypedModes.Checker
import SQLean.AdvancedPretty
import SQLean.SchemaJson

namespace SQLean.PostgresGrammar.TypedModes
open Advanced SelectContract Lean

deriving instance ToJson for CollationId, CatalogAtom, ScalarType, ExactType, OutputColumn, Denotation

private def quote (name : String) := "\"" ++ name.replace "\"" "\"\"" ++ "\""

private def expressionSql (q : Advanced.Query) : String :=
  ((q.toSql true).dropPrefix "SELECT ").trimAsciiEnd.toString

def Fragment.canonical : {m : RawParseMode} → Fragment m → String
  | _,.typeName t => signatureTypeSql t
  | _,.expression q => expressionSql q
  | _,.assignment _ cmd =>
    let target := match cmd.target with | .variable n => quote n | .parameter n => "$" ++ toString n
    let path := String.join (cmd.indirection.map fun step => match step with
      | .field n => "." ++ quote n | .star => ".*" | .subscripts xs => String.join (xs.map (subscriptSql true)))
    target ++ path ++ (if cmd.colonEquals then " := " else " = ") ++ expressionSql cmd.value

private def fragmentJson : {m : RawParseMode} → Fragment m → Json
  | _,.typeName t => Json.mkObj [("node","TypeName"),("ast",toJson t)]
  | _,.expression q => Json.mkObj [("node","SelectStmt"),("ast",toJson q)]
  | _,.assignment m a =>
    let root := match a.target with
      | .variable n => Json.mkObj [("variable",toJson n)]
      | .parameter i => Json.mkObj [("parameter",toJson i)]
    Json.mkObj [("node","PLAssignStmt"),("nnames",toJson m.nameCount),("target",root),
      ("operator",toJson (if a.colonEquals then ":=" else "=")),("indirection",toJson a.indirection),("expression",Json.mkObj [("node","SelectStmt"),("ast",toJson a.value)])]

private def decodeVar (j : Json) : Except String Variable := do
  let names ← (j.getObjVal? "name").bind (fromJson? (α := List String))
  let sql ← (j.getObjVal? "type").bind Json.getStr?
  let t ← (Advanced.parseDataType sql).mapError toString
  let pos ← (← j.getObj?).get? "position" |>.mapM (fromJson? (α := Nat))
  let writable ← (← j.getObj?).get? "writable" |>.mapM (fromJson? (α := Bool))
  let fs ← (← j.getObj?).get? "fields" |>.mapM Json.getArr?
  let fields ← (fs.getD #[]).toList.mapM fun f => do
    let path ← (f.getObjVal? "name").bind (fromJson? (α := List String))
    let str ← (f.getObjVal? "type").bind Json.getStr?
    return (path,← (Advanced.parseDataType str).mapError toString)
  return ⟨names,pos,t,writable.getD true,fields⟩

def decodeContext (source : Option String) (ps : SelectContract.ParameterEnv) : Except String Context := do
  let some raw := source | return {parameters := ps}
  let catalog ← Advanced.decodeCatalogJson raw
  let j ← Json.parse raw
  let variables ← ((← j.getObj?).get? "rawModeVariables").mapM fun v => do
    (← v.getArr?).toList.mapM decodeVar
  let types ← NominalContract.decode? raw
  if let some t := types then
    unless NominalContract.WellFormed t do throw "inconsistent raw type catalog"
  return ⟨some catalog,variables,ps,types⟩

private def staticResult (ctx : Context) (v : Fragment m) (fuel : Nat) : Json :=
  match check Profile.basicV37 ctx fuel v with
  | .ok c => Json.mkObj [("status","valid"),("evidence","declarative-derivation"),("result",toJson c.value)]
  | .error f =>
    let (status,d) := match f with
      | .invalid d => ("invalid",d) | .unsupported d => ("unsupported",d) | .inconclusive d => ("inconclusive",d)
    Json.mkObj ([("status",toJson status),("code",toJson d.code),("reason",toJson d.message)] ++
      (if (constantRefutation? Profile.basicV37 ctx v).isSome then [("evidence",toJson "no-valid-output")] else []))

def report (mode : RawParseMode) (source : String) (ctx : Context := {}) (fuel : Nat := 1000000) : Json × UInt32 :=
  let common : List (String × Json) := [("profile","postgresql-16.15-typed-modes-v0.1"),("mode",toJson mode.label)]
  match parse mode source fuel with
  | .ok checked => (Json.mkObj (common ++ [("status",toJson "typed"),("node",fragmentJson checked.value),
      ("source",toJson checked.grammar.render),("canonical",toJson checked.value.canonical),("static",staticResult ctx checked.value (min fuel 1024))]),0)
  | .error (.action code) => (Json.mkObj (common ++ [("status",toJson "action-rejected"),("sqlstate",toJson code)]),1)
  | .error (.semantic reason) => (Json.mkObj (common ++ [("status",toJson "typed-unavailable"),("reason",toJson reason)]),3)
  | .error (.grammar f) =>
    let exhausted := match f with | .grammatical .inconclusive => true | _ => false
    (Json.mkObj (common ++ [("status",toJson (if exhausted then "inconclusive" else "grammar-rejected")),
      ("reason",toJson (reprStr f))]),if exhausted then 4 else 1)

end SQLean.PostgresGrammar.TypedModes
