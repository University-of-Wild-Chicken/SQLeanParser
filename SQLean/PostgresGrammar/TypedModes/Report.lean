import SQLean.PostgresGrammar.TypedModes.EmptyExpression
import SQLean.PostgresGrammar.TypedModes.SuppliedTypes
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
  let fresh ← ((← j.getObj?).get? "rawModeInitialTypes").mapM Json.getBool?
  let initial := fresh.getD false
  if initial && (!catalog.isEmpty || types.isSome) then
    throw "rawModeInitialTypes needs empty tables and no supplied type catalog"
  let schemas ← ((← j.getObj?).get? "rawModeTypeNamespaces").mapM (fromJson? (α := List String))
  if let some names := schemas then
    let some t := types | throw "rawModeTypeNamespaces requires a typeCatalog"
    unless SuppliedTypes.consistent t (some names) do throw "inconsistent raw type namespaces"
  return ⟨some catalog,variables,ps,types,initial,schemas⟩

private def initialType? (ctx : Context) : {m : RawParseMode} → Fragment m → Option Json
  | _,.typeName t => do
    guard (ctx.initialTypes && ctx.typeCatalog.isNone && ctx.catalog.any List.isEmpty)
    let cert ← Initial.decide? t
    let profile := ("profile",toJson "sqlean-pg16-initial-typename-v0.1")
    match cert.val with
    | .rejected state =>
      return Json.mkObj [profile,("status","invalid"),("code",toJson ("postgresql." ++ state)),
        ("evidence","type-lookup-refutation"),("reason","Type lookup or modifier input failed")]
    | .found oid many =>
      return Json.mkObj [profile,("status","valid"),("evidence","declarative-derivation"),
        ("result",Json.mkObj [("typeOid",toJson oid),("typeModifier",toJson (-1 : Int)),("setOf",toJson many)])]
  | _,_ => none

private def suppliedType? (ctx : Context) : {m : RawParseMode} → Fragment m → Option Json
  | _,.typeName t => do
    let cert ← SuppliedTypes.decide? ctx t
    let header : List (String × Json) := [("profile",toJson "sqlean-pg16-supplied-typename-v0.1")]
    let facts := if SuppliedTypes.formation t then header else
      header ++ [("externalConditions",toJson [
        "The effective type search path, database and supplied closed namespaces are complete. The stock pg_catalog includes the PostgreSQL 16.15 type inventory. Other types include generated array names and unmodeled row types when relevant.",
        "Any supplied rawModeTypeNamespaces lists every visible namespace. This lookup assumes USAGE and no temporary shadowing."])]
    let found := fun fields => Json.mkObj (facts ++ [("status",toJson "valid"),("evidence",toJson "declarative-derivation"),
      ("result",Json.mkObj fields)])
    match cert.val with
    | .rejected state =>
      return Json.mkObj (facts ++ [("status",toJson "invalid"),("code",toJson ("postgresql." ++ state)),
        ("evidence",toJson "type-lookup-refutation"),("reason",toJson "Invalid type reference or modifier")])
    | .stock oid many =>
      return found [("typeOid",toJson oid),("typeModifier",toJson (-1 : Int)),("setOf",toJson many)]
    | .enumType id array many =>
      return found [("enumSchema",toJson id.schema),("enumName",toJson id.name),
        ("array",toJson array),("typeModifier",toJson (-1 : Int)),("setOf",toJson many)]
  | _,_ => none

private def emptyExpression? (ctx : Context) (earlier : Option String) : {m : RawParseMode} → Fragment m → Option Json
  | _,.expression q => do
    let cert ← EmptyExpression.decide? ctx q
    let profile := ("profile",toJson EmptyExpression.profile)
    let assumptions := ("externalConditions",toJson [
      "PostgreSQL 16.15 with stock types, functions, operators and search path, no user objects, SQL inputs or PL variables.",
      "Parse analysis only. A successful description does not ensure evaluation succeeds."])
    match cert.outcome with
    | .rejected i =>
      -- The general Boolean operand checker can report the same mismatch
      -- first. Preserve the separate empty-namespace predicate refutation.
      guard (if earlier == some "postgresql.42804" then i == .predicate
             else earlier != some ("postgresql." ++ i.info.1))
      guard (earlier != some "column_binding" || i != .noColumn)
      return Json.mkObj [profile,assumptions,("status","invalid"),("code",toJson ("postgresql." ++ i.info.1)),
        ("evidence","analysis-refutation"),("reason",toJson i.info.2)]
    | .projected out =>
      guard earlier.isNone
      return Json.mkObj [profile,assumptions,("status","valid"),("evidence","declarative-derivation"),
        ("result",toJson (Denotation.expression out))]
  | _,_ => none

private def staticResult (ctx : Context) (v : Fragment m) (fuel : Nat) : Json :=
  match check Profile.basicV37 ctx fuel v with
  | .ok c => Json.mkObj [("status","valid"),("evidence","declarative-derivation"),("result",toJson c.value)]
  | .error f =>
    let (status,d) := match f with
      | .invalid d => ("invalid",d) | .unsupported d => ("unsupported",d) | .inconclusive d => ("inconclusive",d)
    let answer := Json.mkObj ([("status",toJson status),("code",toJson d.code),("reason",toJson d.message)] ++
      (if (constantRefutation? Profile.basicV37 ctx v).isSome then [("evidence",toJson "no-valid-output")] else []))
    if status == "unsupported" then ((initialType? ctx v) <|> (suppliedType? ctx v) <|> (emptyExpression? ctx none v)).getD answer
    else if status == "invalid" && ctx.typeCatalog.isSome && (v matches .typeName _) then
      (suppliedType? ctx v).getD answer
    else if status == "invalid" && ["postgresql.42601","postgresql.42804","postgresql.42883","regex_signature","operator_signature","column_binding","duplicate_join_key"].contains d.code then
      (emptyExpression? ctx (some d.code) v).getD answer
    else answer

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
