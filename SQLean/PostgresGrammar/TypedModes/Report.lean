import SQLean.PostgresGrammar.TypedModes.StandaloneTypes
import SQLean.PostgresGrammar.TypedModes.SystemTypes
import SQLean.ObjectOwnerContract.TypePath
import SQLean.PostgresGrammar.TypedModes.OwnerTypes
import SQLean.PostgresGrammar.TypedModes.BoundTypes
import SQLean.PostgresGrammar.TypedModes.TypeRequirements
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

private def decodeBinding (row : Json) : Except String TypeBinding := do
  for (key,_) in (← row.getObj?).toList do
    unless ["schema","name","kind","oid","arrayName","arrayOid"].contains key do
      throw s!"unknown rawModeTypeBindings field {key}"
  return ⟨← row.getObjValAs? String "schema", ← row.getObjValAs? String "name",
    ← row.getObjValAs? String "kind", ← row.getObjValAs? Nat "oid",
    ← row.getObjValAs? String "arrayName", ← row.getObjValAs? Nat "arrayOid"⟩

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
  let rows ← ((← j.getObj?).get? "rawModeTypeBindings").mapM fun v => do
    let some t := types | throw "rawModeTypeBindings requires a typeCatalog"
    let rows ← (← v.getArr?).toList.mapM decodeBinding
    unless BoundTypes.coherent t rows && catalog.isEmpty do
      throw "inconsistent rawModeTypeBindings"
    return rows
  return ⟨some catalog,variables,ps,types,initial,schemas,rows.getD []⟩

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

private def suppliedAnswer (facts : List (String × Json)) (outcome : SuppliedTypes.Result) :
    Json := Id.run do
    let found := fun fields => Json.mkObj (facts ++ [("status",toJson "valid"),("evidence",toJson "declarative-derivation"),
      ("result",Json.mkObj fields)])
    match outcome with
    | .rejected state =>
      return Json.mkObj (facts ++ [("status",toJson "invalid"),("code",toJson ("postgresql." ++ state)),
        ("evidence",toJson "type-lookup-refutation"),("reason",toJson "Invalid type reference or modifier")])
    | .stock oid many =>
      return found [("typeOid",toJson oid),("typeModifier",toJson (-1 : Int)),("setOf",toJson many)]
    | .enumType id array many =>
      return found [("enumSchema",toJson id.schema),("enumName",toJson id.name),
        ("array",toJson array),("typeModifier",toJson (-1 : Int)),("setOf",toJson many)]

private def suppliedType? (ctx : Context) : {m : RawParseMode} → Fragment m → Option Json
  | _,.typeName t => do
    let cert ← SuppliedTypes.decide? ctx t
    let header : List (String × Json) := [("profile",toJson "sqlean-pg16-supplied-typename-v0.1")]
    let facts := if SuppliedTypes.formation t then header else
      header ++ [("externalConditions",toJson [
        "The effective type search path, database and supplied closed namespaces are complete. The stock pg_catalog includes the PostgreSQL 16.15 type inventory. Other types include generated array names and unmodeled row types when relevant.",
        "Any supplied rawModeTypeNamespaces lists every visible namespace. This lookup assumes USAGE and no temporary shadowing."])]
    return suppliedAnswer facts cert.val
  | _,_ => none

private def boundType? (ctx : Context) : {m : RawParseMode} → Fragment m → Option Json
  | _,.typeName t => do
    let cert ← BoundTypes.decide? ctx t
    let facts := [("profile",toJson "sqlean-pg16-bound-typename-v0.1"),
      ("externalConditions",toJson [
        "Complete effective type search path and closed namespaces with USAGE and no temporary shadows.",
        "Each binding represents a defined pg_type row and its generated array, with no typmod input function."])]
    match cert.val with
    | .rejected code =>
      return Json.mkObj (facts ++ [("status",toJson "invalid"),("code",toJson ("postgresql." ++ code)),
        ("evidence","type-lookup-refutation"),("reason","Invalid array or type modifier")])
    | .found row array many =>
      let desc := Json.mkObj [("typeOid",toJson (if array then row.arrayOid else row.oid)),
        ("typeModifier",toJson (-1 : Int)),("setOf",toJson many),("schema",toJson row.schema),
        ("name",toJson (if array then row.arrayName else row.name))]
      return Json.mkObj (facts ++ [("status",toJson "valid"),("evidence","declarative-derivation"),("result",desc)])
  | _,_ => none

private def openType? (ctx : Context) (previous : Json) : {m : RawParseMode} → Fragment m → Option Json
  | _,.typeName t => do
    guard (ctx.catalog.any List.isEmpty && !ctx.initialTypes && ctx.typeCatalog.isNone)
    let some plan := TypeRequirements.extract t | none
    let target := plan.target
    let .named schema name := target.base.name | none
    guard (Initial.nameOK name && schema.all Initial.nameOK && plan.leading.all Initial.nameOK &&
      plan.leading.length ≤ 1 && (plan.leading.isEmpty || schema.isSome))
    let requirements := (if plan.leading.isEmpty then [] else ["typeCatalog.database"]) ++
      (if schema.isSome then ["rawModeTypeNamespaces"] else ["typeCatalog.searchPath"]) ++
      ["typeCatalog.closedNamespaces","typeCatalog.enums","typeCatalog.otherTypes","typeCatalog.relations"]
    let fact := Json.mkObj [("kind","type-lookup"),("stage","type-name"),
      ("name",toJson name),("schema",toJson schema),("database",toJson plan.leading.head?),
      ("setOf",toJson target.setOf),("array",toJson (target.arrayKeyword || !target.bounds.isEmpty)),
      ("obligations",toJson requirements),("modifierCount",toJson plan.args.length),
      ("conditions",toJson ["Check the database and schema before resolving the type.",
        "Search stops at the first matching object or incompletely described namespace.",
        "Use a complete effective search path, including pg_catalog and any earlier shadowing."])]
    if let some _ := TypeRequirements.refutation? ctx t then
      return Json.mkObj [("status","invalid"),("code","typed_mode.invalid_modifier"),
        ("reason","DEFAULT is not a type modifier. Type lookup can fail before modifier validation."),
        ("evidence","no-valid-output"),("staticContract",fact)]
    guard (plan.args.isEmpty && target.base.modifierValues.isEmpty)
    return previous.setObjVal! "staticContract" fact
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

private def systemType? (ctx : Context) (names : Option TableNamespace.State) :
    {m : RawParseMode} → Fragment m → Option Json
  | _,.typeName t => do
    let proof ← SystemTypes.decide? ctx names t
    let header := [("profile",toJson "sqlean-pg16-system-typename-v0.1"),
      ("externalConditions",toJson [
        "The registered namespaces retain their PostgreSQL 16.15 system types, array links and modifier input procedures.",
        "USAGE is available. The effective search path includes any earlier shadowing names."])]
    match proof.result with
    | .rejected code =>
      return Json.mkObj (header ++ [("status",toJson "invalid"),("code",toJson ("postgresql." ++ code)),
        ("evidence","type-lookup-refutation"),("reason","Invalid system array or type modifier")])
    | .found id many modifier =>
      let oid := (SystemTypes.oid? id).toList.map fun n => ("typeOid",toJson n)
      let desc := Json.mkObj ([("schema",toJson id.schema),("name",toJson id.name),
        ("typeModifier",toJson modifier),("setOf",toJson many)] ++ oid)
      return Json.mkObj (header ++ [("status",toJson "valid"),("evidence","declarative-derivation"),("result",desc)])
  | _,_ => none

private def genericModifiers : {m : RawParseMode} → Fragment m → Bool
  | _,.typeName t => (TypeRequirements.extract t).any fun p => !(SystemTypes.arguments p).isEmpty
  | _,_ => false

private def staticResult (ctx : Context) (v : Fragment m) (fuel : Nat)
    (names : Option TableNamespace.State) : Json := Id.run do
  -- Generic system types have their own array and typmodin identities.
  -- Resolve those before a scalar shortcut can mistake them for absent types.
  if genericModifiers v then
    if let some result := systemType? ctx names v then return result
  return match check Profile.basicV37 ctx fuel v with
  | .ok c => Json.mkObj [("status","valid"),("evidence","declarative-derivation"),("result",toJson c.value)]
  | .error f =>
    let (status,d) := match f with
      | .invalid d => ("invalid",d) | .unsupported d => ("unsupported",d) | .inconclusive d => ("inconclusive",d)
    let answer := Json.mkObj ([("status",toJson status),("code",toJson d.code),("reason",toJson d.message)] ++
      (if (constantRefutation? Profile.basicV37 ctx v).isSome then [("evidence",toJson "no-valid-output")] else []))
    if status == "unsupported" then ((initialType? ctx v) <|> (suppliedType? ctx v) <|>
      (boundType? ctx v) <|> (systemType? ctx names v) <|> (openType? ctx answer v) <|> (emptyExpression? ctx none v)).getD answer
    else if status == "invalid" && (v matches .typeName _) then
      -- A modifier can fail before the ordinary scalar checker constructs
      -- a descriptor. Preserve the specific type-name refutation evidence.
      ((initialType? ctx v) <|> (suppliedType? ctx v) <|> (boundType? ctx v)).getD answer
    else if status == "invalid" && ["postgresql.42601","postgresql.42804","postgresql.42883","regex_signature","operator_signature","column_binding","duplicate_join_key"].contains d.code then
      (emptyExpression? ctx (some d.code) v).getD answer
    else answer

private def ownerType? (ctx : Context) (s : ObjectOwnerContract.State)
    (names : Option TableNamespace.State := none) :
    {m : RawParseMode} → Fragment m → Option Json
  | _,.typeName t => do
    guard (ctx.catalog.any List.isEmpty && !ctx.initialTypes && ctx.typeCatalog.isNone)
    guard (!SuppliedTypes.formation t)
    let p ← TypeRequirements.extract t
    let _ ← lookupSpelling? p.target.base.name
    let (info,profile,scope) := match names with
      | some ns => (ObjectOwnerContract.TypePath.conditions, "sqlean-pg16-scoped-typename-v0.1",
          ObjectOwnerContract.TypePath.forType? ⟨ns,s⟩ p)
      | none => ([
          "Closed pg_type names include all matching rows with their true kinds, generated array links and effective namespace order.",
          "The supplied database and usable schemas describe this session without temporary shadowing."],
          "sqlean-pg16-owner-typename-v0.1", some s)
    let facts := [("profile",toJson profile),("externalConditions",toJson info)]
    let some result := scope.bind (fun state => (OwnerTypes.decide? state t).map (·.outcome)) | do
      let answer := Json.mkObj (facts ++ [("status",toJson "unsupported"),("code","typed_mode.coverage"),
        ("reason","Type lookup needs a closed type name, accessible scope and any requested array identity")])
      return (openType? ctx answer (.typeName t)).getD answer
    match result with
    | .rejected code =>
      return Json.mkObj (facts ++ [("status",toJson "invalid"),("code",toJson ("postgresql." ++ code)),
        ("evidence","type-lookup-refutation"),("reason","Invalid type reference or modifier")])
    | .found row many =>
      let result := Json.mkObj [("typeOid",toJson row.oid),("typeModifier",toJson (-1 : Int)),
        ("setOf",toJson many),("schema",toJson row.schema),("name",toJson row.name)]
      return Json.mkObj (facts ++ [("status",toJson "valid"),("evidence","declarative-derivation"),("result",result)])
  | _,_ => none

/-- Keep the caller's open lookup obligations beside a conditional
judgment. An explicit partial inventory never reaches this branch. -/
private def standaloneType? (ctx : Context) (t : RoutineTargetType) (prior : Json) : Option Json := do
  guard (ctx.catalog.any List.isEmpty && !ctx.initialTypes && ctx.variables.all List.isEmpty &&
    ctx.parameters.isEmpty && ctx.typeCatalog.isNone && ctx.typeBindings.isEmpty && ctx.typeNamespaces.isNone)
  guard ((prior.getObjValAs? String "status").toOption == some "unsupported")
  let plan ← (prior.getObjVal? "staticContract").toOption
  let facts := [("profile",toJson "sqlean-pg16-standalone-typename-v0.1"),
    ("staticContract",plan),("externalConditions",toJson StandaloneTypes.conditions)]
  if let some c := StandaloneTypes.check? t then return suppliedAnswer facts c.result
  -- Follow the catalog array link for a stock type with a generated
  -- companion. Built-in OIDs and identities assigned at initdb differ.
  let answer ← systemType? { ctx with initialTypes := true } none (.typeName t)
  return facts.foldl (fun j pair => j.setObjVal! pair.1 pair.2) answer

inductive TypeInventory where
  | standalone
  | owners (s : ObjectOwnerContract.State)
  | names (s : TableNamespace.State)
  | scoped (i : ObjectOwnerContract.TypePath.Inventory)

private def inventoryType? (ctx : Context) (inventory : Option TypeInventory) :
    {m : RawParseMode} → Fragment m → Option Json
  | _,.typeName t => do
    match ← inventory with
    | .standalone => none
    | .owners s => ownerType? ctx s none (.typeName t)
    | .scoped i => ownerType? ctx i.owners (some i.names) (.typeName t)
    | .names s =>
      guard (ctx.catalog.any List.isEmpty && !ctx.initialTypes && ctx.typeCatalog.isNone)
      if let some _ := NamespaceTypes.decide? s t then
        return Json.mkObj [("profile","sqlean-pg16-namespace-typename-v0.1"),("status","invalid"),
          ("code","postgresql.42704"),("evidence","type-lookup-refutation"),
          ("reason","No requested type in the registered namespaces"),
          ("externalConditions",toJson [
            "Complete type names and effective ordered path for this session, including implicit schemas."])]
      -- A user type may shadow an otherwise known built-in. Mere name
      -- presence does not supply the OID or the type modifier handler.
      let p ← TypeRequirements.extract t
      let (none,n) ← lookupSpelling? p.target.base.name | none
      let some ns := s.searchPath.find? (fun sc => s.types.contains (sc,n)) | none
      guard (ns != "pg_catalog" && !(p.target.base.name matches .named ..))
      return Json.mkObj [("status","unsupported"),("code","typed_mode.coverage"),
        ("reason","A visible user type precedes the built-in and needs a type identity")]
  | _,_ => none

def report (mode : RawParseMode) (source : String) (ctx : Context := {}) (fuel : Nat := 1000000)
    (inventory : Option TypeInventory := none) : Json × UInt32 :=
  let common : List (String × Json) := [("profile","postgresql-16.15-typed-modes-v0.1"),("mode",toJson mode.label)]
  let names := match inventory with | some (.names s) => some s | _ => none
  match parse mode source fuel with
  | .ok checked =>
    let base := (inventoryType? ctx inventory checked.value).getD
      (staticResult ctx checked.value (min fuel 1024) names)
    let result := match inventory, checked.value with
      | some .standalone, .typeName t => (standaloneType? ctx t base).getD base
      | _, _ => base
    (Json.mkObj (common ++ [("status",toJson "typed"),("node",fragmentJson checked.value),
      ("source",toJson checked.grammar.render),("canonical",toJson checked.value.canonical),
      ("static",result)]),0)
  | .error (.action code) => (Json.mkObj (common ++ [("status",toJson "action-rejected"),("sqlstate",toJson code)]),1)
  | .error (.semantic reason) => (Json.mkObj (common ++ [("status",toJson "typed-unavailable"),("reason",toJson reason)]),3)
  | .error (.grammar f) =>
    let exhausted := match f with | .grammatical .inconclusive => true | _ => false
    (Json.mkObj (common ++ [("status",toJson (if exhausted then "inconclusive" else "grammar-rejected")),
      ("reason",toJson (reprStr f))]),if exhausted then 4 else 1)

end SQLean.PostgresGrammar.TypedModes
