import SQLean.Assurance
import SQLean.RenderContract.Checker
import SQLean.RenderContract.ValidityPreservation
import Tests.ContractSupport
import Lean.Data.Json

/-! One hundred fixed source-free SELECTs with independently authored concrete type,
modifier, nullability, and parameter declarations. Each obtains a complete
basic SELECT derivation and exact identity/PostgreSQL render certificates.
Runtime values and PostgreSQL's native output types are checked separately by
the native corpus runner; these tests do not imply execution success. -/
namespace SQLean.Tests

section FixedScalarCalls
open SelectContract

-- Neither branch of the fixed catalog lookup can invent a signature.
-- Known inputs agree by OID and unknown positions bind only to text.
example {name : String} {args : List ScalarInput} {row : ExactBuiltin}
    (h : ((resolveExactBuiltin name args).orElse fun _ => resolvePreferredTextBuiltin name args) = some row) :
    row ∈ exactBuiltinCatalog name ∧
      (exactBuiltinInputs args = some row.inputs ∨ KnownOrTextInputs args row.inputs) := by
  cases exactMatch : resolveExactBuiltin name args with
  | none =>
    have selected : resolvePreferredTextBuiltin name args = some row := by
      simpa [exactMatch, Option.orElse] using h
    obtain ⟨member, inputs⟩ := resolvePreferredTextBuiltin_sound selected
    exact ⟨member, .inr inputs⟩
  | some fact =>
    have equal : fact = row := by simpa [exactMatch, Option.orElse] using h
    subst fact
    obtain ⟨member, inputs⟩ := resolveExactBuiltin_sound exactMatch
    exact ⟨member, .inl inputs⟩

private def markedScalar (name : String) (n : Nat) : Advanced.PgScalarForm :=
  .quantifiedCall .variadic ["pg_catalog", name] (List.replicate n none) []

#guard pgFormSelection (markedScalar "abs" 1) [.known ⟨.int64,false⟩] [none] matches
  .ok ⟨[.int64],⟨.int64,false⟩⟩
#guard pgFormSelection (markedScalar "trunc" 1) [.unknown true] [none] matches
  .error (.inputFailure "42725")
#guard pgFormSelection (markedScalar "mod" 2) [.unknown false,.unknown false] [some "1",some "3"] matches
  .error (.inputFailure "42725")
#guard callSignature ["trunc"] [.known ⟨.catalogAtom .macaddr8,true⟩] ==
  some ⟨.catalogAtom .macaddr8,true⟩
#guard pgFormSelection (markedScalar "repeat" 2) [.unknown false,.unknown false] [some "a",some "bad"] matches
  .error (.inputFailure "22P02")
#guard pgFormSelection (markedScalar "sha256" 1) [.known ⟨.bytea,true⟩] [none] matches
  .ok ⟨[.bytea],⟨.bytea,true⟩⟩
#guard pgFormSelection (markedScalar "starts_with" 2) [.unknown false,.known ⟨.text,false⟩] [some "a",none] matches
  .ok ⟨[.text,.text],⟨.bool,true⟩⟩
#guard pgFormSelection (markedScalar "sha256" 1) [.known ⟨.bool,false⟩] [none] matches
  .error .unsupported
#guard pgFormSelection (markedScalar "sin" 1) [.known ⟨.int32,false⟩] [none] matches
  .ok ⟨[.doublePrecision],⟨.doublePrecision,true⟩⟩
#guard pgFormSelection (markedScalar "log10" 1) [.known ⟨.numeric [6,1],false⟩] [none] matches
  .ok ⟨[.numeric []],⟨.numeric [],true⟩⟩
#guard pgFormSelection (markedScalar "log10" 1) [.unknown false] [some "bad"] matches
  .error (.inputFailure "22P02")
#guard pgFormSelection (markedScalar "to_char" 2) [.unknown true,.known ⟨.bool,false⟩] [none,none] matches
  .error (.inputFailure "42883")
#guard pgFormSelection (markedScalar "to_char" 2) [.unknown true,.unknown false] [none,some "99"] matches
  .error (.inputFailure "42725")

-- The result type of every to_char overload is text. Check the selected
-- input types too, so a wrong date/time or numeric preference is visible.
private def formatInput (arg : ScalarType) : Option (List ScalarType) :=
  (scalarCallOverload "to_char" [.known ⟨arg,true⟩,.known ⟨.varchar [4],false⟩]).map (·.inputs)

#guard formatInput .smallInt == some [.doublePrecision,.text]
#guard formatInput .int32 == some [.int32,.text]
#guard formatInput (.numeric [8,2]) == some [.numeric [],.text]
#guard formatInput .date == some [.timestampTZ [],.text]
#guard formatInput (.timestamp [3]) == some [.timestamp [],.text]
#guard formatInput (.time []) == some [.interval [],.text]
#guard formatInput .text == none

-- Unknown NULL can use a sole declared type, even NAME with its C
-- collation. A non-NULL string or an overloaded arity needs other rules.
#guard (resolveNullableBuiltin "convert_from" [.unknown true,.unknown true]).map (·.inputs) ==
  some [.bytea,.name]
#guard (resolveNullableBuiltin "convert_from" [.unknown false,.unknown true]).isNone
#guard (resolveNullableBuiltin "to_hex" [.unknown true]).isNone
#guard (resolveNullableBuiltin "quote_literal" [.unknown true]).isNone
#guard (generatedCallOverload "quote_literal" [.known ⟨.catalogAtom .internalChar,false⟩]).isNone

-- Map the pg_type column names in the native overload fixture directly
-- to argument identities. The statistics types enter through bound fields.
private def fixtureBase (name : String) : IO ScalarType := do
  match name with
  | "oid" => return .catalogAtom .oid
  | "xid" => return .catalogAtom .xid
  | "pg_dependencies" => return .catalogAtom .pgDependencies
  | "pg_ndistinct" => return .catalogAtom .pgNdistinct
  | "pg_mcv_list" => return .catalogAtom .pgMcvList
  | _ =>
    let some t := expressionScalarType ⟨.named (some "pg_catalog") name,[]⟩
      | throw (IO.userError s!"Missing built-in scalar type {name}")
    return t

private def fixtureScalar (name : String) : IO ScalarType := do
  if name.startsWith "_" then return (← fixtureBase (name.drop 1).toString).asArray
  fixtureBase name

private def implicitCallFixtureTests (fixture : String) (count : Nat) : IO Unit := do
  let data ← IO.FS.readFile s!"fixtures/functions/{fixture}.tsv"
  let header :: rows := data.trimAscii.toString.splitOn "\n"
    | throw (IO.userError "Empty scalar coercion fixture")
  SQLean.Tests.assert (header == "name\targuments\tselectedInputs\tresult\toid" && rows.length == count)
    s!"Changed scalar coercion fixture {fixture}"
  for row in rows do
    let [name,actual,formals,output,oid] := row.splitOn "\t"
      | throw (IO.userError s!"Malformed scalar case {row}")
    let args ← (actual.splitOn ",").mapM fun t => do
      if t == "?" then return ScalarInput.unknown true
      return ScalarInput.known ⟨← fixtureScalar t,true⟩
    let marked := pgFormSelection (markedScalar name args.length) args (args.map fun _ => none)
    if oid == "-" then
      SQLean.Tests.assert (formals == "-" && output == "-" && (scalarCallOverload name args).isNone &&
        (stockCallFailure? [name] args).any (·.1 == "42725") &&
        (marked matches .error (.inputFailure "42725"))) s!"Missing ambiguity for {row}"
      continue
    let expected : FunctionOverload := ⟨← (formals.splitOn ",").mapM fixtureScalar, ← fixtureScalar output⟩
    let idMatches := if name == "to_date" then oid == "1780" else
      (catalogCallFacts name args).any fun f => some f.oid == oid.toNat? &&
        f.inputs == expected.inputs && f.output == expected.output
    SQLean.Tests.assert (idMatches && scalarCallOverload name args == some expected)
      s!"Wrong ordinary overload for {row}"
    let .ok selected := marked
      | throw (IO.userError s!"No marked overload for {row}")
    SQLean.Tests.assert (selected.inputs == expected.inputs && selected.result.base == expected.output)
      s!"Wrong marked overload for {row}"
end FixedScalarCalls

private def scalarLabel : SelectContract.ScalarType → String
  | .int32 => "int32"
  | .text => "text"
  | .bool => "bool"
  | type => (type.dataType.toSql.toLower).replace ", " ","

private def field (label : String) (record : Lean.Json) (name : String) : IO String :=
  expectOk s!"{label}: {name}" ((record.getObjVal? name) >>= Lean.Json.getStr?)

private def signatureFixtureTests : IO Unit := do
  for typeName in [Advanced.TypeName.bit, .varbit] do
    for n in [1, 4, 83886080] do
      discard <| expectOk "supported bit typmod" ((RenderContract.checkTypeName typeName [n]).mapError reprStr)
    for n in [0, 83886081] do
      SQLean.Tests.assert ((RenderContract.checkTypeName typeName [n]).isOk == false)
        "bit typmod exceeded PostgreSQL's valid range"
  let t : SelectContract.ScalarInput := .known ⟨.text, false⟩
  let b : SelectContract.ScalarInput := .known ⟨.bool, false⟩
  let n : SelectContract.ScalarInput := .known ⟨.numeric [8, 2], true⟩
  SQLean.Tests.assert (
    ((SelectContract.resolveExactBuiltin "current_setting" [t]).map (·.oid)) == some 2077 &&
    ((SelectContract.resolveExactBuiltin "current_setting" [t, b]).map (·.oid)) == some 3294 &&
    (SelectContract.resolveExactBuiltin "current_setting" [.unknown false]).isNone &&
    ((SelectContract.resolveSoleTextBuiltin "current_setting" [.unknown false]).map (·.oid)) == some 2077 &&
    (SelectContract.resolveSoleTextBuiltin "quote_literal" [.unknown false]).isNone &&
    SelectContract.callSignature ["pg_catalog", "trim_scale"] [n] == some ⟨.numeric [], true⟩ &&
    SelectContract.callSignature ["regexp_substr"] [t, t] == some ⟨.text, true⟩ &&
    (SelectContract.callSignature ["other", "version"] []).isNone)
    "exact built-in identity, typmod erasure, nullability or namespace mismatch"
  let source ← IO.FS.readFile "fixtures/functions/signatures.json"
  let json ← expectOk "function signature JSON" (Lean.Json.parse source)
  let records ← expectOk "function signature array" json.getArr?
  let actual ← records.toList.mapM fun record => do
    let name ← field "signature" record "name"
    let inputs ← expectOk "signature inputs" ((record.getObjVal? "inputs") >>= Lean.Json.getArr?)
    let inputs ← inputs.toList.mapM fun input => expectOk "signature input" input.getStr?
    let output ← field "signature" record "output"
    pure (name, inputs, output)
  let label := fun type : SelectContract.ScalarType => type.dataType.toSql.toLower
  let expected := SelectContract.functionNames.flatMap fun name =>
    (SelectContract.functionCatalog name).map fun signature =>
      (name, signature.inputs.map label, label signature.output)
  SQLean.Tests.assert (actual.length == 102 && actual == expected)
    "native signature fixture differs from the normative function inventory"

private def scalarFormCategoryTests (category : String) : IO Nat := do
  let source ← IO.FS.readFile s!"fixtures/{category}/synthetic.json"
  let json ← expectOk "scalar form fixture JSON" (Lean.Json.parse source)
  let records ← expectOk "scalar form fixture array" json.getArr?
  SQLean.Tests.assert (records.size == 50) "expected exactly 50 scalar form examples"
  let mut ids : List String := []
  let mut statements : List String := []
  for record in records do
    let id ← field "scalar form record" record "id"
    let kind ← field id record "source_kind"
    SQLean.Tests.assert (kind == "synthetic") s!"{id}: unexpected source population"
    let sql ← field id record "sql"
    let parameterTypes ← field id record "parameter_types"
    let expectedType ← field id record "contract_type"
    let expectedNullable ← expectOk s!"{id}: nullable"
      ((record.getObjVal? "nullable") >>= Lean.Json.getBool?)
    let params ← expectOk s!"{id}: exact declarations"
      (Assurance.parseContractParameterTypes parameterTypes)
    let query ← expectOk s!"{id}: parse" (Advanced.parseQuery sql)
    let certificate ← expectOk s!"{id}: complete SELECT certificate"
      ((SelectContract.checkQuery .basicV32 [] params query).mapError reprStr)
    have _valid : SelectContract.SelectValid .basicV32 [] params query certificate.output :=
      certificate.valid
    have _preserved : SelectContract.SelectValid .basicV32 [] params
        (RenderContract.translateParameters query) certificate.output :=
      RenderContract.translateParameters_valid certificate.valid
    match certificate.output with
    | [column] =>
        SQLean.Tests.assert
          (column.name == "v" && scalarLabel column.type.base == expectedType &&
            column.type.nullable == expectedNullable)
          s!"{id}: incorrect exact output: {reprStr certificate.output}; expected {expectedType}"
    | _ => throw (IO.userError s!"{id}: expected one named scalar output")
    let identity ← expectOk s!"{id}: identity render certificate"
      ((RenderContract.check .identityV01 query).mapError reprStr)
    let postgres ← expectOk s!"{id}: PostgreSQL render certificate"
      ((RenderContract.check .postgres16V01 query).mapError reprStr)
    have _identityRoundTrip : Advanced.parseQuery identity.sql = .ok query := identity.roundTrip
    have _postgresRoundTrip :
        Advanced.parseQuery postgres.sql = .ok (RenderContract.translateParameters query) :=
      postgres.roundTrip
    ids := id :: ids
    statements := sql :: statements
  SQLean.Tests.assert (decide ids.Nodup) "duplicate scalar form fixture identity"
  SQLean.Tests.assert (decide statements.Nodup) "duplicate scalar form SQL fixture"
  pure records.size

/-- Both fixed factors must receive all 50 complete static certificates. -/
def scalarFormCorpusTests : IO Nat := do
  signatureFixtureTests
  implicitCallFixtureTests "implicit_calls" 657
  implicitCallFixtureTests "catalog_coercions" 14824
  implicitCallFixtureTests "catalog_nulls" 3439
  implicitCallFixtureTests "catalog_mixed_nulls" 5536
  let functions ← scalarFormCategoryTests "functions"
  let conditional ← scalarFormCategoryTests "conditional"
  pure (functions + conditional)

/-- Closed witnesses are kernel-checked independently of executable checking. -/
example : SelectContract.ExprValid [] .empty
    (.coalesce [.null, .literal (.int 1)]) (some ⟨.int32, false⟩) [] :=
  .coalesce (.cons .null (.cons (.int (by decide)) .nil)) (by decide) rfl

example : SelectContract.ExprValid [] .empty
    (.call ["lower"] [.literal (.text "A")]) (some ⟨.text, false⟩) [] :=
  .call (.cons .text .nil) (by decide) rfl

def scalarFormBoundaryTests : IO Nat := do
  let rejected := [
    "SELECT CURRENT_DATE(2)", "SELECT CURRENT_TIME(-1)", "SELECT LOCALTIME(1.5)",
    "SELECT CASE END", "SELECT CASE WHEN TRUE THEN END", "SELECT CASE WHEN TRUE THEN 1",
    "SELECT COALESCE()", "SELECT GREATEST()", "SELECT LEAST()", "SELECT NULLIF(1)",
    "SELECT NULLIF(1, 2, 3)", "SELECT lower(,1)", "SELECT lower(1,)" ]
  for sql in rejected do
    expectError sql (Advanced.parse sql)
  for sql in ["SELECT * FROM ONLY t", "UPDATE ONLY t SET x = 1", "DELETE FROM ONLY t"] do
    let _ ← expectOk sql (Advanced.parse sql)
  for (spelling, negated) in [("ISNULL", false), ("NOTNULL", true)] do
    let query ← expectOk spelling (Advanced.parseQuery s!"SELECT 1 {spelling}")
    SQLean.Tests.assert (query.body ==
      .select {items := [.expression (.isNull (.literal (.int 1)) negated)]})
      "postfix null-test keyword must normalize to the exact null-test AST"
    let certificate ← expectOk spelling
      ((SelectContract.checkQuery .basicV32 [] [] query).mapError reprStr)
    SQLean.Tests.assert (sameOutputTypes certificate.output [{name := "?column?", type := ⟨.bool, false⟩}])
      "postfix null test must have a nonnullable Boolean output"
  let contexts : List (String × Advanced.ContextValue × SelectContract.ScalarType × Bool) := [
    ("CURRENT_USER", .currentUser, .name, false), ("SESSION_USER", .sessionUser, .name, false),
    ("SYSTEM_USER", .systemUser, .text, true), ("CURRENT_ROLE", .currentRole, .name, false),
    ("CURRENT_CATALOG", .currentCatalog, .name, false), ("CURRENT_SCHEMA", .currentSchema, .name, true),
    ("USER", .user, .name, false), ("CURRENT_DATE", .currentDate, .date, false),
    ("CURRENT_TIME", .currentTime none, .timeTZ [], false),
    ("CURRENT_TIMESTAMP", .currentTimestamp none, .timestampTZ [], false),
    ("LOCALTIME", .localTime none, .time [], false), ("LOCALTIMESTAMP", .localTimestamp none, .timestamp [], false)]
  for (keyword, value, type, nullable) in contexts do
    let query ← expectOk keyword (Advanced.parseQuery s!"SELECT {keyword}")
    SQLean.Tests.assert (query.body == .select {items := [.expression (.contextValue value)]})
      "context keyword was reinterpreted as an ordinary column"
    let cert ← expectOk keyword
      ((SelectContract.checkQuery .basicV32 [] [] query).mapError reprStr)
    SQLean.Tests.assert (sameOutputTypes cert.output [{name := keyword.toLower, type := ⟨type, nullable⟩}])
      "context result label, NAME/TEXT identity or nullability changed"
  let quoted := [
    "SELECT \"CURRENT_DATE\"", "SELECT 1 AS \"ISNULL\"", "SELECT 1 AS \"NOTNULL\"",
    "SELECT * FROM \"ONLY\"", "SELECT \"APP\".\"MyFn\"(1)", "SELECT \"coalesce\"(1)" ]
  for sql in quoted do
    let query ← expectOk sql (Advanced.parseQuery sql)
    let _ ← expectOk sql ((RenderContract.check .identityV01 query).mapError reprStr)
  let typed : List (String × SelectContract.ScalarType × Bool) := [
    ("NULLIF(1::numeric(4,2), 2::numeric(4,2))", .numeric [4,2], true),
    ("NULLIF('a'::char(3), 'b'::char(3))", .char [3], true),
    ("NULLIF(TIME(2) '12:00', TIME(2) '13:00')", .time [2], true),
    ("NULLIF(1, 2::real)", .doublePrecision, true),
    ("NULLIF(1::real, 2)", .real, true),
    ("COALESCE(1::numeric(4,2), 2::numeric(4,2))", .numeric [4,2], false),
    ("COALESCE(NULL, 1::numeric(4,2))", .numeric [], false),
    ("CASE WHEN TRUE THEN 1::numeric(4,2) END", .numeric [], true),
    ("CASE WHEN TRUE THEN 1::numeric(4,2) ELSE 2::numeric(4,2) END", .numeric [4,2], false),
    ("COALESCE(1, 2::real)", .real, false),
    ("CASE 'a' WHEN 'a' THEN 1 ELSE 2 END", .int32, false)]
  for (expression, base, nullable) in typed do
    let query ← expectOk expression (Advanced.parseQuery s!"SELECT {expression} AS v")
    let certificate ← expectOk expression
      ((SelectContract.checkQuery .basicV32 [] [] query).mapError reprStr)
    SQLean.Tests.assert (sameOutputTypes certificate.output [{name := "v", type := ⟨base, nullable⟩}])
      s!"wrong conditional exact result: {expression}: {reprStr certificate.output}"
  let invalid := [
    "SELECT CASE NULL WHEN 1 THEN 2 ELSE 3 END",
    "SELECT CASE WHEN 1 THEN 2 END", "SELECT COALESCE(TRUE, 1)",
    "SELECT GREATEST(JSON '{}', JSON '{}')", "SELECT NULLIF(JSON '{}', JSON '{}')",
    "SELECT lower(1)", "SELECT abs(TRUE)", "SELECT concat()", "SELECT concat_ws(',')" ]
  for sql in invalid do
    let query ← expectOk sql (Advanced.parseQuery sql)
    match SelectContract.checkQuery .basicV32 [] [] query with
    | .error (.invalid _) => pure ()
    | _ => throw (IO.userError s!"expected independently invalid scalar form: {sql}")
  let parameterSql := "SELECT CASE WHEN ? THEN ? WHEN ? THEN ? ELSE ? END AS v"
  let params ← expectOk "CASE parameter declarations" (Assurance.parseContractParameterTypes "bool,int,bool,int,int")
  let query ← expectOk "CASE parameter order" (Advanced.parseQuery parameterSql)
  let certificate ← expectOk "CASE full parameter certificate"
    ((SelectContract.checkQuery .basicV32 [] params query).mapError reprStr)
  have _preserved := RenderContract.translateParameters_valid certificate.valid
  let rendered ← expectOk "CASE ordered parameter rendering"
    ((RenderContract.check .postgres16V01 query).mapError reprStr)
  SQLean.Tests.assert
    (rendered.sql == "SELECT (CASE WHEN $1 THEN $2 WHEN $3 THEN $4 ELSE $5 END) AS \"v\";")
    "CASE renderer reordered WHEN/THEN/ELSE parameter occurrences"
  pure (rejected.length + contexts.length + quoted.length + typed.length + invalid.length + 3)

end SQLean.Tests
