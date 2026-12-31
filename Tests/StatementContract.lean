import SQLean.PostgresScript
import Tests.Support

namespace SQLean.Tests
open StatementContract

/-- A certificate for the public source API yields the typed parser's exact AST
and the pinned grammar derivation over the lexical tokens of the same text. -/
example (checked : CheckedPostgreSQL ctx source) :
    Advanced.parse source = .ok checked.typed.statement ∧
      PostgresGrammar.Derives PostgresGrammar.Generated.grammar
        (.nonterminal PostgresGrammar.Generated.grammar.startSymbol)
        checked.grammar.lexical.tokens checked.grammar.grammatical.tree :=
  ⟨checked.typed.parsed, checked.grammar.grammar_valid⟩

example (checked : CheckedPostgreSQL ctx source) :
    PostgresGrammar.ReductionErrors.first checked.grammar.lexical.pieces checked.grammar.grammatical.tree = none :=
  checked.actions

private def preparedTableTests : IO Nat := do
  let t : Advanced.CatalogTable := { name := "tenk1", columns := [
    {name := "unique1", type := ⟨.int,[]⟩}, {name := "unique2", type := ⟨.int,[]⟩},
    {name := "hundred", type := ⟨.int,[]⟩}, {name := "thousand", type := ⟨.int,[]⟩},
    {name := "stringu1", type := ⟨.name,[]⟩}] }
  let c : Context := {catalog := [t], routineRegistry := some {searchPath := ["public"], definitions := []}}
  for (sql,params,output,args) in [
      ("PREPARE p AS SELECT * FROM tenk1 WHERE unique1=$1 AND stringu1=$2",
        ["INTEGER","NAME"],["unique1","unique2","hundred","thousand","stringu1"],"(1,'a')"),
      ("PREPARE p AS UPDATE tenk1 SET stringu1=$2 WHERE unique1=$1",
        ["INTEGER","NAME"],[],"(1,'a')"),
      ("PREPARE p(integer) AS SELECT count(unique1) FROM tenk1 WHERE hundred > $1",
        ["INTEGER"],["count"],"(2)"),
      ("PREPARE p AS SELECT length(stringu1) FROM tenk1 GROUP BY length(stringu1)",
        [],["length"],""),
      ("PREPARE p(boolean) AS SELECT count(*) FROM tenk1 a LEFT JOIN tenk1 b ON
        (a.unique2=b.unique1 AND EXISTS (SELECT 1 FROM tenk1 c WHERE c.thousand=b.unique2 AND $1))",
        ["BOOLEAN"],["count"],"(true)")] do
    let parsed ← expectOk sql ((parsePostgreSQL c sql).mapError reprStr)
    let some ⟨.prepare original,session⟩ := parsed.typed.prepared? | throw (IO.userError sql)
    let [entry] := session.checked.after | throw (IO.userError sql)
    SQLean.Tests.assert (entry.definition.body == original.body &&
      entry.definition.types.map Advanced.DataType.toSql == params &&
      entry.output.map (·.name) == output) sql
    let next := {c with prepared := session.checked.after}
    let call ← expectOk sql ((parsePostgreSQL next ("EXECUTE p" ++ args)).mapError reprStr)
    let some ⟨.execute ..,used⟩ := call.typed.prepared? | throw (IO.userError sql)
    SQLean.Tests.assert (used.checked.output == entry.output && used.checked.after == next.prepared) sql
    let removed ← expectOk sql ((parsePostgreSQL next "DEALLOCATE p").mapError reprStr)
    let some ⟨.deallocate ..,released⟩ := removed.typed.prepared? | throw (IO.userError sql)
    SQLean.Tests.assert released.checked.after.isEmpty sql
  let project := "CREATE FUNCTION extract_field(t tenk1) RETURNS int LANGUAGE sql IMMUTABLE AS $$ SELECT t.unique2 $$"
  let _ ← expectOk project ((parsePostgreSQL c project).mapError reprStr)
  expectError project (parsePostgreSQL c (project.replace "RETURNS int" "RETURNS boolean"))
  let hidden := {c with routineRegistry := some {searchPath := ["other"], definitions := []}}
  expectError project (parsePostgreSQL hidden project)
  expectError "unverified lookup" (parsePostgreSQL hidden "PREPARE p AS SELECT count(unique1) FROM tenk1")
  let rows := {c with catalog := [
    {name := "int8_tbl", columns := [{name := "q1", type := ⟨.bigInt,[]⟩}, {name := "q2", type := ⟨.bigInt,[]⟩}]},
    {name := "int4_tbl", columns := [{name := "f1", type := ⟨.int,[]⟩}]}]}
  let make := "create function mki8(bigint, bigint) returns int8_tbl as
$$select row($1,$2)::int8_tbl$$ language sql;"
  let makeOne := "create function mki4(int) returns int4_tbl as
$$select row($1)::int4_tbl$$ language sql;"
  for text in [make,makeOne] do
    let _ ← expectOk text ((parsePostgreSQL rows text).mapError reprStr)
  match parsePostgreSQL rows (make.replace "row($1,$2)" "row($1)") with
  | .error (.typed (.contract (.invalid d))) =>
    SQLean.Tests.assert (d.code == "postgresql.42846") "lost named row width failure"
  | _ => throw (IO.userError "missing field accepted in a composite result")
  return 22

def statementContractTests : IO Nat := do
  let ctx : Context := {}
  let sql := "/* UTF-8 λ */ EXPLAIN (FORMAT JSON) SELECT 1;"
  let checked ← expectOk sql ((parsePostgreSQL ctx sql).mapError reprStr)
  SQLean.Tests.assert (checked.grammar.render == sql) "combined certificate lost the original source"
  match checked.typed.statement with
  | .explain .. => pure ()
  | _ => throw (IO.userError "combined parser selected a different statement family")
  match parsePostgreSQL ctx "SELECT FROM" with
  | .error (.grammar _) => pure ()
  | _ => throw (IO.userError "combined parser accepted malformed SQL")
  match parsePostgreSQL ctx "SELECT nonexistent FROM unknown_table" with
  | .error (.typed (.contract _)) => pure ()
  | _ => throw (IO.userError "combined parser lost the typing failure")
  for (source,rule,state) in [
      ("(SELECT 1 ORDER BY 1) ORDER BY 1",1669,"42601"),
      ("(SELECT 1 LIMIT ALL) FETCH FIRST ROW ONLY",1671,"42601"),
      ("(SELECT 1 OFFSET 0) OFFSET 1",1671,"42601"),
      ("WITH a AS (SELECT 1) (WITH b AS (SELECT 2) SELECT 1)",1672,"42601"),
      ("ALTER TABLE absent ALTER col SET OWNED BY t.i",384,"42601"),
      ("ALTER TABLE absent ALTER col SET AS int",384,"42601"),
      ("ALTER TABLE absent ALTER col SET RESTART WITH 1",384,"42601"),
      ("ALTER FUNCTION f SET CATALOG 'other'",213,"0A000"),
      ("SELECT 1 LIMIT 2,3",1738,"42601"),
      ("SELECT UNIQUE (SELECT missing_column FROM absent)",2015,"0A000"),
      ("SELECT json_array(RETURNING text FORMAT JSON ENCODING bad)",2285,"22023")] do
    match parsePostgreSQL ctx source with
    | .error (.rawAction f) =>
      SQLean.Tests.assert (f.production == rule && f.reason.sqlstate == state) source
    | _ => throw (IO.userError s!"expected a raw action before static analysis of {source}")
  let snapshot : NominalContract.Snapshot := {
    searchPath := ["pg_catalog", "public"]
    enums := [⟨⟨"public", "mood"⟩, ["ok"]⟩]
    relations := []
  }
  let catalog : Advanced.Catalog := [
    {name := "measures", columns := [{name := "n", type := ⟨.int, []⟩}]},
    {name := "moods", columns := [{name := "m", type := ⟨.named none "mood", []⟩}]}]
  let env : Context := {catalog, typeCatalog := some snapshot}
  for source in ["SELECT n FROM measures", "UPDATE measures SET n=2 RETURNING n",
      "SELECT count(*) AS n FROM moods WHERE m='ok'",
      "SELECT m AS state, count(*) AS n FROM moods GROUP BY m ORDER BY state",
      "SELECT DISTINCT m FROM moods ORDER BY m", "SELECT DISTINCT ON (m) m FROM moods ORDER BY m",
      "SELECT m FROM moods", "SELECT m AS x FROM moods WHERE m='ok' ORDER BY x LIMIT 1",
      "SELECT * FROM moods a WHERE NOT (a.m='ok' OR a.m IS NULL AND false)"] do
    let _ ← expectOk source ((parsePostgreSQL env source).mapError reprStr)
  for source in ["SELECT m,count(*) FROM moods", "SELECT * FROM moods GROUP BY m",
      "SELECT count(*) FROM moods ORDER BY m", "SELECT DISTINCT ON(m) m FROM moods ORDER BY absent",
      "SELECT m FROM moods WHERE m=1", "SELECT n FROM absent", "UPDATE moods SET m=1"] do
    match parsePostgreSQL env source with
    | .error (.typed (.contract _)) => pure ()
    | _ => throw (IO.userError s!"expected a contract refusal for {source}")
  match parsePostgreSQL {env with typeCatalog := some {snapshot with enums := []}} "SELECT n FROM measures" with
  | .error (.typed (.contract (.unsupported _))) => pure ()
  | _ => throw (IO.userError "unregistered type accepted in mixed catalog")
  let plState : LanguageRoutineContract.State := {
    actor := "owner", superuser := true, creationSchema := "public",
    schemas := ["pg_catalog","public"], createSchemas := ["public"], searchPath := ["pg_catalog","public"],
    types := [⟨23,"pg_catalog","int4",true,true,none,some false⟩], languages := [⟨"plpgsql",15000,true,true,15001,15002⟩],
    plpgsqlValidator := some 15001, closedLanguages := [], existing := [], closedRoutines := ["pl_probe"],
    internalSymbols := [], absentInternal := [], libraries := [], absentLibraries := [] }
  let plContext : Context := { languageRoutines := some plState }
  let body := "BEGIN /* 雪 */ PERFORM 1 FROM missing_table; RETURN 7; END"
  let creation := s!"CREATE FUNCTION pl_probe() RETURNS int LANGUAGE plpgsql AS $def${body}$def$"
  let registered ← expectOk creation ((parsePostgreSQL plContext creation).mapError reprStr)
  let some ⟨_,pl⟩ := registered.typed.plRegistration | throw (IO.userError "missing PL creation certificate")
  SQLean.Tests.assert (pl.registration.certificate.row.source == body) "PL certificate lost the exact stored source"
  match parsePostgreSQL ctx creation with
  | .error (.typed (.contract (.unsupported d))) =>
    SQLean.Tests.assert (d.code == "plpgsql.creation_catalog") "expected PL registration context"
  | _ => throw (IO.userError "invocation result was used as a PL creation result")
  let script ← expectOk creation ((PostgresScript.parse creation).mapError reprStr)
  match script.check [ctx] with
  | .error (.statement _ (.unsupported d)) =>
    SQLean.Tests.assert (d.code == "plpgsql.creation_catalog") "script omitted PL creation context"
  | _ => throw (IO.userError "script accepted a PL creation without its registration snapshot")
  let _ ← expectOk creation ((script.check [plContext]).mapError reprStr)
  let later := {plContext with languageRoutines := some {plState with checkFunctionBodies := false}}
  let returnError := "CREATE FUNCTION pl_probe() RETURNS int LANGUAGE plpgsql AS 'BEGIN RETURN; END'"
  match parsePostgreSQL plContext returnError with
  | .error (.typed (.contract (.invalid d))) =>
    SQLean.Tests.assert (d.code == "postgresql.42601") "PL return form diagnostic"
  | _ => throw (IO.userError "invalid PL RETURN reached registration")
  let deferred ← expectOk returnError ((parsePostgreSQL later returnError).mapError reprStr)
  let some ⟨_,row⟩ := deferred.typed.plRegistration | throw (IO.userError "missing deferred PL creation certificate")
  SQLean.Tests.assert (!row.registration.before.checkFunctionBodies &&
      row.registration.certificate.row.source == "BEGIN RETURN; END") "deferred PL source or validation mode changed"
  return 37 + (← preparedTableTests)

end SQLean.Tests
