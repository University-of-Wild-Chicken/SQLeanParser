#!/usr/bin/env python3
"""Audit typed SQL-language routine bodies and their public static contracts."""
import argparse
from sql_family_context import invocation
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess

from check_assurance_cli import EXE
from check_typed_raw_modes_cli import EXITS
from tempfile import TemporaryDirectory
from check_postgresql_cli import connection, sql_literal
from check_language_routines_cli import PROC_ROW, SNAPSHOT_SQL
from check_plpgsql_source_bodies import language_catalog, checked_statement
from check_procedure_call_cli import native
from check_plpgsql_source_bodies import LANGUAGE, ROUTINE, SOURCES
from check_vendored_postgresql_cli import select_definitions
from extract_extended_type_corpus import sql_code
from extract_statement_corpus import statement_spans

SQL_BODIES = {"directReturn", "atomicCommands", "quotedCommands", "atomic", "quoted"}


def is_sql_routine(sql):
    code = sql_code(sql)
    if not ROUTINE.match(code):
        return False
    languages = []
    for word in re.finditer(r"\blanguage\b", code, re.I):
        match = LANGUAGE.match(sql, word.end())
        if match:
            identifier, literal, bare = match.groups()
            languages.append(identifier.replace('""', '"') if identifier is not None else
                             literal.replace("''", "'") if literal is not None else bare.lower())
    return "sql" in languages or (not languages and bool(re.search(r"\b(?:RETURN\b|BEGIN\s+ATOMIC\b)", code, re.I)))


def definitions():
    for path in sorted(SOURCES.rglob("*.sql")):
        text = path.read_text()
        for index, (start, end) in enumerate(statement_spans(text), 1):
            sql = text[start:end]
            if is_sql_routine(sql):
                yield str(path.relative_to(SOURCES)), index, text.count("\n", 0, start) + 1, sql


def typed_script(binary, sql):
    proc = subprocess.run([binary, "--postgres-typed"], input=sql, capture_output=True, text=True, timeout=45)
    report = json.loads(proc.stdout)
    assert proc.returncode == EXITS[report["status"]] and not proc.stderr, (sql, proc)
    return report


def replay(binary, item):
    path, index, line, sql = item
    report = typed_script(binary, sql)
    status = report["status"]
    initial, conditional = {}, {}
    if status == "typed":
        (item,) = report["statements"]
        ast = item["ast"]
        if "routine" in ast:
            node = ast["routine"]["definition"]["body"]
        elif "quotedRoutine" in ast:
            commands = ast["quotedRoutine"]["commands"]
            assert isinstance(commands, list) and all(isinstance(cmd, dict) and cmd for cmd in commands)
            node = {"quotedCommands": commands}
        else:
            node = ast["routineDeclaration"]["definition"]["parsedBody"]
        body = "typed" if isinstance(node, dict) and SQL_BODIES.intersection(node) else "declaration-only"
        routine = next(iter(ast.values()))
        name = routine.get("definition", routine)["name"]
        canonical = item["canonical"]
        result = item["static"]
        stage = item.get("definitionBody", {}).get("stage")
        if "bodyAssurance" in result:
            # Keep the invocation cohort independent of the CREATE verdict.
            printed, = typed_script(binary, canonical)["statements"]
            assert printed["definitionBody"] == item["definitionBody"]
            initial = {"source": result, "canonical": printed["static"]}
            result = result["bodyAssurance"]
            if "familyContext" in result:
                caller = invocation(result)
                assert result == printed["static"]["bodyAssurance"]
                conditional = {"familyContext": result["familyContext"],
                               "invocationContract": {"contract": caller["status"],
                                                      "diagnostic": caller["diagnostic"]["code"]}}
    else:
        body, result, stage, canonical = "rejected", {"status": status}, None, None
    return {"source": path, "statement": index, "line": line, "sqlSha256": hashlib.sha256(sql.encode()).hexdigest(),
            "name": name if status == "typed" else None, "body": body, "contract": result["status"], "contractProfile": result.get("profile"),
            **({"definitionBody": stage} if stage else {}),
            **({"initialCreationContract": initial} if initial else {}), **conditional,
            **({"diagnostic": result["diagnostic"]["code"]} if result.get("diagnostic") else {}),
            **({"parseError": report.get("diagnostic", status)} if body == "rejected" else {})}, canonical



# These upstream declarations need psql variable expansion or conditional input.
# Feed the original lines to the pinned client and capture the SQL it actually sends.
CLIENT_SOURCES = {
    ("contrib/dblink/sql/dblink.sql", 23): (21, 24),
    ("src/test/regress/sql/psql.sql", 1058): (1058, 1064),
}


def client_bodies(args, templates):
    expanded, evidence = {}, []
    with connection(args) as pg:
        assert native(pg, "SHOW server_version_num") == "160015"
        client_version = subprocess.check_output([pg[0], "--version"], text=True).strip()
        assert re.match(r"^psql \(PostgreSQL\) 16\.15\b", client_version), client_version
        # The upstream dblink fixture declares its own helper. This type-compatible
        # definition exercises parsing and lookup without changing the environment.
        native(pg, "CREATE FUNCTION setenv(text,text) RETURNS void LANGUAGE SQL AS 'SELECT'")
        for template in templates:
            upstream, line = template["source"], template["line"]
            bounds = CLIENT_SOURCES.get((upstream, line))
            if bounds is None:
                continue
            first, last = bounds
            client = "\n".join((SOURCES / upstream).read_text().splitlines()[first - 1:last])
            call = subprocess.run([*pg, "-XqAt", "-e", "-v", "ON_ERROR_STOP=1", "-v", "abs_srcdir=/fixture/dblink"],
                                  input="BEGIN;\n" + client + "\nROLLBACK;\n",
                                  text=True, capture_output=True, check=True, timeout=30)
            sent = call.stdout.strip()
            assert sent.startswith("BEGIN;\n") and sent.endswith("\nROLLBACK;"), sent
            sql = sent.removeprefix("BEGIN;\n").removesuffix("\nROLLBACK;").strip()
            assert sql.lower().startswith("create function") and sql.endswith(";")
            expanded[(upstream, line)] = sql
            evidence.append({"source": upstream, "line": line, "firstClientLine": first, "lastClientLine": last,
                             "clientSha256": hashlib.sha256(client.encode()).hexdigest(),
                             "candidateSha256": template["sqlSha256"],
                             "serverSql": sql, "serverSqlSha256": hashlib.sha256(sql.encode()).hexdigest(),
                             "nativeDefinitionSqlstate": "00000", "psqlVersion": client_version,
                             "catalog": "template expansion with a type-compatible setenv(text,text) helper"})
    assert expanded.keys() == CLIENT_SOURCES.keys()
    return expanded, evidence


# Every system relation column referenced by these SQL bodies. Only expose
# this projection when none of its consumers requests a complete row. Obtain
# names, types and nullability from the native cluster before any CREATE.
SYSTEM_COLUMNS = {
    "pg_roles": ["oid", "rolname", "rolcanlogin", "rolreplication"],
    "pg_db_role_setting": ["setdatabase", "setrole", "setconfig"],
    "pg_database": ["oid", "datname"],
    "pg_user_mapping": ["umuser", "umserver", "umoptions"],
    "pg_foreign_server": ["oid", "srvname"],
    "pg_class": ["oid", "relname"],
}


def projection_sql(declarations):
    used = {name: fields for name, fields in SYSTEM_COLUMNS.items()
            if any(re.search(rf"(?i)\b{name}\b", sql) for sql in declarations)}
    for name in used:
        assert all("*" not in sql for sql in declarations if re.search(rf"(?i)\b{name}\b", sql)), name
    return f"""
        WITH requested AS (SELECT key AS rel, jsonb_array_elements_text(value) AS col
                           FROM jsonb_each({sql_literal(json.dumps(used))}::jsonb)),
        projected AS (
            SELECT c.relname AS name, json_agg(json_build_object(
                'name', a.attname, 'nullable', NOT a.attnotnull,
                'type', CASE t.typname WHEN 'oid' THEN 'pg_catalog.oid' WHEN '_text' THEN 'text[]'
                                       ELSE t.typname::text END) ORDER BY a.attnum) AS columns
            FROM requested r JOIN pg_class c ON c.relname=r.rel AND c.relnamespace='pg_catalog'::regnamespace
            JOIN pg_attribute a ON a.attrelid=c.oid AND a.attname=r.col AND NOT a.attisdropped
            JOIN pg_type t ON t.oid=a.atttypid AND t.typnamespace='pg_catalog'::regnamespace
            GROUP BY c.relname
        ) SELECT COALESCE(jsonb_agg(projected ORDER BY name),'[]') FROM projected;"""


def creation_states(args, declarations, names):
    # Take the pg_proc and namespace snapshot in the same backend as each
    # rolled-back CREATE. The observation never calls the created routine.
    values = ",".join(map(sql_literal, names))
    snapshot = SNAPSHOT_SQL.format(existing=f"p.proname IN ({values})")
    setup = f"""SELECT current_setting('server_version_num'), current_setting('check_function_bodies');
        CREATE FUNCTION pg_temp.observe_sql_declaration(command text) RETURNS text LANGUAGE plpgsql AS $body$
        BEGIN
            BEGIN EXECUTE command; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE || '|'; END;
            RETURN '00000|' || (SELECT encode(convert_to(details::text, 'UTF8'), 'hex') FROM (
                {PROC_ROW} WHERE NOT EXISTS
                (SELECT 1 FROM before_create old WHERE old.oid=p.oid AND old.version=p.xmin)
            ) AS added(details));
        END $body$;
        CREATE TEMP TABLE before_create AS SELECT oid, xmin AS version FROM pg_proc;
        CREATE UNIQUE INDEX ON before_create(oid);
        {snapshot};
        {projection_sql(declarations)}"""
    script = [setup]
    for index, sql in enumerate(declarations):
        assert is_sql_routine(sql), (index, sql)
        encoded = sql.encode().hex()
        script.append(f"BEGIN; SELECT {index}, pg_temp.observe_sql_declaration("
                      f"convert_from(decode('{encoded}','hex'),'UTF8')); ROLLBACK;")
    with connection(args) as pg:
        result = subprocess.run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="\n".join(script),
                                text=True, capture_output=True, check=True, timeout=150)
    header, snapshot, projection, *lines = result.stdout.splitlines()
    assert header == "160015|on" and len(lines) == len(declarations), (header, len(lines), result.stderr)
    catalog = language_catalog(snapshot, names)
    catalog["tables"] = json.loads(projection)
    for table in catalog["tables"]:
        assert sorted(c["name"] for c in table["columns"]) == sorted(SYSTEM_COLUMNS[table["name"]]), table
    catalog["languageRoutineState"].update(closedLanguages=["sql"], registerSql=True)
    states, records = [], []
    for index, line in enumerate(lines):
        ordinal, state, stored = line.split("|")
        assert int(ordinal) == index and re.fullmatch(r"[0-9A-Z]{5}", state), line
        assert bool(stored) == (state == "00000"), (line, declarations[index])
        states.append(state)
        records.append(json.loads(bytes.fromhex(stored)) if stored else None)
    return states, records, catalog


def compare_creations(binary, sqls, states, records, catalog, rows):
    with TemporaryDirectory() as directory, ThreadPoolExecutor(6) as pool:
        path = Path(directory) / "creation.json"
        path.write_text(json.dumps(catalog))
        def registration(sql):
            return checked_statement(binary, path, sql)["static"]
        results = list(pool.map(registration, sqls))
    counts = Counter()
    for index, (result, state, observed) in enumerate(zip(results, states, records, strict=True)):
        form = "source" if index < len(rows) else "canonical"
        row = rows[index % len(rows)]
        if result.get("stage") == "sql-creation" or result.get("profile") == "sqlean-pg16-language-routines-v0.1":
            status = result["status"]
            comparison = {"status": status, "diagnostic": result.get("diagnostic")}
            if status == "valid":
                assert state == "00000" and result["outputRoutine"] == observed, (sqls[index], result, state, observed)
                comparison["matchedProcRow"] = observed
            elif status == "invalid":
                assert state != "00000" and result["diagnostic"]["code"] == "postgresql." + state, (sqls[index], result, state)
            else:
                assert status == "unsupported", result
        else:
            status = "unsupported"
            comparison = {"status": status, "diagnostic": {"code": "sql.inline_registration"}}
        if "invocationContract" in row:
            # The implicit fresh-cluster registration and the explicit
            # snapshot must independently reproduce the same pg_proc row.
            fresh = row["initialCreationContract"][form]
            assert row["definitionBody"] == "polymorphic-raw-body" and state == "00000"
            assert fresh["stage"] == result["stage"] == "sql-creation"
            assert fresh["status"] == status == "valid" and fresh["outputRoutine"] == observed
            assert fresh["profile"] == result["profile"] and fresh["evidence"] == result["evidence"]
            assert row["contract"] == fresh["bodyAssurance"]["status"] == "valid"
            body = dict(invocation(fresh["bodyAssurance"]))
            # The invocation judgment and explicit creation catalog remain
            # unchanged. Compare the conditional type derivation separately.
            obligation = body.pop("staticContract")
            if form == "source":
                rendered = invocation(row["initialCreationContract"]["canonical"]["bodyAssurance"])
                assert obligation == rendered.get("staticContract"), (sqls[index], obligation, rendered)
            assert obligation["kind"] == "polymorphic" and obligation["stage"] == "conditional-sql-body"
            assert obligation["conditions"] and obligation["obligations"]
            assert obligation["specialization"]["callerSupplied"] is False
            family = body.pop("polymorphicFamily")
            assert obligation["resultTypes"] == family["outputShape"]["resultTypes"]
            assert len(obligation["inputs"]) == len(observed["args"])
            assert "staticContract" not in result["bodyAssurance"]
            assert family["count"] == len(family["vectors"]) > 0
            row.setdefault("initialPolymorphicFamily", {})[form] = family
            if form == "canonical":
                assert family == row["initialPolymorphicFamily"]["source"]
            assert body == result["bodyAssurance"] and body["stage"] == "sql-body"
            assert body["status"] == row["invocationContract"]["contract"] == "unsupported"
            assert body["profile"] == row["contractProfile"] and body["diagnostic"]["code"] == row["invocationContract"]["diagnostic"]
            row["initialCreationContract"][form] = {
                k: fresh.get(k) for k in ("stage", "status", "profile", "evidence", "diagnostic")}
        else:
            assert "initialCreationContract" not in row
        row.setdefault("creationContracts", {})[form] = comparison
        counts[form + "/" + status] += 1
        if form == "canonical":
            assert status == row["creationContracts"]["source"]["status"], row
    return counts


# The polymorphic and concrete declarations have identical body SQL. Only
# the concrete validator must resolve the missing relation during creation.
CONTROL_CASES = [
    ("CREATE FUNCTION sqlean_poly(anyelement) RETURNS anyelement LANGUAGE SQL "
     "AS $$SELECT a FROM sqlean_missing_relation$$", "00000"),
    ("CREATE FUNCTION sqlean_concrete(int) RETURNS int LANGUAGE SQL "
     "AS $$SELECT a FROM sqlean_missing_relation$$", "42P01"),
    ("CREATE FUNCTION sqlean_plain(int) RETURNS int LANGUAGE SQL AS $$SELECT $1$$", "00000"),
    ("CREATE FUNCTION sqlean_default(a int DEFAULT 1) RETURNS int LANGUAGE SQL AS $$SELECT a$$", "00000"),
    ("CREATE FUNCTION sqlean_no_fn(int) RETURNS int LANGUAGE SQL AS $$SELECT sqlean_missing_fn($1)$$", "42883"),
    ("CREATE FUNCTION sqlean_no_type(sqlean_missing_type) RETURNS int LANGUAGE SQL AS $$SELECT 1$$", "42704"),
    ("CREATE FUNCTION sqlean_inline(a int) RETURNS int RETURN a + 1", "00000"),
    ("CREATE FUNCTION sqlean_inline_poly(a anyelement) RETURNS anyelement RETURN a", "42P13"),
    ("CREATE FUNCTION sqlean_inline_atomic(a int) RETURNS int BEGIN ATOMIC SELECT a; END", "00000"),
    ("CREATE FUNCTION sqlean_cte() RETURNS int LANGUAGE SQL "
     "AS $$WITH sqlean_missing_relation AS (SELECT 1 AS a) SELECT a FROM sqlean_missing_relation$$", "00000"),
    ("CREATE FUNCTION sqlean_limit(a int) RETURNS int LANGUAGE SQL AS $$SELECT a LIMIT 1$$", "00000"),
    ("CREATE FUNCTION sqlean_window(a int) RETURNS int LANGUAGE SQL WINDOW AS $$SELECT $1$$", "00000"),
    ("CREATE FUNCTION sqlean_row(OUT a int, OUT b numeric) LANGUAGE SQL AS $$SELECT (1, 2.5)$$", "00000"),
    ("CREATE FUNCTION sqlean_wrong_result() RETURNS int LANGUAGE SQL AS $$SELECT 'untyped'$$", "42P13"),
    ("CREATE FUNCTION sqlean_missing_operand(text) RETURNS void LANGUAGE SQL "
     "AS $$SELECT sqlean_missing_fn('test', 'v' || $1)$$", "42883"),
    ("CREATE FUNCTION sqlean_page(a int, n int) RETURNS int LANGUAGE SQL "
     "AS $$SELECT a LIMIT n + 1 OFFSET sqlean_page.n::bigint$$", "00000"),
    ("CREATE FUNCTION sqlean_shadow(n int) RETURNS int LANGUAGE SQL "
     "AS $$SELECT n FROM generate_series(1, 5) g(n) LIMIT sqlean_shadow.n$$", "00000"),
    ("CREATE FUNCTION sqlean_tx() RETURNS void LANGUAGE SQL AS $$BEGIN; COMMIT$$", "00000"),
    ("CREATE FUNCTION sqlean_tx() RETURNS void LANGUAGE SQL AS $$SELECT 1; ROLLBACK$$", "00000"),
    ("CREATE FUNCTION sqlean_tx() RETURNS int LANGUAGE SQL AS $$COMMIT; SELECT 1$$", "00000"),
    ("CREATE FUNCTION sqlean_tx() RETURNS void LANGUAGE SQL BEGIN ATOMIC COMMIT; END", "0A000"),
    ("CREATE FUNCTION sqlean_values() RETURNS int LANGUAGE SQL AS $$VALUES (1), ('23')$$", "00000"),
    ("CREATE FUNCTION sqlean_values() RETURNS int LANGUAGE SQL AS $$VALUES (1), ('x')$$", "22P02"),
    ("CREATE FUNCTION sqlean_values() RETURNS int LANGUAGE SQL BEGIN ATOMIC VALUES ('x'), (2); END", "22P02"),
    ("CREATE FUNCTION sqlean_values() RETURNS void LANGUAGE SQL AS $$VALUES (1), ('2147483648')$$", "22003"),
    ("CREATE FUNCTION sqlean_default(a boolean DEFAULT 'yes') RETURNS boolean LANGUAGE SQL AS $$SELECT a$$", "00000"),
    ("CREATE FUNCTION sqlean_default(a int DEFAULT 'abc') RETURNS int RETURN a", "22P02"),
    ("CREATE FUNCTION sqlean_default(a int DEFAULT '2147483648') RETURNS int LANGUAGE SQL AS $$SELECT a$$", "22003"),
    ("CREATE FUNCTION sqlean_default(a int DEFAULT FALSE) RETURNS int LANGUAGE SQL ROWS 3 AS $$SELECT a$$", "42804"),
    ("CREATE FUNCTION sqlean_default(a int DEFAULT 1) RETURNS int LANGUAGE SQL ROWS 3 RETURN a", "22023"),
    ("CREATE FUNCTION sqlean_default(a int, b int DEFAULT a) RETURNS int RETURN a", "42703"),
    ("CREATE FUNCTION sqlean_cast(bigint) RETURNS int LANGUAGE SQL AS $$SELECT $1$$", "00000"),
    ("CREATE FUNCTION sqlean_cast(a int) RETURNS text RETURN a", "00000"),
    ("CREATE FUNCTION sqlean_cast(a numeric) RETURNS smallint BEGIN ATOMIC SELECT a; END", "00000"),
    ("CREATE FUNCTION sqlean_cast(a numeric[]) RETURNS int[] LANGUAGE SQL AS $$SELECT a$$", "00000"),
    ("CREATE FUNCTION sqlean_cast(OUT x int, OUT y text) LANGUAGE SQL AS $$SELECT 1::bigint, 2$$", "00000"),
    ("CREATE FUNCTION sqlean_cast() RETURNS boolean LANGUAGE SQL AS $$SELECT 1$$", "42P13"),
    ("CREATE FUNCTION sqlean_cast() RETURNS int LANGUAGE SQL AS $$SELECT false$$", "42P13"),
]


def control_comparisons(args, binary):
    # The numeric result rule needs all 30 directed pairs. The two Boolean
    # casts are explicit-only. String destinations use the I/O fallback.
    with connection(args) as pg:
        casts = native(pg, """
            WITH nums AS (SELECT unnest(ARRAY[20,21,23,700,701,1700]) AS id)
            SELECT (SELECT count(*) FROM pg_cast c JOIN nums a ON a.id = c.castsource
                    JOIN nums b ON b.id = c.casttarget WHERE a.id <> b.id AND c.castcontext IN ('a','i')),
                   (SELECT count(*) FROM pg_cast WHERE (castsource,casttarget) IN ((16,23),(23,16))
                    AND castcontext = 'e'),
                   (SELECT count(*) FROM pg_type WHERE oid IN (19,25,1042,1043) AND typcategory = 'S')
        """)
        assert casts == "30|2|4", casts
    sqls, wanted = map(list, zip(*CONTROL_CASES, strict=True))
    names = sorted({word for sql in sqls for word in re.findall(r"\bsqlean_\w+", sql)})
    states, records, catalog = creation_states(args, sqls, names)
    assert states == wanted, (states, wanted)
    with TemporaryDirectory() as directory:
        path = Path(directory) / "controls.json"
        path.write_text(json.dumps(catalog))
        for sql, state, record in zip(sqls, states, records, strict=True):
            result = checked_statement(binary, path, sql)["static"]
            if " WINDOW AS " in sql:
                assert result["profile"] == "sqlean-pg16-language-routines-v0.1", result
            else:
                assert result["stage"] == "sql-creation" and result["bodyAssurance"]["stage"] == "sql-body", result
            if state == "00000":
                assert result["status"] == "valid" and result["outputRoutine"] == record, (sql, result, record)
            else:
                assert result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + state, (sql, result)
        # An open inventory cannot establish absence. Exercise the exact same SQL.
        snapshot = catalog["languageRoutineState"]
        snapshot["closedTypes"] = False
        snapshot["visibleRelations"] = None
        snapshot["closedRoutines"].remove("sqlean_missing_fn")
        path.write_text(json.dumps(catalog))
        for case in [1, 4, 5]:
            result = checked_statement(binary, path, sqls[case])["static"]
            assert result["status"] == "unsupported", (sqls[case], result)
    return {"nativeComparisons": len(sqls), "openCatalogDeferrals": 3}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve()
    digest = hashlib.sha256(binary.read_bytes()).hexdigest()
    controls = control_comparisons(args, binary)
    templates = []
    commit, files, selected = select_definitions(definitions(), is_sql_routine, client_templates=templates)
    expanded, clients = client_bodies(args, templates)
    items = [entry[0] for entry in selected]
    for template in templates:
        path, line = template["source"], template["line"]
        # psql-conditional text has no independent raw server-statement ordinal.
        items.append((path, None, line, expanded[(path, line)]))
    with ThreadPoolExecutor(6) as pool:
        observations = list(pool.map(lambda item: replay(binary, item), items))
    rows, canonical = map(list, zip(*observations, strict=True))
    assert all(canonical), "a declaration lacks a typed canonical form"
    sqls = [entry[3] for entry in items] + canonical
    # Extra names only widen the native overload inventory. The checker
    # establishes each referenced name independently from the SQL AST.
    names = sorted({row["name"] for row in rows} |
                   {word.lower() for text in sqls for word in re.findall(r"\b([a-zA-Z_][a-zA-Z_0-9]*)\s*\(", text)})
    states, records, catalog = creation_states(args, sqls, names)
    registration = compare_creations(binary, sqls, states, records, catalog, rows)
    assert sum("initialCreationContract" in row for row in rows) == 90
    assert {t["name"] for t in catalog["tables"]} == SYSTEM_COLUMNS.keys()
    assert registration == {f"{form}/{status}": count for form in ("source", "canonical")
                            for status, count in (("valid", 255), ("invalid", 179))}, registration
    changes = []
    for row, form, source_state, canonical_state in zip(rows, canonical, states[:len(rows)], states[len(rows):], strict=True):
        row.update(canonicalSha256=hashlib.sha256(form.encode()).hexdigest(), nativeCreateSqlstate=source_state,
                   nativeCanonicalCreateSqlstate=canonical_state)
        if source_state != canonical_state:
            changes.append({"source": row["source"], "line": row["line"],
                            "sourceSqlstate": source_state, "canonicalSqlstate": canonical_state})
    for row, (_, begin, end, legacy) in zip(rows[:len(selected)], selected, strict=True):
        row.update(startChar=begin, endChar=end, originalStatement=legacy)
    for row, template in zip(rows[len(selected):], templates, strict=True):
        row.update(startChar=template["startChar"], endChar=template["endChar"], originalStatement=None,
                   psqlInput=template["kind"])
    original_rows = [r for r in rows if r["originalStatement"] is not None]
    assert len(original_rows) == 417 and len(files) == 286
    assert len(rows) == len({(r["source"], r["line"]) for r in rows})
    assert hashlib.sha256(binary.read_bytes()).hexdigest() == digest
    report = {"binarySha256": digest, "postgresCommit": commit, "sourceFiles": len(files), "clientExpansions": clients, "originalDefinitions": len(original_rows), "definitions": rows, "bodies": dict(Counter(r["body"] for r in rows)),
              "emptyCatalogContracts": dict(Counter(r["contract"] for r in rows)),
              "definitionReplay": {"serverVersion": "160015", "postgresSha256": hashlib.sha256(
                  (args.local_bin / "postgres").read_bytes()).hexdigest(), "driverSha256": hashlib.sha256(
                  Path(__file__).read_bytes()).hexdigest(),
                  "registrationControls": controls, "registrationCounts": registration, "registrationCatalog": catalog,
                  "environment": "Fresh initdb catalog, stock search path and check_function_bodies=on. "
                                 "Each CREATE is rolled back. Routine bodies are never invoked.",
                  "staticComparison": "The contract field preserves the separate body verdict when present. "
                                      "Initial creation checks and explicit registration use independent catalogs. "
                                      "Native CREATE resolves the destination schema and built-in relations.",
                  "sourceSqlstates": dict(sorted(Counter(r["nativeCreateSqlstate"] for r in rows).items())),
                  "canonicalSqlstates": dict(sorted(Counter(r["nativeCanonicalCreateSqlstate"] for r in rows).items())),
                  "contractAndNativeCreate": dict(sorted(Counter(
                      r["contract"] + "/" + r["nativeCreateSqlstate"] for r in rows).items())),
                  "differences": changes}}
    contexts = [r["familyContext"] for r in rows if "familyContext" in r]
    totals = Counter(c["policy"] for c in contexts)
    totals.update({k: sum(c[k] for c in contexts) for k in ("count", "admitted", "refused")})
    assert totals == dict(uniform=68, partitioned=22, count=678, admitted=621, refused=57), totals
    report["initialFamilyContexts"] = dict(totals)
    declaration_only = {(r["source"], r["originalStatement"]) for r in rows if r["body"] != "typed"}
    expected = {("contrib/amcheck/sql/check_btree.sql", 74),
                ("src/test/regress/sql/create_function_sql.sql", 141),
                ("src/test/regress/sql/create_function_sql.sql", 144)}
    assert declaration_only == expected and sum(r["body"] == "typed" for r in original_rows) == 414, declaration_only
    negative_states = {(r["source"], r["originalStatement"]): r["nativeCreateSqlstate"]
                       for r in rows if r["body"] == "declaration-only"}
    assert negative_states == {("contrib/amcheck/sql/check_btree.sql", 74): "42601",
                               ("src/test/regress/sql/create_function_sql.sql", 141): "42601",
                               ("src/test/regress/sql/create_function_sql.sql", 144): "42P13"}, negative_states
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(report, indent=2) + "\n")
    assert not changes, changes
    print(f"Conditional SQL body contexts: {dict(totals)}")
    print(f"SQL creation comparisons: {dict(registration)}")
    print(f"PostgreSQL 16.15 CREATE validated {len(rows)} source and {len(rows)} canonical forms: "
          f"{report['definitionReplay']['sourceSqlstates']}")
    print(f"{len(rows)} SQL routine declarations, {report['bodies']}, empty catalog {report['emptyCatalogContracts']}")


if __name__ == "__main__":
    main()
