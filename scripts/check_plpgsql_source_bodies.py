#!/usr/bin/env python3
"""Replay direct PL/pgSQL declarations in the vendored PostgreSQL SQL files."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import check_plpgsql_delayed_compilation_cli as delayed
from check_assurance_cli import EXE, ROOT
from check_create_schema_cli import native
from check_postgresql_cli import connection, sql_literal
from check_language_routines_cli import PROC_ROW, SNAPSHOT_SQL
from check_prepared_materialization_cli import canon
import check_initial_pl_bodies_cli as first_use
import check_initial_pl_inline_cli as inline
from extract_extended_type_corpus import sql_code
from extract_statement_corpus import statement_spans
from check_vendored_postgresql_cli import select_definitions

SOURCES = ROOT / "fixtures/statement_families/sources/postgres"
ROUTINE = re.compile(r"^CREATE\s+(?:OR\s+REPLACE\s+)?(?:FUNCTION|PROCEDURE)\b", re.I)
LANGUAGE = re.compile(r"""\s*(?:"((?:""|[^"])*)"|'((?:''|[^'])*)'|([\w$]+))""")
TYPED_BODY = re.compile(r"SQLean\.Advanced\.(?:Statement\.doBlock|RoutineBody\.plpgsql)\b")
# PostgreSQL's plpgsql.sql deliberately contains these invalid embedded SQL statements.
INVALID_SQL = {("src/test/regress/sql/plpgsql.sql", 422), ("src/test/regress/sql/plpgsql.sql", 423)}


def is_plpgsql(sql):
    code = sql_code(sql)
    routine = ROUTINE.match(code)
    if not routine and not re.match(r"^DO\b", code, re.I):
        return False
    languages = []
    for word in re.finditer(r"\blanguage\b", code, re.I):
        match = LANGUAGE.match(sql, word.end())
        if match:
            identifier, string, bare = match.groups()
            languages.append(identifier.replace('""','"') if identifier is not None else
                             string.replace("''","'") if string is not None else bare.lower())
    return "plpgsql" in languages or (not routine and not languages)


def definitions():
    """Preserve the original 560 source/ordinal pairs used by the native tests."""
    for path in sorted(SOURCES.rglob("*.sql")):
        text = path.read_text()
        for index, (start, end) in enumerate(statement_spans(text), 1):
            sql = text[start:end]
            if is_plpgsql(sql):
                yield (str(path.relative_to(SOURCES)), index, 1 + text.count("\n", 0, start), sql)


def complete_definitions(client_templates=None):
    return select_definitions(definitions(), is_plpgsql, client_templates=client_templates)


def replay(binary, item):
    path, index, line, sql = item
    result = subprocess.run([binary, "--ast"], input=sql, text=True, capture_output=True, timeout=45)
    # Remove repr strings so a constructor-like token in a body literal cannot count as a typed subtree.
    ast = re.sub(r'"(?:\\.|[^"\\])*"', '""', result.stdout)
    rejected_child = re.search(r"SQLean\.Advanced\.(?:PLSQLStatement\.rejectedSQL|PLProgram\.rejectedForQuery)\b",ast)
    status = "typed-body-rejection" if result.returncode == 0 and rejected_child and TYPED_BODY.search(ast) else (
        "typed" if result.returncode == 0 and TYPED_BODY.search(ast) else (
        "untyped" if result.returncode == 0 else "rejected"))
    return {"source": path, "statement": index, "line": line, "sqlSha256": hashlib.sha256(sql.encode()).hexdigest(),
            "body": status, **({"parseError": result.stderr.strip()} if result.returncode else {})}


def static_result(binary, schema, item):
    sql = item[-1]
    p = subprocess.run([binary,"--assurance","contract","--schema",schema], input=sql,
                       text=True, capture_output=True,timeout=60)
    if not p.stdout.strip():
        if p.returncode == 1 and p.stderr.startswith("parse error:"):
            return {"status":"invalid","profile":None,"diagnostic":{"code":"input.parse","message":p.stderr.strip()},"evidence":"none"}
        raise RuntimeError((item[0:3],p.returncode,p.stderr))
    result = json.loads(p.stdout)
    status = result["status"]
    assert {"valid":0,"invalid":1,"unsupported":3,"inconclusive":4}[status] == p.returncode, (p.stdout,p.stderr)
    body = {key: result.get(key) for key in ("status", "profile", "diagnostic", "evidence")}
    if "backendPolling" in result:
        assert status == "valid" and result["externalConditions"]
        body.update(backendPolling=result["backendPolling"], externalConditions=result["externalConditions"])
    if "polymorphicReturn" in result:
        assert status == "valid" and "staticContract" not in result, (item[:3], result)
        body["polymorphicReturn"] = result["polymorphicReturn"]
    if "recordAlternatives" in result:
        assert status == "valid" and "staticContract" not in result, (item[:3], result)
        body["recordAlternatives"] = result["recordAlternatives"]
    if "bodyLookup" in result:
        # The inline checker retains its prerequisites after a stock lookup.
        # Keep the solved first use out of the deferred obligation count.
        lookup = result["bodyLookup"]
        kind, state = {"cast-target": ("query-type-limit", "42704"),
                       "range-argument": ("range-argument", "42883"),
                       "named-argument": ("named-lookup", "42883")}[lookup["rule"]]
        assert status == "invalid" and result["diagnostic"]["code"] == "postgresql." + state
        assert result["stage"] == lookup["stage"] == "plpgsql-first-use" and result["externalConditions"]
        assert result["staticContract"]["kind"] == kind and lookup["registration"] is None
        body.update(bodyLookup=lookup, prerequisites=result["staticContract"])
    elif "bodyContext" in result:
        from plpgsql_body_context import symbolic_body
        prior = symbolic_body(result)
        body.update(bodyContext=result["bodyContext"], prerequisites=prior["staticContract"],
                    externalConditions=result["externalConditions"])
    elif "staticContract" in result:
        contract = result["staticContract"]
        assert status == "unsupported" and isinstance(contract.get("kind"), str) and contract["kind"], item[:3]
        # This is a conditional judgment. Count it independently from a
        # solved invocation, and keep the source and rule bound together.
        body["staticContract"] = contract
    if ROUTINE.match(sql_code(sql)):
        assert result.get("stage") == "plpgsql-body", (item[:3], result)
        # A body refusal at invocation must never become a CREATE refusal.
        typed = checked_statement(binary, schema, sql)
        static = typed["static"]
        creation = result.pop("creationAssurance")
        from check_plpgsql_creation_actions_cli import inspect_creation
        if "plpgsqlSignatureAction" in creation:
            from check_plpgsql_signature_actions_cli import inspect_action
            inspect_action(creation)
            assert creation["plpgsqlSignatureAction"]["routine"] == typed["ast"]["routine"]["definition"]["name"]
        else:
            assert inspect_creation(creation)["name"] == typed["ast"]["routine"]["definition"]["name"], creation
        assert static == {**creation, "bodyAssurance": result}, (item[:3], static, result)
        body["stage"] = result["stage"]
        body["creationAssurance"] = creation
        body["name"] = typed["ast"]["routine"]["definition"]["name"]
    return body


def verify_conditional(binary, schema, item, result):
    """Every deferred direct definition needs a specific callable or inline judgment."""
    if result["status"] != "unsupported":
        return
    fact = result["staticContract"]
    assert fact["stage"] and fact["conditions"] and fact["obligations"], item[:3]
    assert fact.get("invocation", "unresolved") == "unresolved" and "registration" not in fact, item[:3]
    first = checked_statement(binary, schema, item[-1])
    for text in (item[-1], first["canonical"]):
        parsed = first if text == item[-1] else checked_statement(binary, schema, text)
        assert parsed["ast"] == first["ast"] and parsed["canonical"] == first["canonical"], item[:3]
        body = parsed["static"].get("bodyAssurance", parsed["static"])
        assert body["status"] == "unsupported" and body["staticContract"] == fact, item[:3]
        checked = subprocess.run([binary, "--assurance", "checked", "--schema", schema], input=text,
                                 text=True, capture_output=True, timeout=60)
        answer = json.loads(checked.stdout)
        assert checked.returncode == 3 and answer["status"] == "unsupported" and answer["evidence"] == "none", item[:3]
        assert answer["diagnostic"]["code"] == result["diagnostic"]["code"], item[:3]
        assert answer["staticContract"] == fact, item[:3]


def checked_statement(binary, schema, sql):
    parsed = subprocess.run([binary, "--postgres-typed", "--schema", schema], input=sql, text=True,
                            capture_output=True, check=True, timeout=60)
    statement, = json.loads(parsed.stdout)["statements"]
    return statement


def compare_initial(args, rows, sources, canonical, pool):
    """Measure initial invocations independently of the explicit schema policy.

    Only the pinned additions may invoke a function or execute a DO block.
    The two template bodies have a separate client environment.
    """
    def initial(sql):
        result = first_use.command(args.binary, sql, ["--assurance", "contract"])
        rejection = None
        if result.get("stage") == inline.STAGE:
            rejection = inline.rejection(args.binary, sql, result)
            result = result["bodyAssurance"]
        fields = ("status", "profile", "diagnostic", "evidence", "stage", "externalConditions", "independentBody",
                  "stockRelation", "compileFailure", "conditionalEntry", "signatureEntry", "compositeReturn",
                  "argumentEntry", "installedBody", "directContract", "invocationAssurance")
        body = {key: result[key] for key in fields if key in result}
        if creation := result.get("creationAssurance"):
            body["creationAssurance"] = {"stage": creation["stage"], "status": creation["status"]}
        return body, rejection
    pairs = [(s, c + ";") for s, c in zip(sources, canonical, strict=True)]
    forms = iter(pool.map(initial, [text for pair in pairs for text in pair]))
    with connection(args) as pg:
        assert native(pg, first_use.CLEAN) == "t", "unexpected native environment"
        for row, (sql, rendered) in zip(rows, pairs, strict=True):
            for form in ("source", "canonical"):
                body, rejection = next(forms)
                if "compileFailure" in body:
                    delayed.prior_entry((row["source"], row["line"]), body)
                row.setdefault("initialBodyContract", {})[form] = body
                if rejection:
                    row.setdefault("initialInlineRejection", {})[form] = rejection
            key = row["sqlSha256"]
            assert first_use.sha(sql) == key
            if key in first_use.ALL:
                row["initialBodyReplay"] = first_use.compare_pair(pg, sql, rendered)
    inline.check_replay(rows)
    return first_use.check_replay(rows, require_signatures=True, require_composites=True,
                                  require_arguments=True, require_installed=True)


def language_catalog(snapshot, names):
    state = json.loads(snapshot)
    assert state["temporarySchema"] in state["schemas"]
    state.update(closedLanguages=["plpgsql"], closedRoutines=names, absentInternal=[], absentLibraries=[])
    state["libraries"] = state["libraries"] or []
    return {"languageRoutineState": state, "tables": []}


CLIENT_LINES = {
    ("src/test/modules/test_extensions/sql/test_extensions.sql", 56): (54, 62),
    ("src/test/regress/sql/largeobject.sql", 141): (135, 141),
}


def client_bodies(args, templates, schema):
    evidence = []
    assert {(r["source"],r["line"]) for r in templates} == CLIENT_LINES.keys()
    with connection(args) as pg, TemporaryDirectory() as build_dir:
        assert native(pg,"SHOW server_version_num") == "160015"
        version = subprocess.check_output([pg[0],"--version"],text=True).strip()
        assert re.match(r"^psql \(PostgreSQL\) 16\.15\b",version), version
        native(pg,"CREATE TABLE lotest_stash_values(loid oid); "
                  "INSERT INTO lotest_stash_values SELECT lo_from_bytea(0,decode('41','hex'))")
        for template in templates:
            path,line = template["source"],template["line"]
            first,last = CLIENT_LINES[path,line]
            source = (SOURCES/path).read_text()
            candidate = source[template["startChar"]:template["endChar"]]
            assert hashlib.sha256(candidate.encode()).hexdigest() == template["sqlSha256"]
            client = "".join(source.splitlines(keepends=True)[first-1:last])
            # The missing path in this freshly allocated directory exercises the upstream handler.
            p = subprocess.run([*pg,"-XqAt","-e","-v","ON_ERROR_STOP=1","-v","abs_builddir="+build_dir],
                               input=client,text=True,capture_output=True,check=True,timeout=30)
            sent = re.search(r"(?ims)^do\s.*;\s*\Z",p.stdout)
            assert sent, (path,p.stdout,p.stderr)
            sql = sent.group().rstrip()
            canonical = canon(args.binary,sql)
            if path.endswith("largeobject.sql"):
                assert "could not open file, as expected" in p.stderr, p.stderr
                inputs = {"abs_builddir":build_dir}
            else:
                backend = re.search(r"(?m)^\s*'(\d+)'\s*$",sql)
                assert backend, sql
                inputs = {"oldpid":backend.group(1)}
            native(pg,canonical)
            item = (path,None,line,sql)
            parsed = replay(args.binary,item)
            assert parsed["body"] == "typed", (path,sql,parsed)
            contract = static_result(args.binary, schema, item)
            if "oldpid" in inputs:
                assert contract["status"] == "valid" and contract["backendPolling"] == dict(
                    stage="inline-entry", pid=int(inputs["oldpid"]), counter="c", initial=0, maxClears=2147483647,
                    overflowSqlstate="22003", refresh="pg_stat_clear_snapshot")
                assert static_result(args.binary, schema, (path, None, line, canonical)) == contract
            evidence.append({**template, "clientFirstLine":first,"clientLastLine":last,"clientSql":client,
                "clientSha256":hashlib.sha256(client.encode()).hexdigest(), "sourceFileSha256":hashlib.sha256(source.encode()).hexdigest(),
                "psqlVersion":version, "psqlInputs":inputs, "serverSql":sql, "serverSqlSha256":parsed["sqlSha256"],
                "body":parsed["body"],"sourceExecutionSqlstate":"00000","canonicalExecutionSqlstate":"00000",
                "canonicalSql":canonical, "canonicalSqlSha256":hashlib.sha256(canonical.encode()).hexdigest(),
                "emptyCatalogContract":contract})
    return evidence

def native_outcomes(args, forms, directory, names):
    from check_plpgsql_reductions_cli import FIXTURE, SOURCE, compile_tracer, digest

    library, hashes = compile_tracer(args.local_bin.resolve(), directory)
    lib = str(library).replace("'", "''")
    # Obtain every overload of each candidate and the concrete temporary
    # namespace in the same backend as the native CREATE transactions.
    values = ",".join(map(sql_literal, names))
    snapshot = SNAPSHOT_SQL.format(existing=f"p.proname IN ({values})")
    create_script = [f"""SELECT current_setting('server_version_num'), current_setting('check_function_bodies');
        CREATE FUNCTION pg_temp.observe_create(q text) RETURNS text LANGUAGE plpgsql AS $fn$
        BEGIN
          BEGIN
            EXECUTE q;
          EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE || '|';
          END;
          RETURN '00000|' || (SELECT encode(convert_to(details::text, 'UTF8'), 'hex') FROM (
            {PROC_ROW} WHERE NOT EXISTS
              (SELECT 1 FROM before_create old WHERE old.oid=p.oid AND old.version=p.xmin)
          ) AS added(details));
        END $fn$;
        CREATE TEMP TABLE before_create AS SELECT oid, xmin AS version FROM pg_proc;
        CREATE UNIQUE INDEX ON before_create(oid);
        {snapshot};"""]
    compile_script = [f"""SELECT current_setting('server_version_num'), current_setting('check_function_bodies');
        CREATE FUNCTION pg_temp.do_source(text) RETURNS text AS '{lib}','sqlean_pl_do_source' LANGUAGE C STRICT;
        CREATE FUNCTION pg_temp.compile_inline(text) RETURNS void AS '{lib}','sqlean_pl_compile' LANGUAGE C STRICT;"""]
    create_ids, inline_ids = [], []
    # SQL definitions are passed to the stock validator. A separate backend loads
    # the instrumented PL compiler and extracts DO's source with the stock raw parser.
    # Calling this compiler never invokes plpgsql_exec_function.
    for index, sql in enumerate(forms):
        assert is_plpgsql(sql), sql
        source = f"convert_from(decode('{sql.encode().hex()}','hex'),'UTF8')"
        if ROUTINE.match(sql_code(sql)):
            create_ids.append(index)
            create_script.append(f"BEGIN; SELECT {index}, pg_temp.observe_create({source}); ROLLBACK;")
        else:
            inline_ids.append(index)
            compile_script.extend([
                "BEGIN;",
                f"SELECT {index}, encode(sha256(convert_to(pg_temp.do_source({source}),'UTF8')),'hex');",
                f"SELECT pg_temp.compile_inline(pg_temp.do_source({source})) \\g /dev/null",
                f"\\echo {index} :SQLSTATE",
                "ROLLBACK;",
            ])
    def run(pg, commands, stop):
        result = subprocess.run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=" + stop, "-v", "VERBOSITY=terse"],
                                input="\n".join(commands), text=True, capture_output=True, timeout=180, check=True)
        head, *lines = result.stdout.splitlines()
        assert head == "160015|on", (head, result.stderr)
        return lines
    output = [None] * len(forms)
    with connection(args) as pg:
        snapshot, *creations = run(pg, create_script, "1")
        catalog = language_catalog(snapshot, names)
        for index, line in zip(create_ids, creations, strict=True):
            key, state, stored = line.split("|")
            assert int(key) == index and re.fullmatch(r"[A-Z0-9]{5}", state), line
            assert bool(stored) == (state == "00000")
            output[index] = ("create", state, json.loads(bytes.fromhex(stored)) if stored else None)
        lines = iter(run(pg, compile_script, "0"))
        for index in inline_ids:
            key, body_hash = next(lines).split("|")
            assert int(key) == index and re.fullmatch(r"[a-f0-9]{64}", body_hash)
            key, state = next(lines).split()
            assert int(key) == index and re.fullmatch(r"[A-Z0-9]{5}", state), (index, state)
            output[index] = ("compileInline", state, body_hash)
        assert next(lines, None) is None
    assert all(output)
    return output, catalog, {"serverVersion": "160015", "postgresSha256": digest(args.local_bin / "postgres"),
                    "driverSha256": digest(Path(__file__)), "compilerSources": hashes, "plGrammarSha256": digest(SOURCE),
                    "compilerBridgeSha256": digest(FIXTURE / "trace_functions.c")}


REGISTRATION_BASELINE = ROOT / "fixtures/statement_families/plpgsql-creation-baseline.tsv"
REGISTRATION_SHA256 = "fe36488dfdb1703e9032a1ff1555ab964a20f3802be27d2b25d6a859e3654cf2"


def check_registration_preservation(rows):
    """An aggregate gain cannot waive loss of an older decision on either spelling."""
    raw = REGISTRATION_BASELINE.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == REGISTRATION_SHA256, "PL/pgSQL creation baseline changed"
    previous = {}
    for line in raw.decode().splitlines():
        if line.startswith("#"):
            continue
        digest, status, count = line.split("\t")
        assert digest not in previous and status in ("valid", "invalid", "unsupported"), line
        previous[digest] = status, int(count)
    registrations = [row for row in rows if "creationContracts" in row]
    assert Counter(r["sqlSha256"] for r in registrations) == {k: v[1] for k, v in previous.items()}
    preserved = gained = 0
    for row in registrations:
        status, _ = previous[row["sqlSha256"]]
        now = row["creationContracts"]
        if status == "unsupported":
            gained += all(now[f]["status"] != status for f in ("source", "canonical"))
        else:
            assert all(now[f]["status"] == status for f in ("source", "canonical")), (
                row["source"], row["line"], status, now)
            preserved += 1
    assert preserved == 211
    return {"baselineSha256": REGISTRATION_SHA256, "inputs": len(registrations),
            "distinctSql": len(previous), "preservedDecisions": preserved, "newDecisions": gained}


def compare_definitions(args, items, rows, templates, pool, directory):
    sqls = [item[-1] for item in items] + [row["serverSql"] for row in templates]
    canonical = list(pool.map(lambda sql: canon(args.binary, sql), sqls))
    # This valid program would raise P0001 if an execution handler ran it.
    controls = ["DO $$BEGIN RAISE EXCEPTION 'compile-only sentinel'; END$$",
                "DO $$BEGIN IF true THEN; END$$"]
    names = sorted({row["emptyCatalogContract"]["name"] for row in rows if "name" in row["emptyCatalogContract"]})
    results, catalog, metadata = native_outcomes(args, sqls + canonical + controls, directory, names)
    schema = directory / "creation.json"
    schema.write_text(json.dumps(catalog))
    def registration(sql):
        report = checked_statement(args.binary, schema, sql)["static"]
        return report if ROUTINE.match(sql_code(sql)) else report["inlineCompilation"]
    observed = list(pool.map(registration, sqls + canonical))
    counts, body_vs_create = Counter(), Counter()
    metadata.update(registrationCatalog=catalog, registrationCounts=counts, bodyVsRegistration=body_vs_create)
    assert [state for _, state, _ in results[-2:]] == ["00000", "42601"], results[-2:]
    inline_counts = Counter()
    metadata["inlineCompilationCounts"] = inline_counts
    summary = {"create": Counter(), "compileInline": Counter()}
    canonical_summary = {"create": Counter(), "compileInline": Counter()}
    static_counts = {"create": Counter(), "compileInline": Counter()}
    differences = []
    for row, spelling, before, after, cert, rendered in zip(
            rows + templates, canonical, results[:len(sqls)], results[len(sqls):-2],
            observed[:len(sqls)], observed[len(sqls):], strict=True):
        kind, state, body_hash = before
        assert kind == after[0]
        row["nativeDefinition"] = {"stage": kind, "sourceSqlstate": state, "canonicalSqlstate": after[1],
                                   "canonicalSha256": hashlib.sha256(spelling.encode()).hexdigest()}
        if kind == "compileInline":
            row["nativeDefinition"].update(sourceBodySha256=body_hash, canonicalBodySha256=after[2])
            for form, report, outcome in [("source", cert, before), ("canonical", rendered, after)]:
                assert report["stage"] == "plpgsql-inline-compilation", report
                assert hashlib.sha256(report["source"].encode()).hexdigest() == outcome[2], (row, report)
                status = report["status"]
                if status == "valid":
                    assert outcome[1] == "00000", (row, report)
                elif status == "invalid":
                    assert outcome[1] != "00000" and report["diagnostic"]["code"] == "postgresql." + outcome[1], (row, report)
                else:
                    assert status == "unsupported", report
                row.setdefault("inlineCompilation", {})[form] = {"status": status, "diagnostic": report.get("diagnostic")}
                inline_counts[form + "/" + status] += 1
        else:
            assert cert["status"] == rendered["status"], (row["source"], row["line"], cert, rendered)
            body_vs_create[row["emptyCatalogContract"]["status"] + "/" + cert["status"]] += 1
            for form, result, outcome in [("source", cert, before), ("canonical", rendered, after)]:
                assert result["stage"] == "plpgsql-creation" and result["bodyAssurance"]["stage"] == "plpgsql-body", result
                status = result["status"]
                report = {"status": status, "diagnostic": result.get("diagnostic")}
                if status == "valid":
                    assert outcome[1] == "00000" and result["outputRoutine"] == outcome[2], (row, result, outcome)
                    report["matchedProcRow"] = outcome[2]
                elif status == "invalid":
                    assert outcome[1] != "00000" and result["diagnostic"]["code"] == "postgresql." + outcome[1], (row, result, outcome)
                else:
                    assert status == "unsupported", result
                row.setdefault("creationContracts", {})[form] = report
                counts[form + "/" + status] += 1
        if state != after[1]:
            differences.append({"source": row["source"], "line": row["line"], **row["nativeDefinition"]})
        summary[kind][state] += 1
        canonical_summary[kind][after[1]] += 1
        static_counts[kind][row["emptyCatalogContract"]["status"] + "/" + state] += 1
    assert {kind: sum(counts.values()) for kind, counts in summary.items()} == {"create": 505, "compileInline": 82}
    # A classifier that returns only unsupported would agree vacuously. Protect
    # the registration coverage reached on this exact pinned source population.
    metadata["registrationComparison"] = check_registration_preservation(rows + templates)
    assert counts == {f"{form}/{status}": count for form in ("source", "canonical")
                      for status, count in (("valid", 437), ("invalid", 68))}, counts
    assert body_vs_create["invalid/valid"] > 0, body_vs_create
    assert inline_counts == {f"{form}/{status}": count for form in ("source", "canonical")
                             for status, count in (("valid", 74), ("invalid", 8))}, inline_counts
    print("DO compilation decisions compared with the native inline compiler", dict(inline_counts))
    initial = compare_initial(args, rows, sqls[:len(rows)], canonical[:len(rows)], pool)
    return {**metadata, "sourceSqlstates": summary, "canonicalSqlstates": canonical_summary,
            "emptyBodyAndNativeCreation": static_counts["create"],
            "emptyInlineAndNativeCompilation": static_counts["compileInline"], "differences": differences,
            "compileOnlyControls": [{"sql": sql, "sqlstate": result[1]}
                                    for sql, result in zip(controls, results[-2:], strict=True)],
            "environment": "Stock catalog with check_function_bodies=on. Each CREATE or inline compilation is "
                           "rolled back. The pinned PL compiler consumes the body from the server's raw DoStmt. "
                           "The two psql template execution controls are recorded separately."}, initial


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    templates = []
    commit, files, selected = complete_definitions(templates)
    items = [item for item, _, _, _ in selected]
    binary = args.binary.resolve()
    digest = hashlib.sha256(binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as temp, ThreadPoolExecutor(max_workers=6) as pool:
        schema = Path(temp)/"catalog.json"
        schema.write_text('{"tables":[]}\n')
        templates = client_bodies(args,templates,schema)
        rows = list(pool.map(lambda item: replay(binary, item), items))
        static = list(pool.map(lambda item: static_result(binary,schema,item),items))
        # Templates have independent psql expansions. Only the direct inputs
        # participate in this comparison of conditional judgments.
        list(pool.map(lambda item, result: verify_conditional(binary, schema, item, result), items, static))
        for row, observation in zip(rows,static,strict=True):
            row["emptyCatalogContract"] = observation
        native_replay, initial = compare_definitions(args, items, rows, templates, pool, Path(temp))
    assert hashlib.sha256(binary.read_bytes()).hexdigest() == digest
    for row, (_, begin, end, legacy) in zip(rows, selected, strict=True):
        row.update(startChar=begin,endChar=end,originalStatement=legacy)
    assert len(rows) == 585, len(rows)
    assert len(templates) == 2, templates
    # Bind the separately checked ordinary-role pg_proc projections to
    # these same source strings. The body replay below counts invocation.
    actions = sorted((r["sqlSha256"], registration["staticContract"]["effect"]["registration"])
                     for r in rows if (registration := r["emptyCatalogContract"].get("creationAssurance"))
                     and "staticContract" in registration)
    # Eleven of the accepted definitions occur twice in upstream sources.
    assert len(actions) == 436 and len({key for key, _ in actions}) == 425
    assert hashlib.sha256(json.dumps(actions, separators=(",", ":")).encode()).hexdigest() == (
        "98212cd7d5d0c233a1df890d66f8da86315198611b6c58a2fa49db6e3bbe4b3b"), "PL/pgSQL creation actions changed"
    # The remaining declarations are unique. Match their actual spellings
    # to the audited corpus before comparing signatures and SQLSTATEs.
    from check_plpgsql_signature_actions_cli import INDICES, NATIVE, inspect_action, native_digest
    from check_select_dependencies_cli import corpus
    texts = corpus()
    by_text = {texts[i].strip().removesuffix(";").strip(): i for i in INDICES}
    observed = []
    for item, row in zip(items, rows, strict=True):
        registration = row["emptyCatalogContract"].get("creationAssurance", {})
        if "plpgsqlSignatureAction" in registration:
            i = by_text[item[-1].strip().removesuffix(";").strip()]
            observed.append((i, inspect_action(registration, i)))
    observed.sort(key=lambda pair: pair[0])
    assert [i for i, _ in observed] == INDICES and native_digest(observed) == NATIVE, observed
    original = {(r["source"],r["originalStatement"]):r for r in rows if r["originalStatement"] is not None}
    assert len(original) == 560
    for r in rows:
        expected = "typed-body-rejection" if (r["source"],r["originalStatement"]) in INVALID_SQL else "typed"
        assert r["body"] == expected, (r,expected)
        if expected == "typed-body-rejection":
            outcome = r["emptyCatalogContract"]
            assert (outcome["status"],outcome["diagnostic"]["code"]) == ("invalid","postgresql.42601"), r
            assert r["nativeDefinition"]["sourceSqlstate"] == r["nativeDefinition"]["canonicalSqlstate"] == "42601", r
    assert all(k in original for k in INVALID_SQL)
    conditional = Counter(r["emptyCatalogContract"]["staticContract"]["kind"]
                          for r in rows if "staticContract" in r["emptyCatalogContract"])
    print("Direct PL/pgSQL conditional judgments on the explicit empty schema", dict(conditional))
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps({"postgresCommit":commit,"sourceFiles":len(files),
            "binarySha256":digest,"nativeDefinitionReplay":native_replay,"initialBodyCounts":initial,
            "emptySchemaConditions":conditional,
            "originalPopulation":len(original),"psqlTemplateBodies":templates,"staticInput":{"tables":[]},"definitions":rows},indent=2)+"\n")
    assert not native_replay["differences"], native_replay["differences"]
    print("PostgreSQL 16.15 outcomes on original and canonical PL definitions:", native_replay["sourceSqlstates"])
    print("Registration contracts against the native creation catalog:", dict(native_replay["registrationCounts"]))
    print(f"Body and DO contracts on the explicit empty catalog: {dict(Counter(o['status'] for o in static))}.")
    print("Initial PL/pgSQL body judgments including conditional entries", dict(initial))
    print(f"{len(rows)} direct PL/pgSQL definitions and DO blocks in {len({r['source'] for r in rows})} of "
          f"{len(files)} pinned files. The original 560 contribute 558 ordinary typed bodies and two typed compiler rejections. "
          f"All 25 additional direct bodies have typed ASTs. Both additional psql templates expand to native-validated typed DO blocks. Direct outcomes {dict(Counter(r['body'] for r in rows))}.")


if __name__ == "__main__":
    main()
