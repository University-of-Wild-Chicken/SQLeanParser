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

from check_assurance_cli import EXE, ROOT
from check_create_schema_cli import native
from check_postgresql_cli import connection
from check_prepared_materialization_cli import canon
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
    return {"status":status, "profile":result.get("profile"),
            "diagnostic":result.get("diagnostic"), "evidence":result.get("evidence")}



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
            evidence.append({**template, "clientFirstLine":first,"clientLastLine":last,"clientSql":client,
                "clientSha256":hashlib.sha256(client.encode()).hexdigest(), "sourceFileSha256":hashlib.sha256(source.encode()).hexdigest(),
                "psqlVersion":version, "psqlInputs":inputs, "serverSql":sql, "serverSqlSha256":parsed["sqlSha256"],
                "body":parsed["body"],"sourceExecutionSqlstate":"00000","canonicalExecutionSqlstate":"00000",
                "canonicalSqlSha256":hashlib.sha256(canonical.encode()).hexdigest(), "emptyCatalogContract":static_result(args.binary,schema,item)})
    return evidence

def native_outcomes(args, forms, directory):
    from check_plpgsql_reductions_cli import FIXTURE, SOURCE, compile_tracer, digest

    library, hashes = compile_tracer(args.local_bin.resolve(), directory)
    lib = str(library).replace("'", "''")
    create_script = ["""SELECT current_setting('server_version_num'), current_setting('check_function_bodies');
        CREATE FUNCTION pg_temp.observe_create(q text) RETURNS text LANGUAGE plpgsql AS $fn$
        BEGIN EXECUTE q; RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $fn$;"""]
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
        for index, line in zip(create_ids, run(pg, create_script, "1"), strict=True):
            key, state = line.split("|")
            assert int(key) == index and re.fullmatch(r"[A-Z0-9]{5}", state), line
            output[index] = ("create", state, None)
        lines = iter(run(pg, compile_script, "0"))
        for index in inline_ids:
            key, body_hash = next(lines).split("|")
            assert int(key) == index and re.fullmatch(r"[a-f0-9]{64}", body_hash)
            key, state = next(lines).split()
            assert int(key) == index and re.fullmatch(r"[A-Z0-9]{5}", state), (index, state)
            output[index] = ("compileInline", state, body_hash)
        assert next(lines, None) is None
    assert all(output)
    return output, {"serverVersion": "160015", "postgresSha256": digest(args.local_bin / "postgres"),
                    "driverSha256": digest(Path(__file__)), "compilerSources": hashes, "plGrammarSha256": digest(SOURCE),
                    "compilerBridgeSha256": digest(FIXTURE / "trace_functions.c")}


def compare_definitions(args, items, rows, templates, pool, directory):
    sqls = [item[-1] for item in items] + [row["serverSql"] for row in templates]
    canonical = list(pool.map(lambda sql: canon(args.binary, sql), sqls))
    # This valid program would raise P0001 if an execution handler ran it.
    controls = ["DO $$BEGIN RAISE EXCEPTION 'compile-only sentinel'; END$$",
                "DO $$BEGIN IF true THEN; END$$"]
    results, metadata = native_outcomes(args, sqls + canonical + controls, directory)
    assert [state for _, state, _ in results[-2:]] == ["00000", "42601"], results[-2:]
    summary = {"create": Counter(), "compileInline": Counter()}
    canonical_summary = {"create": Counter(), "compileInline": Counter()}
    static_counts = {"create": Counter(), "compileInline": Counter()}
    differences = []
    for row, spelling, before, after in zip(rows + templates, canonical, results[:len(sqls)],
                                             results[len(sqls):-2], strict=True):
        kind, state, body_hash = before
        assert kind == after[0]
        row["nativeDefinition"] = {"stage": kind, "sourceSqlstate": state, "canonicalSqlstate": after[1],
                                   "canonicalSha256": hashlib.sha256(spelling.encode()).hexdigest()}
        if kind == "compileInline":
            row["nativeDefinition"].update(sourceBodySha256=body_hash, canonicalBodySha256=after[2])
        if state != after[1]:
            differences.append({"source": row["source"], "line": row["line"], **row["nativeDefinition"]})
        summary[kind][state] += 1
        canonical_summary[kind][after[1]] += 1
        static_counts[kind][row["emptyCatalogContract"]["status"] + "/" + state] += 1
    assert {kind: sum(counts.values()) for kind, counts in summary.items()} == {"create": 505, "compileInline": 82}
    return {**metadata, "sourceSqlstates": summary, "canonicalSqlstates": canonical_summary,
            "staticAndNative": static_counts, "differences": differences,
            "compileOnlyControls": [{"sql": sql, "sqlstate": result[1]}
                                    for sql, result in zip(controls, results[-2:], strict=True)],
            "environment": "Stock catalog with check_function_bodies=on. Each CREATE or inline compilation is "
                           "rolled back. The pinned PL compiler consumes the body from the server's raw DoStmt. "
                           "The two psql template execution controls are recorded separately."}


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
        for row, observation in zip(rows,static,strict=True):
            row["emptyCatalogContract"] = observation
        native_replay = compare_definitions(args, items, rows, templates, pool, Path(temp))
    assert hashlib.sha256(binary.read_bytes()).hexdigest() == digest
    for row, (_, begin, end, legacy) in zip(rows, selected, strict=True):
        row.update(startChar=begin,endChar=end,originalStatement=legacy)
    assert len(rows) == 585, len(rows)
    assert len(templates) == 2, templates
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
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps({"postgresCommit":commit,"sourceFiles":len(files),
            "binarySha256":digest,"nativeDefinitionReplay":native_replay,"originalPopulation":len(original),"psqlTemplateBodies":templates,"staticInput":{"tables":[]},"definitions":rows},indent=2)+"\n")
    assert not native_replay["differences"], native_replay["differences"]
    print("PostgreSQL 16.15 outcomes on original and canonical PL definitions:", native_replay["sourceSqlstates"])
    print(f"Static contracts on the explicit empty catalog: {dict(Counter(o['status'] for o in static))}.")
    print(f"{len(rows)} direct PL/pgSQL definitions and DO blocks in {len({r['source'] for r in rows})} of "
          f"{len(files)} pinned files. The original 560 contribute 558 ordinary typed bodies and two typed compiler rejections. "
          f"All 25 additional direct bodies have typed ASTs. Both additional psql templates expand to native-validated typed DO blocks. Direct outcomes {dict(Counter(r['body'] for r in rows))}.")


if __name__ == "__main__":
    main()
