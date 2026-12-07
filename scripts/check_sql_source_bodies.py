#!/usr/bin/env python3
"""Audit typed SQL-language routine bodies and their public static contracts."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess

from check_assurance_cli import EXE
from check_typed_raw_modes_cli import EXITS
from check_postgresql_cli import connection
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


def replay(binary, item):
    path, index, line, sql = item
    proc = subprocess.run([binary, "--postgres-typed"], input=sql, capture_output=True, text=True, timeout=45)
    report = json.loads(proc.stdout)
    status = report["status"]
    assert proc.returncode == EXITS[status] and not proc.stderr, (path, line, proc)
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
        canonical = item["canonical"]
        result = item["static"]
        stage = item.get("definitionBody", {}).get("stage")
    else:
        body, result, stage, canonical = "rejected", {"status": status}, None, None
    return {"source": path, "statement": index, "line": line, "sqlSha256": hashlib.sha256(sql.encode()).hexdigest(),
            "body": body, "contract": result["status"], "contractProfile": result.get("profile"),
            **({"definitionBody": stage} if stage else {}),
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


def creation_states(args, declarations):
    # The server receives source text as data. EXECUTE sends exactly the selected
    # CREATE to PostgreSQL, including its normal validator. Each attempt rolls back.
    setup = """SELECT current_setting('server_version_num'), current_setting('check_function_bodies');
        CREATE FUNCTION pg_temp.observe_sql_declaration(command text) RETURNS text LANGUAGE plpgsql AS $body$
        BEGIN EXECUTE command; RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $body$;"""
    script = [setup]
    for index, sql in enumerate(declarations):
        assert is_sql_routine(sql), (index, sql)
        encoded = sql.encode().hex()
        script.append(f"BEGIN; SELECT {index}, pg_temp.observe_sql_declaration("
                      f"convert_from(decode('{encoded}','hex'),'UTF8')); ROLLBACK;")
    with connection(args) as pg:
        result = subprocess.run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="\n".join(script),
                                text=True, capture_output=True, check=True, timeout=150)
    header, *lines = result.stdout.splitlines()
    assert header == "160015|on" and len(lines) == len(declarations), (header, len(lines), result.stderr)
    states = []
    for index, line in enumerate(lines):
        ordinal, state = line.split("|")
        assert int(ordinal) == index and re.fullmatch(r"[0-9A-Z]{5}", state), line
        states.append(state)
    return states


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve()
    digest = hashlib.sha256(binary.read_bytes()).hexdigest()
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
    states = creation_states(args, [entry[3] for entry in items] + canonical)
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
                  "environment": "Fresh initdb catalog, stock search path and check_function_bodies=on. "
                                 "Each CREATE is rolled back. Routine bodies are never invoked.",
                  "staticComparison": "Each SQLean result uses its reported contract profile with the CLI's empty "
                                      "table catalog. Native CREATE also resolves the destination schema and "
                                      "uses the cluster's built-in system relations.",
                  "sourceSqlstates": dict(sorted(Counter(r["nativeCreateSqlstate"] for r in rows).items())),
                  "canonicalSqlstates": dict(sorted(Counter(r["nativeCanonicalCreateSqlstate"] for r in rows).items())),
                  "contractAndNativeCreate": dict(sorted(Counter(
                      r["contract"] + "/" + r["nativeCreateSqlstate"] for r in rows).items())),
                  "differences": changes}}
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
    print(f"PostgreSQL 16.15 CREATE validated {len(rows)} source and {len(rows)} canonical forms: "
          f"{report['definitionReplay']['sourceSqlstates']}")
    print(f"{len(rows)} SQL routine declarations, {report['bodies']}, empty catalog {report['emptyCatalogContracts']}")


if __name__ == "__main__":
    main()
