#!/usr/bin/env python3
"""Bind pinned regression FROM calls to their actual PostgreSQL 16.15 module signatures."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_language_routines_cli import PROC_ROW, SNAPSHOT_SQL
from check_plpgsql_source_bodies import checked_statement, language_catalog
from check_postgresql_grammar_cli import COMMIT
from check_postgresql_raw_actions_cli import digest
from check_table_functions_cli import ROOT, entry, connection, invoke, native
from check_vendored_postgresql_cli import vendored_sources

SOURCE = ROOT / "fixtures/postgresql_table_functions"
HASHES = {
    "test_regex--1.0.sql": "adc41f4cc11a4d7168e18618e4ecc8723a5860554f7a796b239ca0c5c18a99e7",
    "test_regex.c": "66dba72266f1239b453502f6655b8f547ee9b31131afcc9674bd1660bca051a5",
    "test_predtest--1.0.sql": "e0623f6f9321318f9b106a478f95783420daa8a0ccc975e393654c7b1226269d",
    "test_predtest.c": "81284ab96cc235f6198e30327830271d492a7bed0301495f9a79d4f422b19536",
}
MODULES = ("test_regex", "test_predtest")
PL_NAME = "check_estimated_rows"
EXPECTED = {"test_regex": 659, "test_predtest": 74, PL_NAME: 155}
DESCRIBE = """SELECT jsonb_build_array(substring(r.ev_action::text FROM ':funcid ([0-9]+)')::int,
    (SELECT jsonb_agg(jsonb_build_array(a.attname, t.typname, a.atttypmod, c.collname) ORDER BY a.attnum)
     FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid
     LEFT JOIN pg_collation c ON c.oid=a.attcollation
     WHERE a.attrelid=r.ev_class AND a.attnum>0 AND NOT a.attisdropped))
    FROM pg_rewrite r WHERE r.ev_class='pg_temp.module_probe'::regclass AND r.rulename='_RETURN';"""


def install(pg, binaries, work):
    headers = binaries.parents[3] / "include/postgresql/16/server"
    if not (headers / "postgres.h").is_file():
        headers = Path(subprocess.check_output([binaries / "pg_config", "--includedir-server"], text=True).strip())
    for filename, expected in HASHES.items():
        assert digest(SOURCE / filename) == expected, filename
    for module in MODULES:
        library = work / (module + ".so")
        subprocess.run(["cc", "-fPIC", "-shared", "-I", headers, SOURCE / (module + ".c"),
                        "-o", library], check=True)
        script = (SOURCE / (module + "--1.0.sql")).read_text()
        sql = script[script.index("CREATE FUNCTION "):].replace("MODULE_PATHNAME", str(library).replace("'", "''"))
        native(pg, sql)


def install_pl(pg, work, binary, sql):
    """Read the RETURNS TABLE descriptor from the independently verified creation row."""
    snapshot_sql = SNAPSHOT_SQL.format(existing=f"p.proname='{PL_NAME}'")
    snapshot, stored = native(pg, f"""CREATE TEMP TABLE activate_temp_namespace ();
        {snapshot_sql};
        {sql.rstrip(';')};
        {PROC_ROW} WHERE n.nspname='public' AND p.proname='{PL_NAME}';""").splitlines()
    path = work / "creation.json"
    path.write_text(json.dumps(language_catalog(snapshot, [PL_NAME])))
    result = checked_statement(binary, path, sql)["static"]
    assert result["stage"] == "plpgsql-creation" and result["status"] == "valid", result
    row = result["outputRoutine"]
    assert row == json.loads(stored) and row["setResult"]
    layout = row["parameterLayout"]
    assert layout["modes"] == ["i", "t", "t"] and layout["allTypes"] == [25, 23, 23]
    return entry(row["name"], ["text"], "composite",
                 columns=[{"name": n, "type": "integer"} for n in row["argumentNames"][1:]])


def inputs(report):
    # Identify candidates by the upstream source and invocation, never by the
    # previous outcome. Recheck the original bytes before sending each query.
    filenames = {f"src/test/modules/{n}/sql/{n}.sql": n for n in MODULES}
    filenames["src/test/regress/sql/stats_ext.sql"] = PL_NAME
    files = {name: path.read_text() for name, path, _ in vendored_sources() if name in filenames}
    assert files.keys() == filenames.keys()
    cases, definitions = [], []
    for row in report["rows"]:
        for name, line, begin, end in row["locations"]:
            if name not in filenames:
                continue
            sql = files[name][begin:end]
            module = filenames[name]
            if not re.search(rf"(?i)\b{module}\s*\(", sql):
                continue
            assert sql == row["sql"], (name, line)
            if module == PL_NAME and row["nativeNodeOrState"] == "CreateFunctionStmt":
                definitions.append(sql)
                break
            assert row["nativeNodeOrState"] == "SelectStmt", (name, line)
            assert re.match(rf"(?i)select\s+\*\s+from\s+{module}\s*\(", sql), sql
            cases.append((module, row))
            break
    assert Counter(n for n, _ in cases) == EXPECTED
    definition, = definitions
    return cases, definition


def describe(exe, schema, sql):
    proc = invoke(exe, ["--postgres-typed", "--schema", str(schema)], sql)
    assert proc.returncode == 0, (sql, proc)
    item, = json.loads(proc.stdout)["statements"]
    result = item["static"]
    assert result["status"] == "valid" and result["evidence"] == "declarative-derivation", (sql, result)
    fields = [[c["name"], {"bool": "bool", "text[]": "_text", "int32": "int4"}[c["type"]], -1, coll]
              for c, coll in zip(result["outputColumns"], result["outputCollations"], strict=True)]
    return item["canonical"], fields


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/sqlean")
    parser.add_argument("--vendored-report", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    report_hash = digest(args.vendored_report)
    corpus = json.loads(args.vendored_report.read_text())
    assert corpus["sourceCommit"] == COMMIT and corpus["sha256"]["binary"] == digest(args.binary)
    assert corpus["sha256"]["postgres"] == digest(args.local_bin / "postgres")
    cases, definition = inputs(corpus)
    with connection(args) as pg, TemporaryDirectory() as temp:
        work = Path(temp)
        assert native(pg, "SHOW server_version_num") == "160015"
        install(pg, args.local_bin.resolve(), work)
        pl_descriptor = install_pl(pg, work, args.binary, definition)
        oids = json.loads(native(pg, """SELECT jsonb_object_agg(proname, oid::int)
            FROM pg_proc WHERE pronamespace='public'::regnamespace AND proname IN
            ('test_regex','test_predtest','check_estimated_rows')"""))
        assert oids.keys() == EXPECTED.keys()
        fields = re.findall(r"OUT (\w+) bool", (SOURCE / "test_predtest--1.0.sql").read_text())
        assert len(fields) == 8
        schema = work / "catalog.json"
        schema.write_text(json.dumps({"tables": [], "tableFunctions": [
            pl_descriptor,
            entry("test_regex", ["text"] * 3, "scalar", type="text[]"),
            entry("test_predtest", ["text"], "composite",
                  columns=[{"name": n, "type": "boolean"} for n in fields])]}))

        def check(case):
            module, row = case
            canonical, columns = describe(args.binary, schema, row["sql"])
            assert canonical == row["canonical"], row["sql"]
            assert describe(args.binary, schema, canonical) == (canonical, columns)
            return (row["sql"], canonical), [oids[module], columns]

        # Analyzing views resolves the module OIDs and output columns. Never
        # select from the views or evaluate the embedded regexes or predicates.
        commands, expected = ["BEGIN; SET LOCAL client_min_messages=error;"], []
        with ThreadPoolExecutor(5) as pool:
            for variants, descriptor in pool.map(check, cases):
                for sql in variants:
                    commands.extend(["CREATE TEMP VIEW module_probe AS " + sql.rstrip(";") + ";",
                                     DESCRIBE, "DROP VIEW module_probe;"])
                    expected.append(descriptor)
        commands.append("ROLLBACK;")
        proc = subprocess.run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="\n".join(commands),
                              capture_output=True, text=True, timeout=180)
        assert proc.returncode == 0, proc.stderr
        for i, (actual, wanted) in enumerate(zip(proc.stdout.splitlines(), expected, strict=True)):
            assert json.loads(actual) == wanted, (cases[i // 2], actual, wanted)
    assert digest(args.binary) == corpus["sha256"]["binary"] and digest(args.vendored_report) == report_hash
    results = {"postgresCommit": COMMIT, "serverVersion": 160015, "sources": HASHES,
               "parserSha256": digest(args.binary), "postgresSha256": corpus["sha256"]["postgres"],
               "vendoredReportSha256": report_hash, "inputs": EXPECTED, "descriptorMatches": len(expected),
               "emptyCatalog": Counter(row["emptyCatalogContract"]["status"] for _, row in cases)}
    if args.report_json:
        args.report_json.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n")
    print(f"PASS: {len(cases)} statements, {len(expected)} matched function OIDs and output descriptors")


if __name__ == "__main__":
    main()
