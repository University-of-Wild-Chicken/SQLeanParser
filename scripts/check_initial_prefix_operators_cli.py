#!/usr/bin/env python3
"""Parse a frozen subset of SQLite fixture strings as PostgreSQL.

The tokens ?2 in these PostgreSQL controls form a prefix operator and an
integer, including when the operand is an arithmetic expression. The SQLite
parser and its parameter slots are independent. Only metadata queries are
executed. Probes use Parse and Describe without Bind or Execute.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import observe
from check_assurance_cli import EXE
from check_initial_catalog_select_cli import direct
from check_initial_database_transitions_cli import local_cluster
from check_initial_expressions_cli import typed
from check_initial_standalone_calls_cli import compare as compare_call
from check_postgresql_grammar_cli import ROOT, require
from check_postgresql_raw_actions_cli import digest

SOURCE = ROOT / "fixtures/dialects/cases.json"
CHECKSUM = "5b4d6ff608a6c3581709f85ebdcee9072551cc94ea8f036fb63ff54d4642c0cd"
PROFILE = "sqlean-pg16-initial-scalar-boundaries-v0.1"
EXAMPLES = [
    "SELECT ?1 + 3 AS x",
    "SELECT ? 1 + 3 AS x",
    "SELECT ? /* gap */ 1 + 3 AS x",
    "SELECT ? -- gap\n 1 + 3 AS x",
    "SELECT ?1 / 0",
    "SELECT OPERATOR(pg_catalog.@>) 3",
    "SELECT OPERATOR(pg_catalog.#-) 2",
    "SELECT ?1 + 2 AS n, missing_col",
    "WITH x(v) AS (SELECT ?2 * 3) SELECT * FROM no_table",
    "SELECT OPERATOR(pg_catalog.?) (8 % 3) WHERE FALSE",
    "SELECT ?8 - 3 INTERSECT SELECT 3",
]
PRIOR = [
    "SELECT ?3",
    "SELECT OPERATOR(pg_catalog.?) 9 AS x",
    "SELECT ?42, bad_name",
    "SELECT (SELECT ?1)",
    "WITH x(c) AS (SELECT ?1) SELECT * FROM missing_table",
    "SELECT ?1 INTERSECT SELECT 3",
    "SELECT ?4 EXCEPT SELECT 8",
]
POSITIVE = ["SELECT ~ 3", "SELECT -2", "SELECT 2 + 1", "SELECT '?'::text", "SELECT '{}'::jsonb ? 'key'"]


def cases():
    require(digest(SOURCE) == CHECKSUM, "dialect source changed")
    rows = json.loads(SOURCE.read_bytes())["sqlite_numbered_parameters"]
    selected = [r["sql"].rstrip().removesuffix(";") for i, r in enumerate(rows) if i % 10 in (0, 1, 4, 5, 7, 8)]
    require(len(rows) == 50 and len(selected) == len(set(selected)) == 30, "dialect selection drift")
    return selected + EXAMPLES


def code(doc):
    return doc.get("diagnostic", {}).get("code")


def verify(conn, binary, schema):
    require(conn.info.server_version == 160015, conn.info.server_version)
    names = {n for n, in conn.execute("""SELECT DISTINCT oprname FROM pg_catalog.pg_operator
        WHERE oprkind='l' AND oprnamespace='pg_catalog'::regnamespace""")}
    require(names == {"!!", "#", "+", "-", "?-", "?|", "@", "@-@", "@@", "|/", "||/", "~"}, names)
    cache = {}

    def pair(sql, expected):
        original, canonical = typed(binary, sql)
        rendered, again = typed(binary, canonical)
        require(original == rendered and canonical == again, ("render drift", sql, canonical))
        native = observe(conn, sql, cache)
        require(native == observe(conn, canonical, cache)
                and native["status"] == ("described" if expected == "00000" else "prepare_error")
                and native.get("sqlstate", "00000") == expected, (sql, native, expected))
        return original, canonical

    for sql in cases():
        static, canonical = pair(sql, "42883")
        for text in (sql, canonical):
            require(direct(binary, "contract", text) == static, ("public report", text))
            for result, status in ((static, "invalid"), (direct(binary, "checked", text), "rejected")):
                require(result["status"] == status and result["profile"] == PROFILE
                        and result["scalarRule"] == "prefix-operator" and code(result) == "postgresql.42883"
                        and result["evidence"] == "none" and result["externalConditions"]
                        and "outputColumns" not in result, (text, result))
            explicit, _ = typed(binary, text, schema)
            require("scalarRule" not in explicit, (text, explicit))
            if sql == "WITH x(v) AS (SELECT ?2 * 3) SELECT * FROM no_table":
                # The prefix operator fails first in the stock database.
                # The supplied inventory also rules out the outer range.
                require(explicit["status"] == "invalid" and code(explicit) == "select.missing_with_relation"
                        and explicit["staticContract"]["missingRelation"] == ["no_table"], (text, explicit))
            else:
                compare_call(explicit, dict(status="prepare_error", sqlstate="42883"))
                proof = explicit["standaloneCalls"]
                require(proof["rule"] == "prefix-operator" and
                        proof["priorDiagnostic"]["code"] == "pg_scalar_operands", (text, explicit))

    renderings = {typed(binary, q)[1] for q in EXAMPLES[:4]}
    require(len(renderings) == 1, ("spacing changed operator binding", renderings))
    guards = [(q, "42883", "postgresql.42883") for q in PRIOR] + [(q, "00000", None) for q in POSITIVE]
    guards.append(("SELECT ?3 FROM no_source", "42P01", "relation_binding"))
    for sql, state, diagnostic in guards:
        static, canonical = pair(sql, state)
        require(static["status"] == ("valid" if diagnostic is None else "invalid")
                and code(static) == diagnostic and "scalarRule" not in static, (sql, static))
        for text in (sql, canonical):
            require(direct(binary, "contract", text) == static, ("prior report", text))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin.resolve()) as conn:
        schema = Path(tmp) / "empty.json"
        schema.write_text('{"tables":[]}')
        verify(conn, args.binary, schema)
    print("Prefix operator Parse/Describe: 30 cross-dialect inputs, 11 additional failures, 13 guards, both spellings")


if __name__ == "__main__":
    main()
