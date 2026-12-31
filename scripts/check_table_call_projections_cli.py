#!/usr/bin/env python3
"""Check PostgreSQL 16.15 table call descriptors without invoking set-returning functions."""
import argparse
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE, EXIT_CODES
from check_initial_definitions_cli import fingerprint, typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_prepared_materialization_cli import invoke
from check_vendored_postgresql_cli import source_spans, vendored_sources


PROFILE = "sqlean-pg16-table-call-projection-v0.1"
EXPLAIN = "sqlean-pg16-explain-v0.1"
# The renderer preserves the comma-separated FROM list at gin.sql line 116.
REVIEWED = "6d47c08a50df36940f412c0a3d184f26710bf61d0e8d0447df751079147c9b8f"
STATES = {"gin.sql": {116: "42883"}, "json.sql": {267: None, 765: "42704"},
          "limit.sql": {140: None, 144: None}, "polymorphism.sql": {656: "42804", 868: "42601", 869: "42601"},
          "rangefuncs.sql": {17: None, 646: "42601", 675: "42883"}, "rangetypes.sql": {620: "42883"},
          "rowtypes.sql": {526: None, 529: None}}
CONTROLS = [
    ("SELECT generate_series(2,4) AS k ORDER BY k", None, False),
    ("SELECT * FROM missing_fn(z := 1, z := 2)", "42601", False),
    ("SELECT generate_series(1,3) AS x, generate_series(2,3) AS x ORDER BY x", "42702", True),
    ("SELECT * FROM missing_fn(x := missing, x := 1)", "42703", True),
    ("SELECT (ss.a).bad FROM (SELECT information_schema._pg_expandarray(array[1,2]) AS a) ss", "42703", True),
    ("SELECT * FROM json_to_record('bad'::json) AS t(a int, b missing_type)", "22P02", True),
    ("SELECT * FROM sin('bad') AS t(h int)", "22P02", True),
    ("SELECT * FROM array_in('{1,2,3}','missing_type'::regtype,-1)", "42704", True),
]


def signatures(conn):
    fields = conn.execute("""
       SELECT proargtypes::oid[],prorettype,proretset,proargnames,proallargtypes
         FROM pg_proc WHERE pronamespace = 'information_schema'::regnamespace
         AND proname = '_pg_expandarray'
    """).fetchall()
    require(fields == [([2277], 2249, True, ["", "x", "n"], [2277, 2283, 23])], fields)
    # Input and result OIDs of the stock scalar, aggregate and set calls.
    expected = [("array_agg", [2776], 2277, False), ("array_in", [2275, 26, 23], 2277, False),
                ("int4range", [23, 23], 3904, False), ("json_object", [1009], 114, False),
                ("json_object_keys", [114], 25, True), ("row_to_json", [2249], 114, False),
                ("sin", [701], 701, False)]
    rows = conn.execute("""
       SELECT proname,proargtypes::oid[],prorettype,proretset FROM pg_proc
       WHERE pronamespace = 'pg_catalog'::regnamespace AND proname = ANY(%s)
    """, ([x[0] for x in expected],)).fetchall()
    require(all(entries in rows for entries in expected), rows)


def examples(binary):
    pairs = []
    children = []
    for path, file, _ in vendored_sources():
        lines = STATES.get(Path(path).name)
        if not lines or not path.startswith("src/test/regress/sql/"):
            continue
        source = file.read_text()
        for kind, start, end in source_spans(source):
            line = source.count("\n", 0, start) + 1
            if kind != "sql" or line not in lines:
                continue
            sql = source[start:end]
            tag = "ExplainStmt" if sql.lower().startswith("explain") else "SelectStmt"
            pairs.append((tag, sql, typed(binary, sql)[1], lines[line], False))
            if tag == "ExplainStmt":
                child = sql[re.search(r"\bSELECT\b", sql, re.I).start():]
                children.append(("SelectStmt", child, typed(binary, child)[1], None, False))
    require(len(pairs) == 14 and len(children) == 3 and fingerprint([row[:3] for row in pairs]) == REVIEWED,
            "table call cohort or canonical spelling changed")
    pairs.extend(children)
    pairs.extend(("SelectStmt", sql, typed(binary, sql)[1], state, defer) for sql, state, defer in CONTROLS)
    return pairs


def comparison(result, native, state, profile, tier):
    require(result["profile"] == profile, (result, profile))
    if state:
        bad = "rejected" if tier == "checked" else "invalid"
        require(result["status"] == bad and result["diagnostic"]["code"] == "postgresql." + state
                and result["refutation"] == "table-call", (result, native))
    else:
        require(result["status"] == ("checked" if tier == "checked" else "valid"), result)
        cols = result["outputColumns"]
        require(len(cols) == len(native["columns"]) and all(
            c["name"] == name and same_type(c["type"], typ)
            for c, (name, typ) in zip(cols, native["columns"])), (result, native))


def review(binary, conn, cache, sample, explicit):
    tag, sql, rendered, state, boundary = sample
    profile = EXPLAIN if tag == "ExplainStmt" else PROFILE
    observations = []
    for text in (sql, rendered):
        native = observe(conn, text, cache)
        if state:
            require(native == {"status": "prepare_error", "sqlstate": state}, (text, native))
        else:
            require(native["status"] == "described" and native["parameters"] == [], (text, native))
        observations.append(native)
        model, again = typed(binary, text)
        require(again == rendered, (text, rendered, again))
        if boundary:
            require(model["profile"] != PROFILE and model["status"] != "valid", (text, model))
            continue
        comparison(model, native, state, profile, "contract")
        require(model.get("externalConditions"), (text, model))
        other, _ = typed(binary, text, explicit)
        require(other["profile"] != PROFILE and other.get("refutation") != "table-call",
                ("initial catalog applied to caller snapshot", text, other))
        for tier in ("contract", "checked"):
            run = invoke(binary, ["--assurance", tier], text)
            result = json.loads(run.stdout)
            require(run.returncode == EXIT_CODES[result["status"]] and not run.stderr, (text, result))
            comparison(result, native, state, profile, tier)
    require(observations[0] == observations[1], (sql, observations))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", "--sqlean", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    tests = examples(args.binary)
    with TemporaryDirectory() as tmp, connection(args) as pg:
        supplied = Path(tmp) / "supplied.json"
        supplied.write_text('{"tables":[]}')
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
                             autocommit=True, options="-c default_transaction_read_only=on") as conn:
            require(conn.info.server_version == 160015, "PostgreSQL 16.15 required")
            signatures(conn)
            cache = {}
            for sample in tests:
                review(args.binary, conn, cache, sample, supplied)
    print(f"PASS: 14 upstream table calls, 3 EXPLAIN children, {len(tests)-17} controls, "
          f"{2*len(tests)} Parse/Describe observations")


if __name__ == "__main__":
    main()
