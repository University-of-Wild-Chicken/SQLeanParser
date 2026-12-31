#!/usr/bin/env python3
"""Compare recursive projection rules with fresh PostgreSQL 16.15 Parse/Describe."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE, EXIT_CODES
from check_initial_definitions_cli import fingerprint, typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_prepared_materialization_cli import invoke
from check_vendored_postgresql_cli import source_spans, vendored_sources


PROFILE = "sqlean-pg16-recursive-projection-v0.1"
EXPLAIN = "sqlean-pg16-explain-v0.1"
# The renderer preserves the comma in FROM graph g, search_graph sg
# at with.sql lines 695 and 704.
REVIEWED = "b73d3050dbfd0e25131d0ec14d34cd6700171ab18202cf79bfc16c279cd78d1a"
STATES = {20: None, 35: None, 220: None, 327: "42P01", 695: "42804", 704: "42883",
          805: None, 864: "42P01", 934: "42P19", 968: "42P19", 971: "42P19", 993: "0A000",
          1082: None, 1087: None, 1094: None, 1159: None, 1185: None, 1256: "42P01",
          1385: "42P01", 1545: "42P01", 1665: "42P19"}
CHAIN = "WITH RECURSIVE chain(k) AS (VALUES(3) UNION ALL SELECT k+2 FROM chain WHERE k < 30) "
CONTROLS = [
    ("SelectStmt", CHAIN + "SELECT sum(k) AS total FROM chain", None),
    ("SelectStmt", CHAIN + "CYCLE k SET cyclic TO true DEFAULT 5 USING route SELECT * FROM chain", "42804"),
    ("SelectStmt", CHAIN + "CYCLE k SET cyclic TO point '(0,0)' DEFAULT point '(2,1)' "
     "USING route SELECT * FROM chain", "42883"),
    ("SelectStmt", "WITH RECURSIVE x(i) AS (VALUES(1) UNION ALL SELECT count(*) FROM x) SELECT * FROM x", "42P19"),
    ("DeleteStmt", CHAIN + "DELETE FROM absent_target USING chain WHERE absent_target.k=chain.k", "42P01"),
    ("SelectStmt", "WITH RECURSIVE x AS (INSERT INTO absent_target SELECT * FROM x) SELECT 1", "42P19"),
]


def upstream(binary):
    _, path, _ = next(row for row in vendored_sources() if row[0] == "src/test/regress/sql/with.sql")
    source = path.read_text()
    pairs = []
    mutations = []
    for kind, start, end in source_spans(source):
        line = source.count("\n", 0, start) + 1
        if kind != "sql" or line not in STATES:
            continue
        sql = source[start:end]
        tag = {864: "DeleteStmt", 1082: "ExplainStmt"}.get(line, "SelectStmt")
        pairs.append((tag, sql, typed(binary, sql)[1], STATES[line]))
        if line == 1159:
            mutations.extend([
                (sql.replace("MIN(tab.id_key)", "MIN(tab.missing)"), "42703"),
                (sql.replace("MIN(tab.id_key)", "SUM(tab.id_key)"), None),
            ])
    require(len(pairs) == 21 and fingerprint([row[:3] for row in pairs]) == REVIEWED,
            "recursive projection cohort or canonical spelling changed")
    return pairs, mutations


def examples(binary):
    pairs, mutations = upstream(binary)
    tests = [(*entry, False) for entry in pairs]
    tests.extend((tag, sql, typed(binary, sql)[1], state, False) for tag, sql, state in CONTROLS)
    # No speculative aggregate, missing-target or point-equality failure may
    # bypass an invalid input. A SUM cannot borrow the MIN result descriptor.
    mutations.extend([
        ("WITH RECURSIVE x(i) AS (SELECT 1 UNION ALL SELECT sum(missing) FROM x) SELECT * FROM x", "42703"),
        (CHAIN + "CYCLE k SET cyclic TO point 'oops' DEFAULT point '(2,1)' USING route SELECT * FROM chain",
         "22P02"),
        ("WITH RECURSIVE x(k) AS (VALUES('oops'::integer) UNION ALL SELECT y.id FROM absent y "
         "JOIN x ON x.k=y.id) SELECT * FROM x", "22P02"),
    ])
    tests.extend(("SelectStmt", sql, typed(binary, sql)[1], state, True) for sql, state in mutations)
    return tests


def comparison(result, native, state, profile, tier):
    require(result["profile"] == profile, (result, profile))
    if state:
        bad = "rejected" if tier == "checked" else "invalid"
        require(result["status"] == bad and result["diagnostic"]["code"] == "postgresql." + state
                and result["refutation"] == "recursive-with", (result, native))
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
        require(other["profile"] != PROFILE and other.get("refutation") != "recursive-with",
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
            cache = {}
            for sample in tests:
                review(args.binary, conn, cache, sample, supplied)
    print(f"PASS: 21 upstream WITH statements, {len(tests)-21} controls, "
          f"{2*len(tests)} Parse/Describe observations")


if __name__ == "__main__":
    main()
