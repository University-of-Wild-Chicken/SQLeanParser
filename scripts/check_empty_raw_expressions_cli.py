#!/usr/bin/env python3
"""Check PL/pgSQL expressions under explicitly empty SQL and PL namespaces.

The bridge applies raw_parser and parse_analyze_fixedparams to reviewed text.
No candidate reaches the rewriter, planner, or executor.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_raw_types_cli import scalar
from check_postgresql_cli import ROOT, connection, sql_literal
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_typed_production_incidence_cli import EMPTY, native_observations, server_headers
from check_typed_raw_modes_cli import typed

BRIDGE = ROOT / "fixtures/postgresql_grammar/oracle/expression_analysis.c"
MODE = "plpgsql-expr"
PROFILE = "sqlean-pg16-empty-expression-v0.1"
GENERATED = "50106d08b6bab213fdd5e3c2164b3f249af4d3722fedceed553db9aeb135277c"
ACCEPTED = "d7162e51a00394082f427431a44f1b0e8bc1f3d454c35231027f909823b9f25b"
PAIRS = "cad91abf5288acbaa2df9e22dd1be0f2e4519b25a3511f389dbaf974e6acb7b3"

# Ordered generator indices for 394 former gaps and 16 first-error controls.
FOCUS = [
    (5494, 5495), (5824, 5875), (5877, 5892), (5894, 5943), (5945, 5960),
    (5962, 5970), (5993, 5993), (6026, 6027), (6052, 6052), (6069, 6069),
    (6091, 6091), (6110, 6110), (6131, 6131), (6172, 6172), (6322, 6323),
    (6327, 6328), (6473, 6473), (6477, 6481), (6491, 6491), (6495, 6499),
    (6573, 6574), (6597, 6598), (6622, 6623), (6704, 6709), (6715, 6718),
    (6845, 6845), (8674, 8674), (8771, 8771), (8866, 8866), (11890, 11893),
    (11964, 11964), (12000, 12004), (12006, 12006), (12030, 12030), (12062, 12066),
    (12088, 12088), (12091, 12092), (12101, 12112), (12114, 12120), (12783, 12783),
    (13209, 13247), (13249, 13264), (13266, 13273), (13279, 13280), (13282, 13286),
    (13289, 13289), (13291, 13294), (13296, 13299), (13301, 13304), (13306, 13307),
    (13313, 13355), (13357, 13372), (13374, 13381), (15434, 15434), (15840, 15840),
    (15843, 15843), (15910, 15910), (15912, 15912), (15914, 15914), (16169, 16170),
    (16176, 16176), (16178, 16190), (18262, 18263), (18270, 18271), (18387, 18388),
]

# These earlier select rules return internal diagnostics. Check their exact
# correspondence on this frozen population separately from native codes.
INTERNAL = {
    "column_binding": "42703", "parameter_binding": "42P02", "pagination_type": "42804",
    "empty_projection": "42601", "order_constant": "42601", "predicate_type": "42804",
    "regex_signature": "42883", "relation_binding": "42P01", "relation_reference": "42P01",
    "locking_target": "42P01", "wildcard_binding": "42601", "array_constructor_type": "42P18",
    "scalar_subquery_arity": "42601", "array_subquery_arity": "42601",
    "function_signature": "42883", "extract_signature": "42883",
}
CONTROLS = [
    ("WINDOW w AS (RANGE CURRENT ROW EXCLUDE TIES)", "00000"),
    ("WINDOW w AS (GROUPS CURRENT ROW)", "42P20"),
    ("WINDOW w AS (RANGE missing PRECEDING)", "42P20"),
    ("WINDOW w AS (PARTITION BY DEFAULT ORDER BY missing)", "42703"),
    ("GROUP BY ROLLUP(a)", "42703"),
    ("HAVING 9.5", "42804"),
    ("FROM LATERAL (SELECT 1 AS x) b", "00000"),
    ("FROM XMLTABLE(XMLNAMESPACES(~ 3.25 AS ghost), 5.3 PASSING 4.5 COLUMNS label INT DEFAULT ~ 1.25)", "42804"),
    ("JSON_OBJECT(RETURNING SETOF missing_type)", "42704"),
    ("JSON_ARRAY(RETURNING SETOF INTEGER)", "0A000"),
    ("TIME 'wrong_1'", "22007"),
    ("NUMERIC 'wrong_1'", "22P02"),
    ("timestamp 'allballs_42'", "22008"),
    ("JSON_ARRAYAGG(0.00) AS payload", "00000"),
    ("COLLATION FOR (3.14) AS provenance", "00000"),
]
PENDING = [("interval 'year_5'", "00000"), ("FROM LATERAL (SELECT) JOIN pg_class ON DEFAULT", "42601")]

# The SELECT checker rejects these eight inputs and two controls during
# literal conversion, before the empty-expression fallback is consulted.
INPUT_FAILURES = {
    **{f"{name} 'value_1'": "22P02" for name in ("REAL", "FLOAT", "DOUBLE PRECISION", "DEC", "DECIMAL", "NUMERIC")},
    "TIMESTAMP 'value_1'": "22007", "TIMESTAMP ( 1 ) 'value_1'": "22007",
    "NUMERIC 'wrong_1'": "22P02", "timestamp 'allballs_42'": "22008",
}


def digest(items):
    return hashlib.sha256(json.dumps(items, separators=(",", ":")).encode()).hexdigest()


def cases(bins, tmp, all_accepted):
    rows = probes()
    for row in probes(True):
        row["id"] = str(len(rows))
        rows.append(row)
    rows = [r for r in rows if r["mode"] == MODE]
    require(len(rows) == 11027 and digest([r["sql"] for r in rows]) == GENERATED, "unreviewed syntax input")
    by_id = {int(row["id"]): row["sql"] for row in rows}
    focused = [by_id[i] for lo, hi in FOCUS for i in range(lo, hi + 1)]
    require(len(focused) == len(set(focused)) == 410, "missing first-error or frontier control")
    if not all_accepted:
        return focused, []
    raw, version = native_observations(bins, rows, tmp)
    accepted = [r["sql"] for r in rows if raw[r["id"]] == "SelectStmt"]
    require(version == "160015" and len(accepted) == 9776 and digest(accepted) == ACCEPTED,
            "changed raw mode receipts")
    selected = set(focused)
    require(selected <= set(accepted), "rejected expression in focused checks")
    return focused, [sql for sql in accepted if sql not in selected]


def field(column):
    value = column["type"]["base"]
    if value == "date":
        oid, mod = 1082, -1
    elif isinstance(value, dict) and "catalogAtom" in value:
        oid, mod = {"anonymousRecord": 2249, "xml": 142}[value["catalogAtom"]["atom"]], -1
    else:
        oid, mod = scalar(value)
    collation = {None: 0, "databaseDefault": 100, "c": 950}[column["collation"]]
    return [column["name"], oid, mod, collation]


def compare(sql, result, observed, focused):
    code, columns = observed
    if sql in INPUT_FAILURES:
        expected = dict(status="invalid", code="postgresql." + code,
                        reason="PostgreSQL rejects this literal during input conversion")
        require(focused and code == INPUT_FAILURES[sql] and not columns and result == expected, (sql, result, observed))
        return "sqlstate"
    if focused:
        require(result.get("profile") == PROFILE and result.get("externalConditions"), (sql, result))
    if code == "00000":
        require(result["status"] == "valid" and result["evidence"] == "declarative-derivation", (sql, result))
        actual = [field(c) for c in result["result"]["expression"]["columns"]]
        require(actual == columns, ("changed descriptor", sql, actual, columns))
        return "described"
    require(result["status"] == "invalid", (sql, result, observed))
    if focused:
        require(result.get("evidence") == "analysis-refutation", (sql, result))
    if sql == "SUBSTRING ( )":
        # The stock overload check now reports PostgreSQL's error directly
        # in place of the older function_signature diagnostic.
        require(code == "42883" and result["code"] == "postgresql.42883", (sql, result, observed))
    if result["code"].startswith("postgresql."):
        require(result["code"] == "postgresql." + code, (sql, result, code))
        return "sqlstate"
    require(not focused and INTERNAL.get(result["code"]) == code, (sql, result, code))
    return "internal"


def run(binary, bins, tmp, all_accepted):
    import psycopg
    schema = tmp / "empty.json"
    schema.write_text(json.dumps(EMPTY))
    focused, rest = cases(bins, tmp, all_accepted)
    require(len(INPUT_FAILURES.keys() & set(focused)) == 8 and
            len(INPUT_FAILURES.keys() & {q for q, _ in CONTROLS}) == 2, "changed direct input failures")

    def inspect(sql):
        result = typed(binary, MODE, sql, "--schema", schema)
        require(result["status"] == "typed" and result["node"]["node"] == "SelectStmt", (sql, result))
        return result["canonical"], result["static"]

    library = tmp / "expression_analysis.so"
    subprocess.run(["cc", "-fPIC", "-shared", "-I", server_headers(bins), BRIDGE, "-o", library], check=True)
    with ThreadPoolExecutor(4) as pool:
        first = list(pool.map(inspect, focused))
        pairs = [[q, rendered] for q, (rendered, _) in zip(focused, first, strict=True)]
        require(digest(pairs) == PAIRS, "unreviewed source or canonical expression")
        second = list(pool.map(inspect, [r for _, r in pairs]))
        require(first == second, "changed analysis or rendering in canonical spelling")
        with connection(argparse.Namespace(local_bin=bins)) as pg, psycopg.connect(
                host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True) as conn:
            require(conn.info.server_version == 160015, "PostgreSQL 16.15 required")
            conn.execute("CREATE FUNCTION pg_temp.expr(text) RETURNS text AS " + sql_literal(str(library)) +
                         ", 'sqlean_analyze_expression' LANGUAGE C STRICT")
            conn.execute("SET default_transaction_read_only=on")
            conn.execute("SET statement_timeout='3s'")

            def analyze(sql):
                try:
                    return "00000", json.loads(conn.execute("SELECT pg_temp.expr(%s)", (sql,)).fetchone()[0])
                except psycopg.Error as exc:
                    return exc.sqlstate, []

            counts = Counter()
            for source, (printed, answer) in zip(focused, first, strict=True):
                observed = analyze(source)
                require(observed == analyze(printed), ("changed native analysis", source, printed))
                counts[compare(source, answer, observed, True)] += 1
            require(counts == {"described": 23, "sqlstate": 387}, counts)
            for source, (_, result) in zip(rest, pool.map(inspect, rest), strict=True):
                counts[compare(source, result, analyze(source), False)] += 1
            if all_accepted:
                require(counts == {"described": 143, "sqlstate": 9176, "internal": 457}, counts)
            for source, code in CONTROLS + PENDING:
                result = inspect(source)[1]
                observed = analyze(source)
                require(observed[0] == code, ("changed control", source, code, observed))
                if (source, code) in PENDING:
                    require(result["status"] == "unsupported", ("unsupported input", source, result))
                else:
                    compare(source, result, observed, True)
    for context in [{"tables": []}, dict(EMPTY, rawModeVariables=[{"name": ["x"], "type": "integer"}]),
                    dict(EMPTY, tables=[{"name": "t", "columns": [{"name": "x", "type": "integer"}]}])]:
        schema.write_text(json.dumps(context))
        for sql in ("WINDOW w AS (RANGE 2 PRECEDING)", "COLLATION FOR (1.25)"):
            require(inspect(sql)[1].get("profile") != PROFILE, ("ignored namespace", context, sql))
    print("PASS PostgreSQL 16.15 raw expression analysis", dict(counts), "and 17 controls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--all-accepted", action="store_true",
                        help="also inspect every previously decided source expression")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="sqlean-expr-") as dirname:
        run(args.binary.resolve(), args.local_bin.resolve(), Path(dirname), args.all_accepted)
