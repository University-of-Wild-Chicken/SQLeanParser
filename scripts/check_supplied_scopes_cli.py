#!/usr/bin/env python3
"""Check local and table-backed lexical scopes by PostgreSQL 16 Parse and Describe."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from audit_application_contracts import observe
from check_assurance_cli import EXE, EXIT_CODES
from check_initial_expressions_cli import typed
from check_initial_relation_audit_cli import check_decision, check_tiers, tier_result
from check_lateral_cli import VALID, INVALID
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import COMMIT, require
from check_vendored_postgresql_cli import collect


PROFILE = "sqlean-pg16-supplied-scopes-v0.1"
EXPLAIN = "sqlean-pg16-explain-v0.1"
# First SQL token's line number within each pinned regression file.
SOURCES = {
    "aggregates": [200, 206],
    "create_view": [812],
    "inherit": [646, 656],
    "join": [1395, 1399, 1430, 1436, 1448, 1459, 1695, 1701, 2879, 2993, 2999, 3018, 3040],
    "json": [95, 107, 115, 164],
    "limit": [88],
    "misc_functions": [117, 150, 161],
    "numeric": [944],
    "rangefuncs": [309, 312, 315, 318, 324],
    "rowtypes": [113, 114, 194, 195, 197, 500, 507, 534, 538],
    "subselect": [612, 615, 702],
    "union": [452, 460],
}
DIGEST = "e4f9dcbf773b771afc815557c34a98e029eb3dee26e444b43bdaa72bb3cafa42"
# Invalid scopes for which neither relation absence nor routine absence is
# needed. The other initial-catalog refutations rely on more information.
LEXICAL = {"42P10", "42712", "42601"}
LOCAL = [
    "SELECT q.x FROM (VALUES(1)) a(b), LATERAL (SELECT x FROM ss WHERE ss.x=a.b) q",
    "SELECT * FROM ss v, LATERAL (SELECT (SELECT v.x) n) s",
]
MISSING = "SELECT * FROM (VALUES(1)) v(x), LATERAL (SELECT x FROM absent_table) q"
OPEN = [
    "SELECT (r).f3 FROM (SELECT ROW(1,2) r) s",
    "SELECT * FROM (VALUES(1)) v(x), LATERAL (SELECT missing_function(x)) q",
    "SELECT * FROM (VALUES(1)) v(x), LATERAL (SELECT v.not_a_column) q",
]


def upstream():
    commit, _, rows, _ = collect()
    selected = {(f"src/test/regress/sql/{stem}.sql", line) for stem, lines in SOURCES.items() for line in lines}
    found = sorted(sql for sql, refs in rows.items() if any((p, line) in selected for p, line, *_ in refs))
    digest = hashlib.sha256("\0".join(found).encode()).hexdigest()
    require(commit == COMMIT and len(found) == len(selected) == 46 and digest == DIGEST,
            ("upstream scope inputs changed", len(found), digest))
    return found


def compare(conn, cache, args, schema, sql, state):
    answer, rendered = typed(args.binary, sql, schema)
    again, repeat = typed(args.binary, rendered, schema)
    require((again, repeat) == (answer, rendered), ("unstable scope judgment", sql, rendered))
    native = observe(conn, sql, cache)
    require(native == observe(conn, rendered, cache), ("changed native descriptor", sql))
    require(native.get("sqlstate", "00000") == state, (sql, native, state))
    if args.baseline:
        require(answer["status"] == "unsupported", ("expected a deferral", sql, answer))
        return
    profile = EXPLAIN if rendered.startswith("EXPLAIN ") else PROFILE
    contract = {"status": "valid", "profile": profile}
    if state != "00000":
        contract.update(status="invalid", code="postgresql." + state)
    check_decision(contract, native, sql)
    for form in (sql, rendered):
        tiers = {"typed": tier_result(answer)}
        for level in ("contract", "checked"):
            proc = subprocess.run([args.binary, "--schema", schema, "--assurance", level],
                                  input=form, text=True, capture_output=True, timeout=45)
            result = json.loads(proc.stdout)
            require(not proc.stderr and proc.returncode == EXIT_CODES[result["status"]], (form, proc))
            tiers[level] = tier_result(result)
        check_tiers(tiers, contract, native, True, form)


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    rows = upstream()
    cases = [(sql, "00000") for sql in rows]
    # The standalone range-function case already has a descriptor.
    cases += [(sql, "00000") for sql in VALID if "LATERAL generate_series(1,v.x) WITH ORDINALITY" not in sql]
    cases += [(sql, state) for sql, state in INVALID if state in LEXICAL]
    require(len(cases) == 88, len(cases))
    with TemporaryDirectory(prefix="sqlean-scopes-") as tmp, connection(args) as server:
        path = Path(tmp) / "catalog.json"
        path.write_text('{"tables":[]}')
        with psycopg.connect(host=server[server.index("-h")+1], user=server[server.index("-U")+1],
                             dbname="postgres", autocommit=True) as conn:
            require(conn.info.server_version == 160015, conn.info.server_version)
            cache = {}
            for sql, state in cases:
                compare(conn, cache, args, path, sql, state)
            # The compact complete range inventory excludes this LATERAL
            # input without resolving the other operands or output columns.
            answer, form = typed(args.binary, MISSING, path)
            require(typed(args.binary, form, path) == (answer, form), (form, answer))
            for spelling in (MISSING, form):
                require(observe(conn, spelling, cache).get("sqlstate") == "42P01", spelling)
            if args.baseline:
                require(answer["status"] == "unsupported", answer)
            else:
                require(answer["status"] == "invalid" and answer["diagnostic"]["code"] == "select.missing_relation" and
                        answer["staticContract"]["missingRelation"] == ["absent_table"], answer)
            for sql, state in zip(OPEN, ['42703', '42883', '42703'], strict=True):
                result, form = typed(args.binary, sql, path)
                if args.baseline or state is None:
                    require(result["status"] == "unsupported", (sql, result))
                else:
                    require(result["status"] == "invalid" and result["externalConditions"]
                            and result["expressionResolution"]["sqlstate"] == state
                            and result["diagnostic"]["code"] == "postgresql." + state
                            and typed(args.binary, form, path) == (result, form), (sql, result))
                    for text in (sql, form):
                        require(observe(conn, text, cache).get("sqlstate") == state, (text, state))
            # PostgreSQL clips output labels by bytes, including when the
            # next UTF-8 character would straddle the identifier boundary.
            for label in ("a" * 71, "é" * 33):
                for projection in ("(ROW(1)).to_json", "ROW('x') ~~ ROW('y')"):
                    compare(conn, cache, args, path, f'SELECT {projection} AS "{label}"', "00000")
            prefix = "a" * 63
            collision = f"SELECT (q).* FROM (SELECT 1 FROM (VALUES(1)) {prefix}x, (VALUES(2)) {prefix}y) q"
            require(observe(conn, collision, cache).get("sqlstate") == "42712", collision)
            result, _ = typed(args.binary, collision, path)
            require(result["status"] == "unsupported", (collision, result))
            conn.execute("CREATE TABLE ss(x integer NOT NULL)")
            for base, ty in (("integer", "int"), ("bigint", "bigint")):
                if base == "bigint":
                    conn.execute("ALTER TABLE ss ALTER COLUMN x TYPE bigint")
                path.write_text(json.dumps({"tables": [{"name": "ss", "columns": [
                    {"name": "x", "type": ty, "nullable": False}]}]}))
                for sql in LOCAL:
                    compare(conn, cache, args, path, sql, "00000")
            # An explicit routine inventory requires its own lookup rules.
            path.write_text('{"tables":[],"tableFunctions":[]}')
            result, _ = typed(args.binary, VALID[0], path)
            require(result["status"] == "unsupported", result)
    print(f"Verified {len(rows)} upstream and {len(cases)-len(rows)} scope probes, "
          f"four alias probes, four table-dependent descriptors and six boundary controls. {Counter(s for _, s in cases)}")


if __name__ == "__main__":
    main()
