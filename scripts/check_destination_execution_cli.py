#!/usr/bin/env python3
"""Check PG16 CREATE TABLE AS EXECUTE before physical placement is known."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_destination_lookup_cli import observe, snapshot
from check_destination_registration_cli import PARAMS, inventory, objects, observe as observe_store, pairs, successor
from check_destination_prerequisites_cli import EXEC, REGISTRY, WARMUP, digest, replay, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require


EMPTY = dict(statements=[])
EXTRA = [
    "EXPLAIN (FORMAT JSON) CREATE TABLE witness_1 (n,m) AS EXECUTE witness_1(5)",
    "EXPLAIN CREATE TABLE witness_1 AS EXECUTE witness_1(1 / 0)",
    "EXPLAIN ANALYZE CREATE TABLE witness_1 AS EXECUTE witness_1(1 / 0)",
    "EXPLAIN CREATE TABLE IF NOT EXISTS witness_1 AS EXECUTE missing",
    "CREATE TABLE witness_1 AS EXECUTE witness_1(false)",
    "CREATE TABLE witness_1 AS EXECUTE witness_1('bad')",
    "CREATE TABLE witness_1 AS EXECUTE witness_1(missing_column)",
    "CREATE TABLE witness_1 AS EXECUTE witness_1($1)",
    "CREATE TABLE witness_1 AS EXECUTE witness_1((SELECT 1))",
    "CREATE TABLE witness_1 AS EXECUTE witness_1(1 / 0) WITH NO DATA",
    "CREATE TABLE witness_1 AS EXECUTE witness_1(1 / (2-2))",
    "CREATE TABLE witness_1 AS EXECUTE witness_1(-2147483648 - 1)",
    "CREATE TABLE witness_1 AS EXECUTE witness_1(2147483648)",
    "CREATE TABLE witness_1 ON COMMIT DROP AS EXECUTE witness_1(4)",
    "CREATE TABLE witness_1 (k,m) ON COMMIT DROP AS EXECUTE witness_1(4)",
    "CREATE TABLE witness_1 ON COMMIT DROP AS EXECUTE witness_1(1 / 0)",
    "CREATE TABLE witness_1 TABLESPACE absent AS EXECUTE witness_1(2)",
    "CREATE TABLE missing.witness_1 AS EXECUTE witness_1(1 / 0)",
    "CREATE TEMP TABLE witness_1 (k,m) AS EXECUTE witness_1(2)",
    "CREATE TABLE IF NOT EXISTS witness_1 AS EXECUTE witness_1(1 / 0)",
    "CREATE TABLE IF NOT EXISTS witness_1 AS EXECUTE missing(1 / 0)",
]
PINS = {
    "input": "0ec11ced3a4bcf1891580dc4d3b94228cf9966aff07869b077d92aef5e421d6f",
    "missing": "8ec693bf2cc51d732ac8fcb68ea65728173a778626cea2cbe3425dafed25447c",
    "occupied": "91fc8713137a518354a0d33408d3b73b5bf2b2db2c9236674060d03a7fe9ebb3",
    "nullary": "72efab9dcdbeddfc2bf11ed19be2e925ddcb77fbc1b76e1aeb7aa5f6b725e370",
    "unary": "82e7e702efdb3cc8cac162d77f97188e6f07e539f70a79513e281d855d8e8a9d",
    "restricted": "0633e18240a1a88cc5e19cd9f605025586c750001bf003f48f609defbb703364",
}


def inputs(binary, path):
    chosen = [p for p in pairs(binary, path) if p[0] in EXEC or " AS EXECUTE " in p[1]]
    rows = typed(binary, path, EXTRA, {"tables": []})
    chosen += [(-100-i, q, r["canonical"]) for i, (q, r) in enumerate(zip(EXTRA, rows, strict=True))]
    require(len({q for _,q,_ in chosen}) == len(chosen), "duplicate input")
    require(digest(chosen) == PINS["input"], "prepared input drift")
    return chosen


def compare(args, path, db, env, cases, label):
    rows = replay(args.binary, path, cases, env, checks=[] if args.baseline else [365, 4916, -100, -101, -113])
    before = observe(db, "SELECT")[2]
    native = []
    counts = Counter()
    for (i, q, canonical), row in zip(cases, rows, strict=True):
        state, desc, after = answer = observe(db, q)
        case = label, i, q
        require(answer == observe(db, canonical), (case, "canonical"))
        native.append((i, state, desc))
        status = row["status"]
        counts[status] += 1
        if args.baseline:
            require(status == "unsupported", (case, row.get("diagnostic")))
        elif status == "unsupported":
            require(state == "00000" and before != after and "destinationLookup" not in row, (case, state, row))
        elif status == "invalid":
            require("destinationLookup" in row and state != "00000" and row["diagnostic"]["code"] == "postgresql." + state,
                    (case, state, row.get("diagnostic")))
        else:
            require(state == "00000" and status == "valid" and before == after and row["catalogUnchanged"] and
                    row["destinationLookup"] in ("if-not-exists", "plan-only") and
                    row["evidence"] == "declarative-derivation", (case, state, row))
            expect = [dict(name=n, type={25:"text",114:"json"}[oid], nullable=False) for n, oid in desc]
            require(row["outputColumns"] == expect, (case, desc, row))
    require(digest(native) == PINS[label], (label, "native observations changed", digest(native)))
    print(label, dict(counts), digest(native), flush=True)
    return counts


def controls(args, path, db):
    db.execute("GRANT CREATE ON SCHEMA public TO reader")
    env = snapshot(db, True)
    q = "CREATE TABLE witness_1 USING absent AS SELECT"
    for setup, expected in [("", "42704"), ("SET LOCAL default_tablespace = pg_global", "22023"),
                            ("SET LOCAL default_tablespace = pg_global; SET LOCAL ROLE reader", "42501")]:
        with db.transaction(force_rollback=True):
            if setup:
                db.execute(setup)
            require(observe(db, q)[0] == expected, (setup, expected))
            row = typed(args.binary, path, [q], snapshot(db, True))[0]["static"]
            require(row["status"] == "unsupported", (setup, row))
    for q, catalog in [
        ("CREATE TABLE witness_1 AS EXECUTE missing", env),
        ("CREATE TEMP TABLE witness_1 AS EXECUTE missing", dict(snapshot(db, False), preparedState=EMPTY)),
        ("CREATE TABLE other.witness_1 AS EXECUTE missing", dict(snapshot(db, False), preparedState=EMPTY)),
        ("CREATE TABLE witness_1 USING missing AS SELECT", dict(env, preparedState=EMPTY)),
    ]:
        row = typed(args.binary, path, [q], catalog)[0]["static"]
        require(row["status"] == "unsupported" and "destinationLookup" not in row, (q, row))
    db.execute("CREATE TABLE source_t(n int); CREATE INDEX witness_1 ON source_t(n)")
    db.execute("CREATE TEMP TABLE witness_1()")
    q = "REFRESH MATERIALIZED VIEW witness_1"
    public = "REFRESH MATERIALIZED VIEW public.witness_1"
    rows = typed(args.binary, path, [q, public], snapshot(db, True))
    require(observe(db, q)[0] == "0A000" and rows[0]["static"]["status"] == "unsupported", rows[0])
    require(observe(db, public)[0] == "42809" and
            rows[1]["static"]["diagnostic"]["code"] == "postgresql.42809", rows[1])


def input_order(args, path, db, plan, typename):
    """Keep syntax checks between prefix overflow and the final range check."""
    env = dict(snapshot(db, True), preparedState=plan)
    inputs = [(r"E'\0131\013'", "00000"), (r"E'\f1\f'", "00000")]
    if typename == "integer":
        inputs += [("'2147483649x'", "22P02"), ("'2147483650x'", "22003"),
                   ("'-2147483649x'", "22P02"), ("'2147483649'", "22003")]
    statements = [f"EXPLAIN CREATE TABLE witness_1 AS EXECUTE witness_1({arg})" for arg, _ in inputs]
    parsed = typed(args.binary, path, statements, {"tables": []})
    cases = [(i,q,r["canonical"]) for i,(q,r) in enumerate(zip(statements, parsed, strict=True))]
    rows = replay(args.binary, path, cases, env)
    for (_, q, canonical), row, (_, code) in zip(cases, rows, inputs, strict=True):
        native = observe(db, q)
        require(native == observe(db, canonical) and native[0] == code, (typename, q, code, native))
        if args.baseline:
            require(row["status"] == "unsupported", (typename, q, row))
        elif code == "00000":
            require(row["status"] == "valid" and row["destinationLookup"] == "plan-only",
                    (typename, q, row))
        else:
            require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql." + code,
                    (typename, q, row))


def converted_rows(args, path, db):
    """Verify the exact rows after contextual input, including nondecimal integers."""
    integer = ["  +42 ", "-0", "0x_FF", "-0b1_001", "+0o7_7", "1_2_3"]
    values = {
        "smallint": integer + ["-32_768", "0x7fff"],
        "integer": integer + ["-0x8000_0000", "2147483647"],
        "bigint": integer + ["-9223372036854775808", "0X7FFF_FFFF_FFFF_FFFF"],
        "boolean": ["tr", "F", "  Y  ", "nO", "0", "1", "ON", "of", "off"],
    }
    count = 0
    for typename, inputs in values.items():
        env = inventory(db)
        query = f"PREPARE witness_1({typename}) AS SELECT $1 AS value_1"
        plan, = typed(args.binary, path, [query], {"tables": []})
        env["preparedState"] = plan["static"]["outputPreparedState"]
        db.execute(query)
        try:
            input_order(args, path, db, env["preparedState"], typename)
            texts = [f"CREATE TABLE witness_1 AS EXECUTE witness_1('{v}')" for v in inputs]
            rendered = typed(args.binary, path, texts, {"tables": []})
            cases = [(i,q,r["canonical"]) for i,(q,r) in enumerate(zip(texts, rendered, strict=True))]
            rows = replay(args.binary, path, cases, env, checks=[] if args.baseline else [0, 6])
            before = objects(db)
            for (_, q, canonical), row in zip(cases, rows, strict=True):
                state, _, after = native = observe_store(db, q)
                require(state == "00000" and native == observe_store(db, canonical), (query, q, native))
                if args.baseline:
                    require(row["status"] == "unsupported", (query, q, row.get("diagnostic"), row["status"]))
                else:
                    require(row["status"] == "valid" and row["destinationRegistration"] and
                            row["evidence"] == "declarative-derivation", (query, q, row.get("diagnostic")))
                    successor(row, env, before, after, q, (query, q))
                count += 1
        finally:
            db.execute("DEALLOCATE witness_1")
    require(count == 33, count)
    print("Converted parameters", count)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin", required=True, type=Path)
    ap.add_argument("--binary", default=EXE, type=Path)
    ap.add_argument("--baseline", action="store_true")
    args = ap.parse_args()
    counts = Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        db.prepare_threshold = None
        db.execute(WARMUP)
        db.execute("CREATE ROLE reader")
        path = Path(tmp) / "catalog.json"
        cases = inputs(args.binary, path)
        for tag, setup, registry in [
            ("missing", "", EMPTY),
            ("occupied", "CREATE TABLE witness_1(); CREATE TEMP TABLE witness_1()", EMPTY),
            ("nullary", "", REGISTRY),
            ("unary", "", PARAMS),
            ("restricted", "SET LOCAL ROLE reader", PARAMS),
        ]:
            with db.transaction(force_rollback=True):
                if setup:
                    db.execute(setup)
                if registry["statements"]:
                    db.execute(registry["statements"][0]["sql"])
                try:
                    env = dict(snapshot(db, True), preparedState=registry)
                    counts.update(compare(args, path, db, env, cases, tag))
                finally:
                    if registry["statements"]:
                        db.execute("DEALLOCATE witness_1")
        converted_rows(args, path, db)
        if not args.baseline:
            controls(args, path, db)
    expected = {"unsupported": 275} if args.baseline else {"invalid": 204, "valid": 25, "unsupported": 46}
    require(counts == expected, counts)
    print("Prepared destinations", sum(counts.values()), dict(counts))


if __name__ == "__main__":
    main()
