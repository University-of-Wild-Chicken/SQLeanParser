#!/usr/bin/env python3
"""Compare supplied table window derivations with PostgreSQL 16.15 Parse/Describe."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance


PROFILE = "sqlean-pg16-supplied-window-expressions-v0.1"
CONTEXTS = "1e74a3753e9acae9ec78ebac234cecdabc6ac6fe90abf819b9cb86122c8851ae"
NATIVE = "be23a1ca247227f010a784017c0b200a74a1e94b70b100dba277b61324578cd2"
# Both tiers of the 17 deliberately deferred cases, captured before extending
# the supplied window contract. The expanded checker has its own rejections.
BOUNDARIES = "aaa387005dde2acd97558bf83155bbf1170e530f4fde63b537cba7da615f2dd6"
TABLES = {
    "samples": {"bucket": "int", "tick": "int", "reading": "bigint", "qty": "smallint"},
    "offsets": {"tick": "int", "step": "int", "bucket": "smallint"},
}
SCHEMA = dict(tables=[
    dict(name=name, columns=[dict(name=col, type=t, nullable=True) for col, t in cols.items()])
    for name, cols in TABLES.items()
])

# The aggregate stage can be implicit. Repeated labels stay in target order.
# Final sorting can reference visible targets and hidden grouped values.
VALID = [
    "SELECT bucket, tick, sum(qty), sum(sum(qty)) OVER (PARTITION BY bucket ORDER BY tick) "
    "FROM samples GROUP BY bucket, tick ORDER BY 1, 2",
    "SELECT bucket AS b, sum(sum(tick)) OVER w AS total, avg(qty) AS mean "
    "FROM samples GROUP BY bucket WINDOW w AS (ORDER BY bucket) ORDER BY b",
    "SELECT sum(count(qty)) OVER () FROM samples WHERE tick < 5",
    "SELECT bucket, sum(tick)+sum(qty) AS points, rank() OVER (ORDER BY sum(tick)+sum(qty)) "
    "FROM samples GROUP BY bucket ORDER BY bucket",
    "SELECT avg(tick) OVER (PARTITION BY bucket ORDER BY tick / 10) FROM samples WHERE tick > 0",
    "SELECT sum(n/3) OVER (PARTITION BY bucket ORDER BY n/3 ROWS UNBOUNDED PRECEDING), "
    "last_value(n/3) OVER (PARTITION BY bucket ORDER BY n/3 RANGE UNBOUNDED PRECEDING) "
    "FROM (SELECT DISTINCT bucket, tick AS n FROM samples) AS d",
    "SELECT sum(reading) OVER (ORDER BY tick ROWS (SELECT step FROM offsets ORDER BY step LIMIT 1) "
    "+ 1 PRECEDING) FROM samples",
    "SELECT lead(reading, (SELECT step FROM offsets WHERE tick = s.tick)) OVER "
    "(PARTITION BY bucket ORDER BY tick) FROM samples AS s",
    "SELECT lead(tick, (SELECT bucket FROM offsets WHERE tick = s.tick)) OVER "
    "(ORDER BY tick) FROM samples s",
    # The projected inner bucket is smallint. The identically named outer
    # bucket is int, so choosing the wrong scope changes the result type.
    "SELECT lead((SELECT bucket FROM offsets WHERE tick = s.tick), 1) OVER "
    "(ORDER BY tick/2) FROM samples s",
    "SELECT (SELECT bucket FROM offsets WHERE tick = s.tick) AS shift, "
    "avg(tick) OVER (ORDER BY tick/2) FROM samples s",
    "SELECT lead((SELECT bucket FROM offsets s WHERE s.tick = tick), 1) OVER "
    "(ORDER BY tick/2) FROM samples s",
    "SELECT bucket, sum(sum(bucket)) OVER (ORDER BY bucket GROUPS BETWEEN 1 PRECEDING AND CURRENT ROW) "
    "FROM offsets GROUP BY bucket",
    "SELECT sum(sum(tick)) OVER () FROM samples GROUP BY bucket ORDER BY bucket",
    "SELECT sum(sum(tick)) OVER () FROM samples GROUP BY bucket ORDER BY sum(tick)",
    "SELECT sum(sum(tick)) OVER () FROM samples GROUP BY bucket ORDER BY sum(tick)+sum(qty)",
    "SELECT sum(sum(tick)) OVER () FROM samples ORDER BY sum(qty)",
    "SELECT sum(sum(tick)) OVER (), row_number() OVER (ORDER BY bucket) FROM samples GROUP BY bucket",
    "SELECT sum(sum(tick)) OVER w, row_number() OVER w FROM samples GROUP BY bucket "
    "WINDOW w AS (ORDER BY bucket)",
    "SELECT sum(sum(tick)) OVER (), percent_rank() OVER (ORDER BY bucket), "
    "cume_dist() OVER (ORDER BY bucket) FROM samples GROUP BY bucket",
]
INVALID = [
    ("SELECT count() OVER () FROM offsets", "42809"),
    ("SELECT pg_catalog.count() OVER () AS empty_count FROM samples s", "42809"),
]

# Deliberately omit routineRegistry and functional-dependency metadata.
# These cases must not borrow evidence from another input or query level.
DEFER = [
    ("SELECT bucket, sum(sum(tick)) OVER (PARTITION BY qty) FROM samples GROUP BY bucket", "42803"),
    ("SELECT bucket, sum(count(qty)) OVER () FROM samples", "42803"),
    ("SELECT avg(tick) OVER (ORDER BY sum(qty)+1) FROM samples", "42803"),
    ("SELECT sum(sum(tick)) OVER w FROM samples GROUP BY bucket WINDOW w AS (ORDER BY qty)", "42803"),
    ("SELECT sum(row_number() OVER ()) OVER () FROM samples", "42P20"),
    ("SELECT rank() OVER (ORDER BY row_number() OVER ()) FROM samples", "42P20"),
    ("SELECT sum(sum(sum(tick))) OVER () FROM samples", "42803"),
    ("SELECT sum(qty) OVER (ORDER BY tick ROWS (SELECT samples.tick) PRECEDING) FROM samples", "42P10"),
    ("SELECT lead(tick, (SELECT step FROM offsets s WHERE s.reading = tick)) OVER () FROM samples s", "42703"),
    ("SELECT sum(sum(tick)) OVER () FROM samples GROUP BY bucket ORDER BY 2", "42P10"),
    ("SELECT sum(tick) OVER (ORDER BY tick ROWS lag_by(1) PRECEDING) FROM samples", "42883"),
    ("SELECT custom_rank(tick) OVER (PARTITION BY bucket) FROM samples", "42883"),
    ("SELECT sum(sum(tick)) OVER () FROM samples GROUP BY bucket ORDER BY tick", "42803"),
    ("SELECT sum(sum(tick)) OVER () FROM samples GROUP BY bucket ORDER BY sum(sum(tick))", "42803"),
    ("SELECT sum(sum(tick)) OVER (), row_number() OVER (ORDER BY tick) FROM samples GROUP BY bucket", "42803"),
    ("SELECT sum(sum(tick)) OVER (), sum(sum(qty)) OVER () FROM samples GROUP BY bucket ORDER BY sum", "42702"),
    ("SELECT avg(tick) OVER (ORDER BY tick / 10) FROM samples ORDER BY sum(qty)", "42803"),
]


def cases():
    return ([("valid", sql, "00000") for sql in VALID]
            + [("invalid", *row) for row in INVALID]
            + [("unsupported", *row) for row in DEFER])


def setup(conn):
    conn.execute("SET search_path = public")
    for table, columns in TABLES.items():
        fields = ", ".join(f"{col} {typ}" for col, typ in columns.items())
        conn.execute(f"CREATE TABLE {table} ({fields})")


def verify(mode, sql, state, native, contract, checked):
    detail = (sql, native, contract, checked)
    require(contract["status"] == mode, detail)
    if mode == "unsupported":
        # Earlier executable checks can independently reject a statement,
        # but neither tier has a supplied window derivation for this input.
        require(checked["status"] == "unsupported" or
                (checked["status"] == "rejected" and checked["diagnostic"]["code"] == "expanded.rejected"),
                detail)
        for doc in (contract, checked):
            require(doc["profile"] != PROFILE and "outputColumns" not in doc and
                    doc["evidence"] == "none", detail)
        return
    require(checked["status"] == ("checked" if mode == "valid" else "rejected"), detail)
    for doc in (contract, checked):
        require(doc["profile"] == PROFILE and doc["externalConditions"], detail)
        if mode == "invalid":
            require(doc["diagnostic"]["code"] == "postgresql." + state and
                    "outputColumns" not in doc and doc["evidence"] == "none", detail)
            continue
        cols = doc["outputColumns"]
        require(doc["catalogUnchanged"] and doc["outputCollations"] == [None] * len(cols)
                and len(cols) == len(native["columns"])
                and all(c["name"] == label and same_type(c["type"], typ)
                        for c, (label, typ) in zip(cols, native["columns"], strict=True)), detail)
    if mode == "valid":
        require(contract["evidence"] == "declarative-derivation" and contract["typePrecision"] == "exact"
                and checked["evidence"] == "checker-acceptance"
                and contract["outputColumns"] == checked["outputColumns"], detail)


def replay(binary, path, conn):
    inputs = cases()
    originals = [sql for _, sql, _ in inputs]
    parsed = typed(binary, path, originals)
    rendered = typed(binary, path, [item["canonical"] for item in parsed])
    cache, syntax, native, reports = {}, [], [], []
    for (mode, sql, state), item, back in zip(inputs, parsed, rendered, strict=True):
        canonical = item["canonical"]
        require(back["ast"] == item["ast"] and back["canonical"] == canonical, ("typed round trip", sql))
        syntax.append([item["ast"], canonical])
        observations, pairs = [], []
        for spelling, row in ((sql, item), (canonical, back)):
            observed = observe(conn, spelling, cache)
            if state == "00000":
                require(observed["status"] == "described" and observed["parameters"] == [], (sql, observed))
            else:
                require(observed == dict(status="prepare_error", sqlstate=state), (sql, observed, state))
            observations.append(observed)
            pair = [assurance(binary, spelling, tier, path) for tier in ("contract", "checked")]
            require(row["static"] == pair[0], ("script disagrees with contract", spelling, row["static"], pair[0]))
            verify(mode, spelling, state, observed, *pair)
            pairs.append(pair)
        require(observations[0] == observations[1] and pairs[0] == pairs[1], ("canonical changed", sql))
        native.append(observations[0])
        reports.append(pairs[0])
    return syntax, native, reports


def run(args, root):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    path = root / "schema.json"
    path.write_text(json.dumps(SCHEMA))
    with local_cluster(args.local_bin) as conn:
        setup(conn)
        syntax, native, reports = replay(args.binary, path, conn)
    contexts = sorted(fingerprint([SCHEMA, sql]) for _, sql, _ in cases())
    counts = Counter(contract["status"] for contract, _ in reports)
    states = Counter(o.get("sqlstate", "00000") for o in native)
    size = len(contexts)
    boundaries = [pair for pair in reports if pair[0]["status"] == "unsupported"]
    require(len(set(contexts)) == size and counts == dict(valid=20, invalid=2, unsupported=17), counts)
    require(fingerprint(contexts) == CONTEXTS, ("changed window inputs", fingerprint(contexts)))
    require(fingerprint(native) == NATIVE, ("changed PostgreSQL observations", fingerprint(native)))
    require(fingerprint(boundaries) == BOUNDARIES, ("changed deferred reports", fingerprint(boundaries)))
    require(digest(args.binary) == binary and digest(args.local_bin / "postgres") == pg, "executables changed")
    return dict(binarySha256=binary, postgresSha256=pg, serverVersion=160015, driverSha256=digest(Path(__file__)),
                contexts=size, contextsSha256=CONTEXTS, syntaxSha256=fingerprint(syntax),
                reportsSha256=fingerprint(reports), nativeSha256=NATIVE, boundariesSha256=BOUNDARIES, counts=counts,
                checked=Counter(x["status"] for _, x in reports), sqlstates=states,
                nativeChecks=2 * size, typedChecks=2 * size, assuranceChecks=4 * size)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as folder:
        result = run(args, Path(folder))
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("Supplied window expressions", result["contexts"], result["counts"], result["sqlstates"])
