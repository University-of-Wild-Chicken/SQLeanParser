#!/usr/bin/env python3
"""Compare stock catalog queries through libpq Parse and Describe only.

The selected statements include process-management, advisory lock and
notification routines. Never bind or execute any of the input statements.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE
from check_initial_scalar_calls_cli import typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import load_cases, require

PROFILE = "sqlean-pg16-initial-describe-v0.1"
INDICES = [
    6249, 6360, 6362, 6410, 6411, 6412, 6413, 6414, 6420, 6577, 6578, 6580, 6582, 6583,
    7068, 7093, 7094, 7095, 7096, 7625, 7626, 7628, 7715, 7759, 7789, 7792, 7797,
    7798, 7799, 7963, 7964, 8168, 8185, 8204, 9783, 9784, 9791, 11826, 11860, 12457,
]
PIN = "b1f48e35622d9905dba0737a78d0475dd47c2271faa7d3a6eb876b5555eb7a4a"
CONTROLS = [
    "SELECT count(*) FROM pg_class WHERE relkind = $1 AND relname = $1",
    "SELECT count(*) FROM pg_class WHERE relname = $1 AND relkind = $1",
    "SELECT pg_advisory_xact_lock($1) AS locked",
    "SELECT relname FROM pg_catalog.pg_class WHERE relname = $1 AND relname = $1",
    "SELECT count(*) FROM pg_class WHERE relkind = $2 AND relname = $1",
    "SELECT exists(SELECT 1 FROM pg_namespace WHERE nspname = $1)",
    "SELECT table_name AS tbl FROM information_schema.columns WHERE column_name LIKE $1",
    "WITH x AS (SELECT unnest($1::text[]) AS s) SELECT s FROM x ORDER BY s",
    "WITH RECURSIVE series(n) AS (SELECT 10 UNION ALL SELECT n + 2 FROM series WHERE n < 15) "
    "SELECT min(n) AS least_n FROM series",
    "SELECT '12:23:34 PDT'::timetz AS local_time",
    "SELECT '4714-11-24 00:00:01 BC'::timestamp",
    "SELECT '2050-07-10 17:32:01 Europe/Helsinki'::timestamptz",
    "SELECT absent_builtin(z => $1)",
    "CALL absent_proc(x => $1, y => $2)",
    "CALL absent_proc(no_schema.call_me('x'))",
]
# These have an independent native failure. Missing inference or an unknown
# construct may be deferred, but it must never be promoted to a success.
BOUNDARIES = [
    "SELECT pg_advisory_xact_lock($2)",
    "SELECT pg_advisory_xact_lock($1), $1::boolean",
    "SELECT relname FROM pg_class a JOIN pg_class b ON a.oid=b.oid WHERE a.relname=$1",
    "SELECT a.relname FROM pg_class a JOIN pg_class a ON true WHERE a.relname=$1",
    "WITH a AS (SELECT $1::text AS x) SELECT y FROM a",
    "WITH t AS (SELECT unnest($1::text[]) AS v) SELECT v FROM t ORDER BY 2",
    "WITH RECURSIVE t(n) AS (SELECT 1 UNION ALL SELECT n+1 FROM t WHERE n<3) "
    "SELECT n, min(n) FROM t",
    "SELECT pg_notify($1::text,$2::text) WHERE $3::text",
    "SELECT absent_builtin(z => $1, z => $2)",
    "SELECT '25:10:00 PDT'::timetz",
    "SELECT '4714-11-23 23:59:59 BC'::timestamp",
]


def same(actual, expected):
    aliases = {"timetz": "time with time zone", "timestamptz": "timestamp with time zone"}
    return same_type(aliases.get(actual, actual), expected)


def compare(sql, native, reply, tier):
    valid, invalid = ("checked", "rejected") if tier == "checked" else ("valid", "invalid")
    if native["status"] == "prepare_error":
        require(reply["status"] == invalid and
                reply["diagnostic"]["code"] == "postgresql." + native["sqlstate"], (sql, reply, native))
        return
    require(native["status"] == "described" and reply["status"] == valid, (sql, reply, native))
    model = reply["outputColumns"]
    require(len(model) == len(native["columns"]) and all(
        col["name"] == name and same(col["type"], ty)
        for col, (name, ty) in zip(model, native["columns"])), (sql, reply, native))
    inferred = reply.get("inferredParameterTypes", [])
    require(len(inferred) == len(native["parameters"]) and all(
        same(a, b) for a, b in zip(inferred, native["parameters"])), (sql, inferred, native))
    if reply["profile"] == PROFILE:
        require(reply["catalogUnchanged"] and reply["externalConditions"] and
                "inferredParameterTypes" in reply, (sql, reply))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    corpus = list(dict.fromkeys(r["sql"] for r in load_cases()))
    inputs = [corpus[i] for i in INDICES]
    require(hashlib.sha256(json.dumps(inputs, ensure_ascii=False, separators=(",", ":")).encode()).hexdigest()
            == PIN, "changed description cohort")
    cases = inputs + CONTROLS
    rows = list(typed(args.binary, cases))
    printed = [r["canonical"] for r in rows]
    rerun = list(typed(args.binary, printed))
    counts = Counter()
    types = {}
    with connection(args, utc=True) as pg, TemporaryDirectory() as tmp, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
            autocommit=True, options="-c default_transaction_read_only=on") as db:
        require(db.info.server_version == 160015, db.info.server_version)
        for i, (source, original, rendered, replay) in enumerate(zip(cases, rows, printed, rerun, strict=True)):
            native = observe(db, source, types)
            require(observe(db, rendered, types) == native, (source, rendered, native))
            for sql, record in [(source, original), (rendered, replay)]:
                compare(sql, native, record["static"], "typed")
                for tier in ("contract", "checked"):
                    result = subprocess.run([args.binary, "--assurance", tier], input=sql, text=True,
                                            timeout=30, capture_output=True)
                    require(result.returncode == int(native["status"] == "prepare_error"),
                            (sql, result.returncode, result.stdout, result.stderr))
                    compare(sql, native, json.loads(result.stdout), tier)
            if i < len(inputs):
                counts[native["status"]] += 1
        for sql, record in zip(BOUNDARIES, typed(args.binary, BOUNDARIES), strict=True):
            native = observe(db, sql, types)
            require(native["status"] == "prepare_error", (sql, native))
            model = record["static"]
            require(model["status"] in {"unsupported", "invalid"}, (sql, native, model))
            if model["status"] == "invalid" and model["diagnostic"]["code"].startswith("postgresql."):
                compare(sql, native, model, "typed")
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        for record in typed(args.binary, inputs, empty):
            require(record["static"]["profile"] != PROFILE, record["static"])
    require(counts == {"described": 32, "prepare_error": 8}, counts)
    print("PASS PostgreSQL 16.15 Parse and Describe", counts, len(CONTROLS), "variants,",
          len(BOUNDARIES), "negative controls and", len(inputs), "explicit schema exclusions")


if __name__ == "__main__":
    main()
