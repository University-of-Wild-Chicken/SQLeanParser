#!/usr/bin/env python3
"""Time input boundaries, POSIX zone spellings and SET TimeZone on PG16.15.

Parse and Describe SELECT expressions without execution. In particular
date_bin can fail at evaluation even if its arguments are well typed.
Only the fixed SET forms are executed and all settings are rolled back.
"""
import argparse
from collections import Counter
from itertools import product
import json
import subprocess
from pathlib import Path

from check_assurance_cli import EXE, ROOT
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_local_fixture_coverage import FIRST_INSTANT, inputs
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

PIN = "571dc6a8369c4b88e8a26abaf00bd25d971c20ed8c74c1098949dc3e978d4ff6"
CALLS = {"s3617", "s3802", "s3819"} | {f"s{i}" for i in range(3806, 3812)}
CALLS_PIN = "1e2506f1aa03f5ee0fe29c2946ae0d219fc5341cc77f1f2e8b20ae5c546db33f"
EXTRA = [
    ("SELECT generate_series(1,10) LIMIT 3", None),
    ("SELECT generate_series(1,10) OFFSET 2 LIMIT 3", None),
    ("SELECT unnest(ARRAY[1,2]) LIMIT NULL OFFSET 0", None),
    ("SELECT generate_series(1,10) LIMIT 1 OFFSET 2", None),
    ("SELECT make_timestamptz(2000,1,1,1,2,3)", None),
    ("SELECT pg_catalog.make_timestamptz(2000,1,1,1,2,3.0,'UTC')", None),
    ("SELECT '12:00:60'::time", None), ("SELECT '12:00:60.1'::time", None),
    ("SELECT '24:00:60'::time", "22008"), ("SELECT '23:59:60.000001'::time", "22008"),
    ("SELECT '2022-03-01+16'::timestamptz", "22009"), ("SELECT '2022-03-01+04:00'::timestamptz", None),
    ("SELECT '294276-12-31 16:00:00-08'::timestamptz", "22008"),
    ("SELECT '4714-11-24 00:00:00+01 BC'::timestamptz", "22008"),
    ("SELECT '4714-11-23 23:59:59-01 BC'::timestamptz", None),
    ("SELECT '4714-11-24 00:00:00-01 BC'::timestamptz", None),
    ("SELECT '4714-11-23 15:59:59.999999-08 BC'::timestamptz", "22008"),
    (FIRST_INSTANT, None),
    ("SELECT '4714-11-23 16:00:00.000001-08 BC'::timestamptz", None),
    ("SELECT 'Sat Jul 11 12:34:56 UTC 2001'::timestamptz", None),
    ("SET TIME ZONE '+11:15'", None), ("SET TIME ZONE '-00:05'", None),
    ("SET TIMEZONE = 'europe/moscow'", None),
]


def pair(binary, text):
    left = typed(binary, text)
    right = typed(binary, left["canonical"])
    require(left["ast"] == right["ast"] and left["canonical"] == right["canonical"], text)
    return text, left["canonical"]


def cases(binary, vendored):
    staged = inputs(vendored)
    calls = [pair(binary, r["sql"]) for r in staged if r["case"] in CALLS]
    require(len(calls) == 9 and fingerprint(calls) == CALLS_PIN, "temporal calls changed")
    rows = [r for r in staged
            if r["previous"] and r["previous"][0][1][1] in ("literal_input", "guc_catalog")]
    pairs = [pair(binary, r["sql"]) for r in rows]
    require(len(rows) == 54 and fingerprint(pairs) == PIN, ("temporal selection drift", fingerprint(pairs)))
    return [(c, None) for c in calls] + [(forms, "22008" if r["case"] in {"s3450", "s3959"} else None)
            for r, forms in zip(rows, pairs, strict=True)] + [(pair(binary, t), code) for t, code in EXTRA]


def observe(db, sql):
    import psycopg
    if sql.strip().upper().startswith("SET "):
        with db.transaction(force_rollback=True):
            db.execute(sql)
            return None, db.execute("SHOW TimeZone").fetchone()[0]
    r = db.pgconn.prepare(b"", sql.encode())
    state = r.error_field(psycopg.pq.DiagnosticField.SQLSTATE)
    if state:
        return state.decode(), None
    desc = db.pgconn.describe_prepared(b"")
    return None, [desc.ftype(i) for i in range(desc.nfields)]


def check(result, observed, good, bad):
    state, value = observed
    require(result["status"] == (bad if state else good), (observed, result))
    if state:
        require(result["diagnostic"]["code"] == "postgresql." + state, result)
    elif isinstance(value, str):
        e, = [e for e in result["outputSessionSettings"]["entries"] if e["name"] == "TimeZone"]
        require(e["current"] == {"display": value, "overridden": True}, (e, value))
    else:
        expected = {1082: "date", 16: "bool", 23: "int32", 25: "text", 1114: "timestamp", 1083: "time", 1184: "timestamp with time zone", 1266: "time with time zone"}
        require([c["type"] for c in result["outputColumns"]] == [expected[x] for x in value], (value, result))


def clock_cases():
    clocks = ["00:00:00", "12:00:00", "00:00:60", "12:01:60", "12:01:60.123", "23:59:60",
              "23:59:60.1", "23:59:60.0000009", "23:59:59", "24:00:00", "23:58:60.999",
              "235960", "120060", "120060.01"]
    zones = ["", "+01", "-01", "+15:59", "-15:59", "+00", " UTC", " PST", " MSK", " Europe/Moscow"]
    for ty, time, zone in product(["time", "timetz", "timestamp", "timestamptz", "date"], clocks, zones):
        if ty in ("time", "timetz"):
            yield ty, time + zone
        yield ty, "2001-02-03 " + time + zone
    limits = [("4714-11-23", " BC"), ("4714-11-24", " BC"), ("294276-12-31", ""), ("294277-01-01", "")]
    for (day, era), time, zone in product(limits, clocks, zones):
        yield "timestamptz", day + " " + time + zone + era
    for zone in ["UTC", "PST", "PDT", "GMT", "MSK", "Europe/Moscow", "Europe/Prague", "America/Los_Angeles",
                 "GMT+10", "GMT-10", "PST+8", "PST-11", "PST+13:59", "PST-01:05", "+01", "-04:03"]:
        for time in clocks:
            yield "timestamptz", f"Sat Jul 11 {time} {zone} 2001"
    for zone in ["-00", "-04", "-04:00", "-04:61", "+00", "+04", "+04:00", "+04:61", "+16", "+15:59", "+20:61"]:
        yield "timestamptz", "2001-01-01" + zone


def thresholds():
    # Seconds east of UTC immediately adjacent to each range boundary.
    # The server must accept the first representable instant and reject
    # the next smaller one. The upper boundary reverses this ordering.
    for zone, low, high in [("MSK", 10800, 10800), ("Europe/Moscow", 9017, 10800),
                            ("Europe/Prague", 3464, 3600), ("Europe/Helsinki", 5989, 7200),
                            ("America/New_York", -17762, -18000), ("America/Los_Angeles", -28378, -28800)]:
        for lower, offset in [(True, low), (False, high)]:
            for delta in (-1, 0):
                t = offset + delta
                day = (("4714-11-23" if t < 0 else "4714-11-24") if lower else
                       ("294276-12-31" if t < 0 else "294277-01-01"))
                hh, rest = divmod(t % 86400, 3600)
                mm, ss = divmod(rest, 60)
                era = " BC" if lower else ""
                literal = f"{day} {hh:02}:{mm:02}:{ss:02} {zone}{era}"
                yield ("timestamptz", literal), None if lower == (delta == 0) else "22008"


def scripts(binary, texts):
    for start in range(0, len(texts), 32):
        group = texts[start:start + 32]
        result = subprocess.run([binary, "--postgres-typed"], text=True, check=True, timeout=60,
                                input=";".join(q.removesuffix(";") for q in group), capture_output=True)
        items = json.loads(result.stdout)["statements"]
        require(len(items) == len(group), group)
        yield from items


def matrix(db, binary):
    limits = dict(thresholds())
    cols = list(clock_cases()) + list(limits)
    require(len(limits) == 24 and len(cols) == 1799, len(cols))
    queries = [f"SELECT '{literal}'::{ty}" for ty, literal in cols]
    left = list(scripts(binary, queries))
    printed = [i["canonical"] for i in left]
    counts = Counter()
    for n, (q, a, b) in enumerate(zip(queries, left, scripts(binary, printed), strict=True)):
        require(a["ast"] == b["ast"] and b["canonical"] == printed[n], q)
        expected = observe(db, q)
        require(expected == observe(db, printed[n]), q)
        if cols[n] in limits:
            require(expected[0] == limits[cols[n]], (q, expected))
        counts[expected[0] or "00000"] += 1
        for item in (a, b):
            try:
                check(item["static"], expected, "valid", "invalid")
            except AssertionError as error:
                raise AssertionError((q, item["canonical"], error)) from error
    require(counts == {"00000": 1168, "22008": 500, "22007": 128, "22009": 3}, counts)
    return counts


def main():
    import psycopg
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--vendored-report", type=Path, default=ROOT / ".lake/postgresql-vendored-statements.json")
    args = p.parse_args()
    pairs = cases(args.binary, args.vendored_report)
    with connection(args, utc=True) as pg, psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                                                 dbname="postgres", autocommit=True) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        for forms, expected in pairs:
            first, second = [observe(db, f) for f in forms]
            require(first == second and first[0] == expected, (forms, first, second))
            for f in forms:
                check(typed(args.binary, f)["static"], first, "valid", "invalid")
                for tier, good, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
                    check(assurance(args.binary, f, tier), first, good, bad)
        counts = matrix(db, args.binary)
    print("63 newly decided temporal pairs, one corrected fixture, 22 adjacent controls and 1799 clock pairs passed", counts)


if __name__ == "__main__":
    main()
