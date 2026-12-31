#!/usr/bin/env python3
"""Check set-valued expressions and non-executing grouped destinations on PostgreSQL 16.15."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import describe, direct, verify
from check_supplied_plans_cli import FORMATS

SETS = "sqlean-pg16-supplied-set-targets-v0.1"
DESTINATION = "sqlean-pg16-supplied-plan-destination-v0.1"
EXPLAIN = "sqlean-pg16-explain-v0.1"
TABLES = [dict(name="src", columns=[dict(name=n, type=t, nullable=True)
                                    for n, t in (("i", "int"), ("j", "bigint"), ("txt", "text"))])]


def cases():
    for statement in (
        "SELECT generate_series(1, i), ARRAY(SELECT generate_series(1, i)) FROM src ORDER BY j",
        "SELECT generate_series(1, a.j) AS n, ARRAY(SELECT generate_series(1, a.j)) AS ns FROM src a ORDER BY 1",
        "SELECT unnest(ARRAY[]::integer[]) + 1 AS pathkey FROM src t1 JOIN src t2 ON true ORDER BY pathkey",
        "SELECT unnest(ARRAY[2,3]::bigint[]) * 4 AS product FROM src ORDER BY product",
        "SELECT generate_series(1, i) - 1 AS x FROM src ORDER BY x",
    ):
        yield statement, SETS, None
        yield "EXPLAIN (COSTS OFF) " + statement, SETS, "TEXT"
    for dest in (
        "SELECT length(txt) INTO output_data FROM src GROUP BY length(txt)",
        "CREATE TABLE output_data AS SELECT length(txt) FROM src GROUP BY length(txt)",
        "CREATE MATERIALIZED VIEW output_data AS SELECT length(txt) FROM src GROUP BY length(txt)",
    ):
        for fmt in FORMATS:
            yield f"EXPLAIN (FORMAT {fmt}, COSTS OFF) " + dest, DESTINATION, fmt


GUARDS = (
    "EXPLAIN ANALYZE CREATE TABLE output_data AS SELECT length(txt) FROM src GROUP BY length(txt)",
    "EXPLAIN CREATE TABLE src AS SELECT length(txt) FROM src GROUP BY length(txt)",
    "EXPLAIN CREATE TABLE missing.output_data AS SELECT length(txt) FROM src GROUP BY length(txt)",
    "EXPLAIN CREATE MATERIALIZED VIEW output_data AS SELECT length(missingcol) FROM src GROUP BY length(missingcol)",
    "EXPLAIN SELECT length(txt) INTO output_data FROM src GROUP BY i",
    "SELECT unnest(ARRAY[]::integer[]) + 1 AS x FROM src ORDER BY 2",
    "SELECT unnest(ARRAY[]::integer[]) + 1 AS x FROM src ORDER BY missingcol",
    "SELECT generate_series(1, i), ARRAY(SELECT generate_series(1, bad.i)) FROM src",
    "SELECT generate_series(1, i), ARRAY(SELECT generate_series(1, i)) FROM src a JOIN src b ON true",
)


def replay(args, path):
    pg, parser = digest(args.local_bin / "postgres"), digest(args.binary)
    observations, boundaries = [], []
    with local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, "PostgreSQL 16.15 required")
        db.execute("CREATE TABLE src(i int, j bigint, txt text)")
        for schema in (dict(tables=TABLES), dict(tables=TABLES, routineRegistry=dict(searchPath=["public"], definitions=[]))):
            path.write_text(json.dumps(schema))
            samples = list(cases()) + [(sql, None, None) for sql in GUARDS]
            left = typed(args.binary, path, [sql for sql, _, _ in samples])
            right = typed(args.binary, path, [t["canonical"] for t in left])
            for (sql, profile, fmt), a, b in zip(samples, left, right, strict=True):
                form = a["canonical"]
                result = a["static"]
                require(a["ast"] == b["ast"] and form == b["canonical"] and result == b["static"],
                        ("typed round trip", sql, a, b))
                native = describe(db, sql)
                require(native == describe(db, form), ("native round trip", sql, native))
                if profile is None:
                    require(result.get("explainedProfile") != DESTINATION and result.get("profile") != SETS,
                            ("guard escaped", sql, result))
                    if native[0] != "00000":
                        require(result["status"] in ("invalid", "unsupported"), (sql, native, result))
                    boundaries.append([schema, sql, form, result, native])
                    continue
                require(result["status"] == "valid" and result["catalogUnchanged"] and result["externalConditions"]
                        and result["evidence"] == "declarative-derivation" and result["typePrecision"] == "exact"
                        and "outputCatalog" not in result and "outputTableNamespace" not in result, (sql, result))
                if fmt is not None:
                    typ, oid = FORMATS[fmt]
                    require(native == ["00000", [["QUERY PLAN", oid, -1]]] and result["profile"] == EXPLAIN
                            and result["explainedProfile"] == profile and result["outputColumns"] ==
                            [dict(name="QUERY PLAN", type=typ, nullable=False)], (sql, native, result))
                else:
                    require(result["profile"] == profile, (sql, result))
                    verify(result, native, sql)
                checked = direct(args.binary, path, dict(sql=sql, canonical=form), result)
                require(checked["catalogUnchanged"] and checked["profile"] == result["profile"]
                        and checked.get("explainedProfile") == result.get("explainedProfile"), (sql, checked))
                observations.append([schema, sql, form, native, result, checked])
            require(db.execute("SELECT to_regclass('public.output_data') IS NULL").fetchone() == (True,),
                    "EXPLAIN created a destination")
    require(pg == digest(args.local_bin / "postgres") and parser == digest(args.binary), "changed executable")
    require(len(observations) == 44 and len(boundaries) == 18, "missing controls")
    total = len(observations) + len(boundaries)
    return dict(serverVersion=160015, binarySha256=parser, postgresSha256=pg, driverSha256=digest(Path(__file__)),
                contexts=total, accepted=len(observations), guardCounts=Counter(r[3]["status"] for r in boundaries),
                typedChecks=2 * total, nativeChecks=2 * total, directAssuranceChecks=4 * len(observations),
                outcomesSha256=fingerprint(observations), boundarySha256=fingerprint(boundaries))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as tmp:
        result = replay(args, Path(tmp) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Verified", result["accepted"], "projections and plans, guards", result["guardCounts"])
