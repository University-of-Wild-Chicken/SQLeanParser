#!/usr/bin/env python3
"""Check isolation-spec calls against a private PostgreSQL 16.15 postmaster.

Describe and EXPLAIN queries without executing them. Roll back each SQL
function definition and never invoke it. Pin both renderings before either
is sent to the server, including the independent variations below.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_postgresql_isolation_statements import inventory
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

PROFILE = "sqlean-pg16-isolation-calls-v0.1"
# One-based statement ordinal in the exact file, including setup commands.
# Ranges precede target calls. A string is the expected absent callee.
CASES = [
    ("async-notify", 40, [3296]),
    ("async-notify", 41, [1067, 3036, 2147]),
    ("ddl-dependency-locking", 31, "f"),
    ("deadlock-parallel", 1, [3090]),
    ("deadlock-parallel", 2, [3089]),
    ("insert-conflict-specconflict", 3, [1067, 2311, 2335]),
    ("insert-conflict-specconflict", 8, [1067, 1067, 2886]),
    ("pub-concurrent-drop", 11, [6119]),
    ("temp-schema-cleanup", 8, [2880]),
    ("tuplelock-update", 5, [2880, 2880, 2880]),
]
VARIANTS = [
    ("SELECT pg_catalog.pg_advisory_lock_shared(a.i,b.j),a.i,b.j "
     "FROM generate_series(1,3) a(i) CROSS JOIN generate_series(5,2,-1) b(j)", [1067, 1066, 2887]),
    ("SELECT pg_advisory_lock_shared('pg_catalog.pg_proc'::regclass::bigint)", [2881]),
    ("SELECT p.relid::regclass AS t FROM pg_get_publication_tables('p','q') p ORDER BY t", [6119]),
    ("CREATE FUNCTION public.guard_key(int,int) RETURNS int LANGUAGE SQL "
     "AS 'SELECT pg_advisory_xact_lock_shared($2,$1); SELECT 9' PARALLEL SAFE", [3094]),
    ("CREATE FUNCTION fresh() RETURNS int LANGUAGE SQL RETURN absent_key() + 3", "absent_key"),
    ("SELECT count(pg_notify('ready', x.n::text)) FROM generate_series(3,7) x(n)", [1067, 3036, 2147]),
    ("SELECT pg_notification_queue_usage() > -1 AS pending", [3296]),
    ("SELECT pg_advisory_xact_lock(22,77), 2 AS k", [3093]),
]
REVIEWED = "99a1521ab8bfdda60fa7a2b3b3cd92fcba822396de8b024eda3033527c1f28cd"
TYPES = {16: "bool", 20: "bigint", 23: "int32", 25: "text", 2205: "regclass", 2278: "void"}


def pairs(binary, path):
    rows = {(r["source"], r["ordinal"]): r["sql"] for r in inventory()[1]}
    cases = [(rows[(file + ".spec", index)], calls) for file, index, calls in CASES] + VARIANTS
    sources = [q for q, _ in cases]
    first = typed(binary, path, sources, None)
    canonical = [item["canonical"] for item in first]
    second = typed(binary, path, canonical, None)
    require(all(a["ast"] == b["ast"] and a["canonical"] == b["canonical"]
                for a, b in zip(first, second, strict=True)), "canonical call changed")
    reviewed = [(sql, printed, expected) for (sql, expected), printed in zip(cases, canonical, strict=True)]
    require(fingerprint(reviewed) == REVIEWED, ("review source and canonical SQL", fingerprint(reviewed)))
    return reviewed


def inventory_check(db):
    require(db.execute("""SELECT current_schemas(true)=ARRAY['pg_catalog','public']::name[]
        AND current_setting('check_function_bodies')='on'
        AND NOT EXISTS(SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
        AND NOT EXISTS(SELECT FROM pg_publication)""").fetchone() == (True,), "unexpected initial state")
    procs = db.execute("""SELECT oid,proname,proargtypes::text,prorettype,proretset,prokind,
        provariadic,proargnames,proallargtypes,proargmodes FROM pg_proc WHERE proname=ANY(%s)
        AND pronamespace='pg_catalog'::regnamespace ORDER BY oid""", ([
        "pg_notification_queue_usage", "pg_notify", "pg_advisory_lock", "pg_advisory_lock_shared",
        "pg_advisory_xact_lock", "pg_advisory_xact_lock_shared", "pg_get_publication_tables",
        "md5", "array_agg", "count", "generate_series"],)).fetchall()
    casts = db.execute("""SELECT castsource,casttarget,castcontext,castmethod
        FROM pg_cast WHERE castsource IN (23,26,2205) AND casttarget IN (20,701,2205)
        ORDER BY castsource,casttarget""").fetchall()
    catalog = fingerprint([procs, casts])
    require(catalog == "31b2db0a3615b7b0846b51cb94231251cf8018505cca22ef1f915ffb3f8c823e", ("pg_proc/pg_cast changed", catalog))
    return catalog


def observe(db, sql, expected):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            if sql.lower().startswith("create "):
                db.execute(sql)
                require(isinstance(expected, list), ("expected creation failure", sql))
                row, = db.execute("""SELECT jsonb_build_object(
                    'schema',n.nspname,'name',p.proname,'inputs',p.proargtypes::int[],
                    'result',p.prorettype::int,'source',p.prosrc,'parallel',p.proparallel)
                    FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace
                    WHERE n.nspname='public' AND p.prolang=14 AND p.prokind='f'
                    AND NOT p.proretset""").fetchone()
                return dict(state="00000", registration=row)
            require(sql.lower().startswith("select "), sql)
            db.execute("EXPLAIN " + sql)
            result = db.pgconn.prepare(b"", sql.encode())
            require(result.status == psycopg.pq.ExecStatus.COMMAND_OK, result.error_message)
            desc = db.pgconn.describe_prepared(b"")
            require(desc.status == psycopg.pq.ExecStatus.COMMAND_OK, desc.error_message)
            columns = [(desc.fname(i).decode(), desc.ftype(i)) for i in range(desc.nfields)]
            return dict(state="00000", columns=columns)
    except psycopg.Error as error:
        require(isinstance(expected, str) and error.sqlstate == "42883" and
                expected + "()" in error.diag.message_primary, (sql, error))
        return dict(state=error.sqlstate, missingFunction=expected)


def compare(doc, expected, observed, tier, sql):
    rejected = observed["state"] != "00000"
    status = (("invalid" if rejected else "valid") if tier == "contract"
              else ("rejected" if rejected else "checked"))
    require(doc["status"] == status and doc["profile"] == PROFILE and doc["externalConditions"],
            (sql, tier, doc))
    proof = doc["isolationCalls"]
    require(proof["priorDiagnostic"]["code"], (sql, proof))
    if rejected:
        require(doc["diagnostic"]["code"] == "postgresql." + observed["state"]
                and proof["stage"] == "sql-creation" and "registration" not in proof
                and proof["missingFunction"] == observed["missingFunction"], (sql, proof, observed))
        return
    queries = proof["queries"]
    calls = [call["oid"] for q in queries for call in
             [r["call"] for r in q["ranges"]] + q["calls"]]
    require(calls == expected, (sql, calls, expected))
    for query in queries:
        for source in query["ranges"]:
            if source["call"]["oid"] == 6119:
                require([(f["name"], f["oid"]) for f in source["fields"]] ==
                        [("pubid", 26), ("relid", 26), ("attrs", 22), ("qual", 194)], source)
    if "registration" in observed:
        require(proof["stage"] == "sql-creation" and proof["registration"] == observed["registration"]
                and [f["oid"] for f in queries[-1]["output"]] == [observed["registration"]["result"]]
                and not doc.get("catalogUnchanged") and doc["outputColumns"] == [], (sql, proof, observed))
    else:
        columns = observed["columns"]
        require(proof["stage"] == "query-analysis" and doc["catalogUnchanged"] and len(queries) == 1
                and [(f["name"], f["oid"]) for f in queries[0]["output"]] == columns
                and [(f["name"], f["type"]) for f in doc["outputColumns"]] ==
                [(name, TYPES[oid]) for name, oid in columns]
                and doc["outputCollations"] == [None] * len(columns), (sql, doc, observed))


def check(binary, bins, path):
    reviewed = pairs(binary, path)
    texts = [(text, expected) for source, rendered, expected in reviewed for text in (source, rendered)]
    with local_cluster(bins) as db:
        catalog = inventory_check(db)
        results = [observe(db, sql, expected) for sql, expected in texts]
        require(db.execute("""SELECT NOT EXISTS (SELECT FROM pg_locks WHERE locktype='advisory')
            AND NOT EXISTS (SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)""").fetchone()
                == (True,), "unexpected lock or definition left behind")
    counts = {}
    for context, schema in (("default", None), ("explicit", {"tables": []})):
        views = typed(binary, path, [q for q, _ in texts], schema)
        counts[context] = Counter(view["static"]["status"] for view in views)
        for (sql, expected), observed, view in zip(texts, results, views, strict=True):
            compare(view["static"], expected, observed, "contract", sql)
            for tier in ("contract", "checked"):
                answer = assurance(binary, sql, tier, path if schema else None)
                compare(answer, expected, observed, tier, sql)
    # Caller-supplied catalogs cannot borrow the empty-public assumptions.
    rich = {"tables": [{"name": "occupied", "columns": [{"name": "id", "type": "int"}]}]}
    records = typed(binary, path, [sql for sql, _, _ in reviewed], rich)
    require(all("isolationCalls" not in r["static"] for r in records), "custom inventory accepted")
    return dict(postgresql="16.15", binarySha256=digest(binary), reviewedSha256=REVIEWED,
                catalogSha256=catalog, isolationStatements=len(CASES), variations=len(VARIANTS),
                forms=len(results), typed=counts, native=Counter(r["state"] for r in results),
                assuranceChecks=4 * len(results), customInventoryChecks=len(records),
                observations=[dict(sqlSha256=sha(sql), **data) for (sql, _), data in zip(texts, results, strict=True)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        report = check(args.binary, args.local_bin, Path(directory) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Isolation calls passed", json.dumps({k: v for k, v in report.items() if k != "observations"},
                                              sort_keys=True))


if __name__ == "__main__":
    main()
