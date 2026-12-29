#!/usr/bin/env python3
"""Replay five independent PG16.15 utility statements and seven controls.

Both SQL spellings must match the reviewed digest before execution. VACUUM
and concurrent REINDEX need top-level execution in an isolated cluster.
Never run a spec, setup block or permutation.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_postgresql_isolation_statements import inventory
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

KEYS = [
    ("ddl-dependency-locking.spec", 10), ("ddl-dependency-locking.spec", 15),
    ("detach-partition-concurrently-4.spec", 28),
    ("reindex-concurrently-toast.spec", 17), ("reindex-concurrently-toast.spec", 18)]
CONTROLS = [
    "VACUUM (FREEZE ON) pg_catalog.pg_class;",
    "REINDEX (CONCURRENTLY true) INDEX pg_toast.sqlean_missing;",
    "DROP FUNCTION IF EXISTS extra_schema.t();",
    "VACUUM FREEZE pg_catalog.sqlean_missing;",
    "REINDEX INDEX CONCURRENTLY pg_toast.pg_toast_1260_index;",
    "DROP FUNCTION testschema.foo();",
    "VACUUM (FREEZE, ONLY_DATABASE_STATS) pg_catalog.pg_inherits;"]
PAIRS = "99e946fcfdc969b953fca37b4a781341617fac41db2c7de0fd154bfeda5c8a50"
STATES = ["00000", "00000", "00000", "42P01", "42P01", "00000", "42P01", "00000",
          "42P01", "0A000", "3F000", "0A000"]
EXPECTED = [
    ("drop function", "testschema", "foo"), ("drop function", "alterschema", "falter"),
    ("vacuum freeze", "pg_catalog", "pg_inherits"), ("reindex table", "pg_toast", "reind_con_toast"),
    ("reindex index", "pg_toast", "reind_con_toast_idx"), ("vacuum freeze", "pg_catalog", "pg_class"),
    ("reindex index", "pg_toast", "sqlean_missing"), ("drop function", "extra_schema", "t")]


def cluster_facts(db):
    require(db.autocommit and db.info.server_version == 160015 and db.execute("""
        SELECT NOT EXISTS (SELECT FROM pg_namespace
                             WHERE nspname IN ('testschema','alterschema','extra_schema')),
               (SELECT count(*)=80 AND bool_and(starts_with(relname,'pg_toast_'))
                  FROM pg_class WHERE relnamespace='pg_toast'::regnamespace),
               (SELECT count(*)=2 FROM pg_class WHERE relnamespace='pg_catalog'::regnamespace
                  AND relkind='r' AND relname IN ('pg_inherits','pg_class')),
               to_regclass('pg_toast.pg_toast_1260_index') IS NOT NULL
        """).fetchone() == (True, True, True, True), "unexpected initial namespaces or maintenance targets")


def native(bins, pairs):
    import psycopg
    require(fingerprint(pairs) == PAIRS, "unreviewed utility source or rendering")
    with local_cluster(bins) as db:
        cluster_facts(db)
        for pair, state in zip(pairs, STATES, strict=True):
            for sql in pair:
                try:
                    db.execute(sql)
                    observed = "00000"
                except psycopg.Error as e:
                    observed = e.sqlstate
                require(observed == state, (sql, state, observed))
        cluster_facts(db)


def decision(doc, index, state, compact):
    if index >= len(EXPECTED):
        require("isolationUtility" not in doc and doc["status"] != "valid", doc)
        # The unguarded drop and missing heap need a fuller supplied inventory.
        if compact and doc["status"] == "unsupported" and index in (8, 10):
            return
    else:
        require(doc["profile"] == "sqlean-pg16-initial-catalog-v0.1" and doc["externalConditions"], doc)
        action, schema, name = EXPECTED[index]
        if action == "drop function":
            require(doc["skipped"] and doc["catalogUnchanged"], doc)
        if compact or action != "drop function":
            require(doc["isolationUtility"] == dict(action=action, schema=schema, name=name), doc)
            prior = ("call_environment" if action == "drop function" else
                     "maintenance.catalog" if action == "vacuum freeze" else "index_maintenance.state")
            require(doc["priorDiagnostic"]["code"] == prior, doc)
            if compact:
                require(doc["staticContract"], doc)
    require(doc["status"] == ("valid" if state == "00000" else "invalid")
            and doc.get("diagnostic", {}).get("code", "postgresql.00000") == "postgresql." + state, doc)


def check(args, path):
    rows = [r for r in inventory()[1] if (r["source"], r["ordinal"]) in KEYS]
    require([(r["source"], r["ordinal"]) for r in rows] == KEYS, "isolation statement positions changed")
    texts = [r["sql"] for r in rows] + CONTROLS
    source = typed(args.binary, path, texts, None)
    printed = [doc["canonical"] for doc in source]
    pairs = list(zip(texts, printed, strict=True))
    native(args.local_bin, pairs)
    records = []
    for mode, schema in (("default", None), ("explicit", {"tables": []})):
        original = source if schema is None else typed(args.binary, path, texts, schema)
        rendered = typed(args.binary, path, printed, schema)
        for i, ((sql, out), state) in enumerate(zip(pairs, STATES, strict=True)):
            a, b = original[i], rendered[i]
            require(a["ast"] == b["ast"] == source[i]["ast"] and a["canonical"] == b["canonical"] == out
                    and a["static"] == b["static"], (sql, mode))
            result = a["static"]
            decision(result, i, state, schema is not None)
            if i < len(EXPECTED):
                for text in (sql, out):
                    for tier, status in (("contract", result["status"]),
                                         ("checked", "checked" if state == "00000" else "rejected")):
                        doc = assurance(args.binary, text, tier, path if schema is not None else None)
                        require(doc["status"] == status and all(doc.get(k) == result.get(k) for k in
                                ("isolationUtility", "diagnostic", "skipped", "externalConditions")),
                                (text, tier, mode, doc))
            key = KEYS[i] if i < len(KEYS) else ("control", i-len(KEYS)+1)
            records.append(dict(source=key[0], ordinal=key[1], mode=mode, sqlSha256=sha(sql),
                                canonicalSha256=sha(out), sqlstate=state, status=result["status"],
                                staticSha256=fingerprint(result)))
    for doc in typed(args.binary, path, texts, {"tables": [], "rawModeVariables": ["custom"]}):
        require("isolationUtility" not in doc["static"], doc)
    return records


def main():
    args = arguments()
    with TemporaryDirectory() as tmp:
        records = check(args, Path(tmp) / "schema.json")
    report = dict(serverVersion=160015, pairsSha256=PAIRS, driverSha256=digest(Path(__file__)),
                  binarySha256=digest(args.binary), postgresSha256=digest(args.local_bin / "postgres"),
                  inputs=len(KEYS), controls=len(CONTROLS), native=Counter(STATES), records=records)
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("Verified five isolation utilities and seven controls against PostgreSQL 16.15.")


if __name__ == "__main__":
    main()
