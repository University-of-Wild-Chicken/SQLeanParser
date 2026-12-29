#!/usr/bin/env python3
"""Replay PostgreSQL 16.15 RENAME against a closed pg_class namespace."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import digest, snapshot
from check_assurance_cli import EXE
import check_closed_object_targets_cli as targets
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from table_creation_catalog import NAMESPACE_SQL


IDS = [*range(402, 423, 2), 4256, 4266, 4269, 4270, 4274, 4278, 4280, 4283, 4284]
GENERATED = "f77b14d73b6d56205f27d21a7beb202fd9552e6cfbc72ba88b992a454bb37cb9"
SUPPLEMENT = "d29675bf4dd4326a5062625600cd7663217bc5cb100efe3b606f3035a66f4d47"
OUTCOMES = "110cc3f332c0f645edcbef6febb301b1f9823039c93a1e13e4a165db7844000d"
HEAP = "CREATE TABLE public.witness_1(witness_1 integer CONSTRAINT witness_1 CHECK(witness_1>0))"
SETUPS = {
    "absent": "",
    "heap": HEAP,
    "view": "CREATE VIEW public.witness_1 AS SELECT 1 AS witness_1",
    "reader": HEAP + "; CREATE ROLE rename_reader; SET LOCAL ROLE rename_reader",
    "shadow": """
        CREATE SCHEMA app;
        CREATE TABLE app.t(a int);
        CREATE TABLE public.t(a int);
        CREATE SEQUENCE public.taken;
        CREATE INDEX occupied ON app.t(a);
        SET LOCAL search_path=app,public
    """,
}
# Label, expected result, original statement. Open outcomes include native
# successes and failures. A relation name cannot stand in for a member.
EXTRA = [
    ("absent", "missing", "ALTER TABLE public.missing RENAME COLUMN a TO b"),
    ("absent", "missing", "ALTER TABLE ONLY missing RENAME CONSTRAINT a TO b"),
    ("absent", "missing", "ALTER VIEW public.missing RENAME TO fresh"),
    ("absent", "missing", "ALTER FOREIGN TABLE missing RENAME TO fresh"),
    ("absent", "missing", "ALTER MATERIALIZED VIEW missing RENAME TO fresh"),
    ("absent", "missing", "ALTER INDEX missing RENAME TO fresh"),
    ("absent", "missing", "ALTER SEQUENCE missing RENAME TO fresh"),
    ("absent", "missing", "ALTER TRIGGER tr ON missing RENAME TO fresh"),
    ("absent", "missing", "ALTER RULE r ON public.missing RENAME TO fresh"),
    ("absent", "missing", "ALTER POLICY IF EXISTS p ON missing RENAME TO fresh"),
    ("absent", "skip", "ALTER TABLE IF EXISTS public.missing RENAME COLUMN x TO y"),
    ("absent", "skip", "ALTER TABLE IF EXISTS missing RENAME TO fresh"),
    ("shadow", "collision", "ALTER TABLE IF EXISTS t RENAME TO occupied"),
    ("shadow", "collision", "ALTER TABLE IF EXISTS public.t RENAME TO taken"),
    ("shadow", "collision", "ALTER INDEX IF EXISTS app.occupied RENAME TO t"),
    ("shadow", "collision", "ALTER SEQUENCE public.taken RENAME TO t"),
    ("shadow", "collision", "ALTER TABLE IF EXISTS app.t RENAME COLUMN missing TO missing"),
    ("shadow", "collision", "ALTER TABLE IF EXISTS app.t RENAME CONSTRAINT missing TO missing"),
    ("shadow", "skip", "ALTER INDEX IF EXISTS public.occupied RENAME TO t"),
    ("shadow", "open", "ALTER TABLE IF EXISTS t RENAME TO taken"),
    ("shadow", "open", "ALTER TABLE IF EXISTS app.t RENAME COLUMN a TO occupied"),
    ("shadow", "open", "ALTER TABLE IF EXISTS app.t RENAME COLUMN b TO occupied"),
    ("shadow", "open", "ALTER TABLE IF EXISTS app.t RENAME CONSTRAINT b TO occupied"),
    ("shadow", "open", "ALTER TABLE IF EXISTS other_db.app.t RENAME TO occupied"),
    ("shadow", "open", "ALTER VIEW IF EXISTS outside_path.t RENAME TO t"),
    ("shadow", "open", "ALTER RULE r ON app.t RENAME TO occupied"),
    ("shadow", "open", "ALTER POLICY IF EXISTS p ON app.t RENAME TO occupied"),
]


def pairs(binary, path, baseline=False):
    records = probes()
    texts = [records[i]["sql"] for i in IDS] + [q for _, _, q in EXTRA]
    ids = IDS + list(range(-len(EXTRA), 0))
    raw = typed(binary, path, texts, {"tables": []})
    rows = [(i, q, r["canonical"]) for i, q, r in zip(ids, texts, raw, strict=True)]
    require(digest(rows[:len(IDS)]) == GENERATED, ("generated rename drift", digest(rows[:len(IDS)])))
    right = typed(binary, path, [q for _, _, q in rows], {"tables": []})
    # The supplement indices below are one-based within EXTRA. These judgments
    # use an empty relation inventory independent of the later SETUPS fixtures.
    present = {"tables": [{"name": name, "columns": []}
                           for name in ("witness_1", "missing", "t", "taken", "occupied")]}
    members = typed(binary, path, texts, present)
    for (i, q, _), a, b, member in zip(rows, raw, right, members, strict=True):
        require(a["ast"] == b["ast"] and a["static"] == b["static"], ("canonical rename", q))
        report = a["static"]
        extra = i + len(EXTRA) + 1
        if not baseline and (i in IDS or extra in {12, 13, 20}):
            targets.inspect(report, None)
        elif not baseline and extra in {*range(1, 11), 16, 26, 27}:
            targets.inspect(report, targets.RENAME)
        elif not baseline and extra in {11, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25}:
            # A qualified relation can be absent in the stock database even
            # when the shadow catalog below contains a colliding object.
            cross = extra == 24
            old = member["static"]
            require(report["staticContract"] == old["staticContract"] and
                    report["priorDiagnostic"] == old["diagnostic"] and report["profile"] == old["profile"] and
                    report["status"] == ("invalid" if cross else "valid") and report["externalConditions"] and
                    report.get("catalogUnchanged", False) == (not cross) and
                    report.get("diagnostic", {}).get("code") == ("postgresql.0A000" if cross else None) and
                    report["controlAddress"] == dict(rule="crossDatabase" if cross else "skipped",
                                                     sqlstate="0A000" if cross else None), (q, report))
        else:
            require(report == member["static"], ("open names", q, report))
        require(member["static"]["status"] == "unsupported" and
                member["static"]["diagnostic"]["code"] == "rename.catalog", ("known name", q, member["static"]))
    supplements = list(zip([e[:2] for e in EXTRA], rows[len(IDS):], strict=True))
    require(digest(supplements) == SUPPLEMENT, ("extra rename drift", digest(supplements)))
    return rows[:len(IDS)], supplements


def projection(db):
    return db.execute("""
      SELECT 'class',oid,0,relname FROM pg_class WHERE oid>=16384
      UNION ALL SELECT 'type',oid,0,typname FROM pg_type WHERE oid>=16384
      UNION ALL SELECT 'attribute',attrelid,attnum,attname FROM pg_attribute WHERE attrelid>=16384
      UNION ALL SELECT 'constraint',oid,0,conname FROM pg_constraint WHERE oid>=16384
      UNION ALL SELECT 'trigger',oid,0,tgname FROM pg_trigger WHERE oid>=16384
      UNION ALL SELECT 'rewrite',oid,0,rulename FROM pg_rewrite WHERE oid>=16384
      UNION ALL SELECT 'policy',oid,0,polname FROM pg_policy WHERE oid>=16384
      ORDER BY 1,2,3,4
    """).fetchall()


def native(db, sql):
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            return "00000", projection(db)
    except psycopg.Error as exc:
        return exc.sqlstate, None


def compare(args, db, path, label, cases, outcomes):
    env = dict(tables=[], tableNamespace=db.execute(NAMESPACE_SQL).fetchone()[0])
    before = projection(db)
    left = typed(args.binary, path, [p[1] for _, p in cases], env)
    right = typed(args.binary, path, [p[2] for _, p in cases], env)
    for (expected, pair), a, b in zip(cases, left, right, strict=True):
        i, q, rendering = pair
        case = label, i, q
        report = a["static"]
        require(report == b["static"] and a["ast"] == b["ast"] and
                a["canonical"] == b["canonical"] == rendering, ("rendering", case))
        code, after = native(db, q)
        require((code, after) == native(db, rendering), ("native rendering", case))
        require("outputRenameCatalog" not in report, ("invented ledger", case))
        if expected == "skip":
            require(code == "00000" and after == before, ("native skip", case, code))
        elif expected == "missing":
            require(code == "42P01", ("native missing", case, code))
        elif expected == "collision":
            require(code != "00000", ("native collision", case, code))
        outcomes.append((label, i, expected, code))
        if args.baseline or expected == "open":
            require(report["status"] == "unsupported" and report["diagnostic"]["code"] == "rename.catalog"
                    and "catalogUnchanged" not in report and "skipped" not in report, ("premature", case, report))
        elif expected == "skip":
            require(report["status"] == "valid" and report["catalogUnchanged"] and report["skipped"] and
                    report["externalConditions"] and report["outputColumns"] == [], (case, report))
        else:
            diagnostic = "postgresql.42P01" if expected == "missing" else "rename.collision"
            require(report["status"] == "invalid" and report["refutation"] == "rename-lookup" and
                    report["diagnostic"]["code"] == diagnostic and report["externalConditions"], (case, report))
    direct(args.binary, path, [pair for _, pair in cases], [r["static"] for r in left])
    return env


def precedence(args, path, db, env, pair):
    full = snapshot(db)[0]["renameState"]
    earlier = typed(args.binary, path, pair[1:], full)
    both = typed(args.binary, path, pair[1:], dict(full, **env))
    for original, combined in zip(earlier, both, strict=True):
        report = original["static"]
        require(combined["static"] == report and
                ("outputRenameCatalog" in report or report["diagnostic"]["code"] == "postgresql.42P07"),
                ("full rename inventory lost priority", pair, report))
    bad = dict(env, renameState={})
    for row in typed(args.binary, path, pair[1:], bad):
        report = row["static"]
        require(report["status"] == "invalid" and report["diagnostic"]["code"] == "rename.catalog",
                ("malformed renameState hidden", report))
    return 2


def controls(args, path, env, pair):
    ns = env["tableNamespace"]
    edits = [dict(env, unrelated=True), dict(env, rawModeVariables=["x"])]
    for changes in [dict(searchPath=["public"]), dict(searchPath=["pg_catalog", "public", "public"]),
                    dict(namespaces=["pg_temp", *ns["namespaces"]], searchPath=["pg_temp", *ns["searchPath"]]),
                    dict(searchPath=["pg_catalog", "absent"]), dict(unexpected=True)]:
        edits.append(dict(env, tableNamespace=dict(ns, **changes)))
    for edited in edits:
        for row in typed(args.binary, path, pair[1:], edited):
            require(row["static"]["status"] == "unsupported" and "skipped" not in row["static"],
                    ("invalid/incomplete namespace", row["static"]))
    return len(edits)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    outcomes, guards = [], 0
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "names.json"
        generated, supplements = pairs(args.binary, path, args.baseline)
        for label, sql in SETUPS.items():
            with db.transaction(force_rollback=True):
                if sql:
                    db.execute(sql)
                cases = [] if label == "shadow" else [
                    ("skip" if label == "absent" else "collision", p) for p in generated]
                cases.extend((expected, p) for (setup, expected), p in supplements if setup == label)
                env = compare(args, db, path, label, cases, outcomes)
                if label in {"absent", "heap"}:
                    guards += precedence(args, path, db, env, generated[0])
                if label == "absent":
                    guards += controls(args, path, env, generated[0])
    counts = Counter(r[2] for r in outcomes)
    require(digest(outcomes) == OUTCOMES and guards == 11, ("native rename drift", counts, guards, digest(outcomes)))
    native_counts = dict(sorted(Counter(r[3] for r in outcomes).items()))
    print("RENAME lookup", len(outcomes), "statement/catalog pairs", dict(counts), "native", native_counts,
          "guards", guards, OUTCOMES)


if __name__ == "__main__":
    main()
