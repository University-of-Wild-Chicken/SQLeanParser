#!/usr/bin/env python3
"""Check missing PostgreSQL 16.15 maintenance targets against disposable databases."""
import argparse
from collections import Counter
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_index_maintenance_production_pairs_cli import IDS as INDEX_PAIRS
from check_initial_database_transitions_cli import local_cluster
from check_maintenance_production_pairs_cli import IDS as MAINT_PAIRS, conditional, observe
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_production_pairs_cli import probes
from check_vendored_postgresql_cli import collect


EMPTY = {"tables": []}
MAINT = "maintenance.missing_relation"
INDEX = "index_maintenance.missing_relation"

# Each cohort pins the original and canonical texts before any native command.
# Digests also cover the previous judgments, unchanged judgments,
# changed target paths and native outcomes including warnings.
UPSTREAM = (
    "091cbb6d7708959d1ffb55a6a7387ae688342cb133e8e453b9ae980ea63f915f",
    "1b2b6bb45c82c1bc77566b5f6bdb44bfb4103937aec55dd7de35f4dfd7bcb09f",
    "ac34f41f9ca551447f6b6b7443656b0f287232bbbdefc503d9489de4e6df2f94",
    "0861f2ffe225edf444633c5577b61a34179779fae57b85a373b022da0b896c27",
    "11e449b0cf390ed5348d368b0d7497339f648114826a9ea2e77a8bfcd4710b0d",
)
GENERATED = (
    "d18d54b0afd80404f6dca7fa2618ba1c8e5315651437e5b8d331251e45340427",
    "a9c08f3396fc575ced40336826418cb9d990d9df05abe4bc76af294f0ea6b539",
    "f6da9ddb0a4351db50cefffa686562d848be839ae77a6dc7ae5ff9c3a09865e2",
    "5e38b90f35fc8f009733d22395e844ff361ab4cec73d1696bba1cb1b63de88d4",
    "f420c003c0ecca873558a2fa64d25d02774ceffa7377fce98b4a2b8ba7d8479c",
)
RANGES = {
    MAINT: [(0, 9), (11, 80), (83, 142), (267, 277), (280, 299), (303, 307), (309, 310),
            (312, 315), (317, 359), (370, 374), (376, 390), (393, 401), (403, 445), (453, 467)],
    INDEX: [(144, 160), (163, 166), (170, 172), (177, 177), (184, 189), (191, 201), (204, 209),
            (218, 222), (227, 241), (244, 252), (259, 264), (446, 452)],
}
REVIEWED = {i: k for k, spans in RANGES.items() for a, b in spans for i in range(a, b + 1)}
PAIRS = {i: MAINT for i in MAINT_PAIRS} | {i: INDEX for i in (269, 373, 4228, 4229, 4814, 15699, 16158, 16159)}


def corpus():
    commit, _, sources, _ = collect()
    prefix = re.compile(r"^\s*(?:cluster|reindex|vacuum|analyse|analyze)\b", re.I)
    rejected = {"ANALYZE (nonexistent-arg) does_not_exist;", "REINDEX SCHEMA CONCURRENTLY :temp_schema_name;"}
    selected = sorted(q for q in sources if prefix.match(q) and q not in rejected)
    require(commit == COMMIT and len(selected) == 468 and
            digest(selected) == "6a11ba2c34a2c72494f2bdf5421ee86778563c8618848d1d4cedd31e49fc3f79",
            "unexpected upstream maintenance commands")
    return selected


def changed():
    queries = corpus()
    return {queries[i]: ("invalid", k) for i, k in REVIEWED.items()}


def missing(doc, diagnostic):
    kind = "maintenance" if diagnostic == MAINT else "index-maintenance"
    plan = doc["staticContract"]
    require(doc["status"] == plan["status"] == "invalid" and plan["stage"] == "catalog-check" and
            code(doc) == plan["obstruction"] == diagnostic and plan["resolution"] == "closed-relations" and
            plan["obligations"] == [] and plan["conditions"] == doc["externalConditions"] and
            doc["refutation"] == "closed-" + kind + "-target" and not any(k in doc for k in
            ("maintenanceWork", "skippedMaintenance", "selectedIndexes", "outputIndexMaintenance")), doc)
    target = plan["missingRelation"]
    if diagnostic == MAINT:
        refs = [t["relation"] for t in plan["command"]["targets"]]
        require(plan["kind"] == "maintenance-target-prerequisites" and
                any([n for n in (r["schema"], r["name"]) if n] == target for r in refs), plan)
    else:
        require(plan["kind"] == "index-maintenance-prerequisites" and target == plan["path"], plan)
    return target


def replay(args, db, path, items, expected, pins):
    texts, prior, retained, changed_paths, native = pins
    ids, queries = zip(*items, strict=True)
    forms, rows = paired(args.binary, path, EMPTY, queries)
    pairs = list(zip(ids, queries, forms, strict=True))
    require(digest(pairs) == texts, "unreviewed maintenance spelling")
    # Reconstruct the earlier prerequisites only after checking the new
    # catalog decision for the corresponding upstream or production input.
    from check_catalog_maintenance_cli import GENERATED_STATES, catalog_request, changed as catalog_changes, verdict
    decisions = {}
    if not args.baseline:
        if pins == UPSTREAM:
            targets = catalog_changes()
            decisions = {i: targets[q] for i, q in items if q in targets}
            require(len(decisions) == 51, decisions)
        else:
            decisions = {i: verdict(state) for i, state in GENERATED_STATES.items()}
        require(decisions.keys() <= set(ids) - expected.keys(), decisions)
    unchanged = [(i, catalog_request(row, decisions[i]) if i in decisions else row)
                 for i, row in zip(ids, rows, strict=True) if i not in expected]
    require(digest(unchanged) == retained, "unrelated maintenance judgment changed")
    if args.baseline:
        require(digest(list(zip(ids, rows, strict=True))) == prior, "previous maintenance judgments changed")
    observations, paths, active, reports = [], [], [], []
    for (i, sql, form), row in zip(pairs, rows, strict=True):
        if i not in expected:
            continue
        if args.baseline:
            require(row["status"] == "unsupported", (sql, row))
        else:
            paths.append((i, sql, form, expected[i], missing(row, expected[i])))
        actual = observe(db, sql)
        require(actual == observe(db, form) and actual[0] != "00000", (sql, actual))
        observations.append((i, actual))
        active.append((i, sql, form))
        reports.append(row)
    require(len(active) == len(expected) and digest(observations) == native, observations)
    if not args.baseline:
        require(digest(paths) == changed_paths, "maintenance targets changed")
    direct(args.binary, path, active, reports)
    require((forms, rows) == paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), queries),
            "empty variable list affected maintenance")
    return Counter(result[0] for _, result in observations)


def controls(args, db, path):
    def check(sql, context, issue=None, target=None, state=None, catalog=None, namespace=None, analyze=None):
        (form,), (result,) = paired(args.binary, path, context, [sql])
        if issue and not args.baseline:
            require(missing(result, issue) == target, (sql, result))
        elif analyze and not args.baseline:
            conditional(result, analyze, False, True)
        elif catalog and not args.baseline:
            from check_catalog_maintenance_cli import catalog_request, verdict
            catalog_request(result, verdict(catalog))
        elif namespace and not args.baseline:
            supplied = dict(context, rawModeVariables=["x"])
            _, (prior,) = paired(args.binary, path.with_name("supplied.json"), supplied, [sql])
            require(prior["status"] == "unsupported" and code(prior) == "maintenance.catalog"
                    and "maintenanceAnalysis" not in prior and "refutation" not in prior, prior)
            plan = result["maintenanceAnalysis"]
            require(result["status"] == "invalid" and code(result) == "postgresql." + state
                    and result["priorDiagnostic"] == prior["diagnostic"] and result["externalConditions"]
                    and result["staticContract"]["kind"] == "maintenance-target-prerequisites"
                    and plan["action"] == "analyze" and plan["path"] == namespace and plan["sqlstate"] == state
                    and "refutation" not in result, result)
        else:
            require(result["status"] == "unsupported" and "refutation" not in result, (sql, result))
        direct(args.binary, path, [(0, sql, form)], [result])
        if state is not None:
            require(observe(db, sql)[0] == observe(db, form)[0] == state, (sql, state))

    table = dict(name="t", schema="public", exposeUnqualified=True, columns=[dict(name="a", type="int")])
    present = dict(tables=[table])
    db.execute("CREATE TABLE t(a int); CREATE INDEX idx ON t(a)")
    check("ANALYZE t, absent", present, MAINT, ["absent"], "42P01")
    check("VACUUM (SKIP_LOCKED) absent, t", present, MAINT, ["absent"], "42P01")
    check("ANALYZE t", present, state="00000", analyze="t")
    check("REINDEX TABLE CONCURRENTLY t", present, state="00000")
    check("CLUSTER t USING idx", present, state="00000")
    check("REINDEX INDEX idx", dict(tables=[dict(table, primaryKey=["a"], namedKeys={"idx": ["a"]})]))
    check("REINDEX (TABLESPACE nowhere) INDEX absent", present, INDEX, ["absent"], "42704")
    check('VACUUM private."MiXeD"', present, MAINT, ["private", "MiXeD"], "3F000")
    check("ANALYZE pg_class", EMPTY, catalog="00000")
    check("REINDEX TABLE pg_catalog.pg_class", EMPTY, catalog="00000")
    check("ANALYZE pg_temp.t", EMPTY, state="3F000", namespace=["pg_temp", "t"])
    check("REINDEX SCHEMA unknown_ns", EMPTY, catalog="3F000")
    check("ANALYZE otherdb.public.t", EMPTY, state="0A000", namespace=["otherdb", "public", "t"])
    db.execute("CREATE TEMP TABLE tmp_target(a int)")
    temp, = db.execute("SELECT nspname FROM pg_namespace WHERE oid=pg_my_temp_schema()").fetchone()
    require(temp.startswith("pg_temp_"), temp)
    check("VACUUM tmp_target", dict(tables=[dict(table, schema=temp, name="tmp_target")]), state="00000")
    db.execute("CREATE ROLE observer; SET ROLE observer")
    try:
        check("ANALYZE t(no_column)", present, state="00000")
        check("ANALYZE t(no_column), absent", present, MAINT, ["absent"], "42P01")
    finally:
        db.execute("RESET ROLE")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    generated = probes() + probes(True)
    pair_items = [(i, generated[i]["sql"]) for i in MAINT_PAIRS + INDEX_PAIRS]
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "catalog.json"
        upstream = replay(args, db, path, list(enumerate(corpus())), REVIEWED, UPSTREAM)
        pairs = replay(args, db, path, pair_items, PAIRS, GENERATED)
        controls(args, db, path)
    print("PostgreSQL 16.15 maintenance", "prior" if args.baseline else "current",
          "upstream", dict(upstream), "generated", dict(pairs))


if __name__ == "__main__":
    main()
