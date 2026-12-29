#!/usr/bin/env python3
"""Check relation and attached-object DROP absence proofs against PostgreSQL 16.15."""
import argparse
from collections import Counter
from contextlib import nullcontext
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_production_pairs_cli import probes
from check_vendored_postgresql_cli import collect


PREFIX = re.compile(r"drop\s+(?:table|index|sequence|view|materialized\s+view|foreign\s+table|"
                    r"trigger|policy|rule)\b", re.I)
GUARD = re.compile(r"\bif\s+exists\b", re.I)
UNDEFINED_OBJECT = re.compile(r"drop\s+(?:index|foreign\s+table)\b", re.I)
REJECTED = {574, 576, 577, 579, 580}  # Raw grammar failures in the vendored population.
PROTECTED = {224, 225, 508}
QUALIFIED_SKIP = {550, 556, 557, 558, 559, 560, 561, 562, 563}
NO_SCHEMA = {206, 207, 300, 549, 555, 584, 609, 610, 611, 612, 618, 646, 991,
             1009, 1010, 1011, 1012, 1038, 1039, 1049, 1053, 1054, 1214, 1215, 1216, 1217, 1218}
GENERATED = {346, 347, 352, 353, 2870, 2872, 2873, 2874, 2882, 2885, 2887, 2888, 2889, 2897,
             2920, 2921, 2922, 2923, 2924, 2925, 2926, 2928, 2929, 2944, 2947, 2956, 2957, 2958}
EMPTY = {"tables": []}
SOURCE = "d72225042477f2a83decd58ad592ecad8e50b1f374e511564b1dd54dc983ad1e"
PRESERVED = "4887a13d6f883cd99c6e79481e0c7f015ced58c2342eddbf572ea307d68e5705"
PRESERVED_EXCEPT_QUALIFIED = "39ac36b3f4a8c193471f3a08dbb488f6055de99171be2599cac2698b55a30ba2"
BEFORE = "b74aca92da0ccf75c43041afa2f5262579dd63e1afce1d44467f1fad61d09cd5"
REVIEWED = "e66fc721b2ddb465fe7f9063930aadbf5b194d3a8a34c544ab7cdd634a5aff6a"
NATIVE = "f41d97007dc9006bba25c0f306329d818015cd990fbfdb5d05940b461586e60a"
PRODUCTIONS = "b89050b9f366e27f232056cbb11f59a52f4e01f09b09096d9ec34bc3e8bc36f1"
PAIRS = "a447d27f4a86ee0935dcf313f85945b17c5836b323bb79a75b3a88da7001b8e3"


def corpus():
    commit, _, sources, _ = collect()
    rows = [q for q in sources if PREFIX.match(q)]
    require(commit == COMMIT and len(rows) == 1432 and digest(rows) == SOURCE, "changed DROP corpus")
    return [(i, q) for i, q in enumerate(rows) if i not in REJECTED]


def state(i, sql, missing):
    if i in missing:
        return "3F000"
    if GUARD.search(sql):
        return "00000"
    return "42704" if UNDEFINED_OBJECT.match(sql) else "42P01"


def changed():
    """The reviewed vendored SQL to native SQLSTATE map, independent of the tested binary."""
    selected = []
    for i, q in corpus():
        if i in PROTECTED | QUALIFIED_SKIP | {441}:  # Concurrent multi-index conflict.
            continue
        # Single table and view commands use distinct ASTs in this pinned population.
        if re.match(r"drop\s+table\b", q, re.I) and "," not in q and "." not in q:
            continue
        if re.match(r"drop\s+view\b", q, re.I) and "," not in q:
            continue
        selected.append((i, q))
    require(len(selected) == 460 and digest(selected) == REVIEWED, "unreviewed DROP target")
    return {q: state(i, q, NO_SCHEMA) for i, q in selected}


def lookup(row, guarded):
    plan = row["staticContract"]
    paths = plan["relationPaths"]
    require(plan["kind"] == "object-drop-prerequisites" and plan["resolution"] == "closed-relations" and
            plan["stage"] == "catalog-check" and plan["conditions"] == row["externalConditions"] and
            plan["conditions"] and plan["obligations"] == [] and plan["status"] == row["status"] and
            plan["ifExists"] == guarded and plan["targetCount"] == len(paths) and paths and
            "outputObjectDropState" not in row, row)
    if guarded:
        require(row["status"] == "valid" and row["skipped"] and row["catalogUnchanged"] and
                code(row) is None and "refutation" not in row and row["outputColumns"] == [] and
                row["resolvedObjectAddresses"] == [None] * len(paths) and row["removedAddresses"] == [] and
                plan["absentPaths"] == paths and all(len(p) == 1 for p in paths), row)
    else:
        require(row["status"] == "invalid" and code(row) == "object_drop.missing_relation" and
                row["refutation"] == "closed-drop-target" and row["evidence"] == "none" and
                "outputColumns" not in row and "removedAddresses" not in row and
                len(plan["absentPaths"]) == 1 and plan["absentPaths"][0] in paths, row)


def qualified(row, paths):
    plan = row["staticContract"]
    schemas = [p[0] for p in paths if len(p) == 2]
    require(row["status"] == "valid" and row["outputColumns"] == [] and code(row) is None and
            row["profile"] == "sqlean-pg16-object-drop-catalog-v0.1" and
            not {"resolvedObjectAddresses", "removedAddresses", "outputObjectDropState", "skipped",
                 "catalogUnchanged", "refutation"}.intersection(row), row)
    require(plan["kind"] == "object-drop-prerequisites" and plan["resolution"] == "qualified-relations"
            and plan["status"] == "unsupported" and plan["ifExists"] and not plan["requiresTopLevel"]
            and plan["conditions"] == row["externalConditions"] and plan["conditions"]
            and plan["obligations"] == [{"field": "objectDropState", "type": "ObjectDropContract.State"}]
            and plan["relationPaths"] == plan["absentPaths"] == paths and plan["targetCount"] == len(paths), row)
    require(schemas and row["objectEffect"] == dict(kind="conditional-relation-skip", schemas=schemas,
            whenAbsentOrUsable="unchanged", whenDenied="42501"), row)


def observe(db, sql):
    import psycopg
    require(PREFIX.match(sql) and ";" not in sql.removesuffix(";"), sql)
    try:
        db.execute(sql, prepare=False)
    except psycopg.Error as error:
        return error.sqlstate
    return "00000"


def check(args, path, db, queries, expected, generated=False):
    source = typed(args.binary, path, [q for _, q in queries], EMPTY)
    printed = typed(args.binary, path, [x["canonical"] for x in source], EMPTY)
    unchanged, edits, models, observations = [], [], [], []
    for (i, q), a, b in zip(queries, source, printed, strict=True):
        form, row = a["canonical"], a["static"]
        require(a["ast"] == b["ast"] and form == b["canonical"] and row == b["static"], ("render", i))
        if not generated and not args.baseline and i in QUALIFIED_SKIP:
            targets = a["ast"]["objectRemoval"]["command"]["targets"]
            paths = targets["relations"]["paths"] if "relations" in targets else [targets["attached"]["table"]]
            qualified(row, paths)
            continue
        if q not in expected:
            if not generated and not args.baseline and i in PROTECTED:
                from check_object_visibility_cli import restore
                row = restore(row, "42P01" if i == 508 else "42704")
            unchanged.append((i, q, form, row))
            continue
        cmd = a["ast"]["objectRemoval"]["command"]
        targets = cmd["targets"]
        paths = targets["relations"]["paths"] if "relations" in targets else [targets["attached"]["table"]]
        require(cmd["ifExists"] == (expected[q] == "00000"), (i, q))
        edits.append((i, q, form))
        models.append(row)
        observations.append((i, q, form, expected[q]))
        if args.baseline:
            require(row["status"] == "unsupported" and code(row) == "object_drop.catalog", (i, row))
        else:
            lookup(row, cmd["ifExists"])
            require(row["staticContract"]["relationPaths"] == paths and
                    row["staticContract"]["absentPaths"][0] == paths[0], (i, row))
    if not generated:
        count, pinned = (967, PRESERVED) if args.baseline else (958, PRESERVED_EXCEPT_QUALIFIED)
        require(len(unchanged) == count and digest(unchanged) == pinned, "changed prior DROP report")
        if args.baseline:
            require(digest([(*e, m) for e, m in zip(edits, models, strict=True)]) == BEFORE, "prior drift")
    require(len(edits) == len(expected) and digest(observations) == (PAIRS if generated else NATIVE),
            "unreviewed statement, rendering or SQLSTATE")
    # The reviewed commands target only absent names in the disposable cluster.
    # Concurrent forms must run at top level, including guarded skips.
    require(db.autocommit, "expected autocommit")
    for i, q, form, result in observations:
        for sql in (q, form):
            actual = observe(db, sql)
            require(actual == result, (i, sql, actual, result))
    if not args.baseline:
        direct(args.binary, path, edits, models)
        with_vars = typed(args.binary, path, list(expected), dict(EMPTY, rawModeVariables=[]))
        require([x["static"] for x in with_vars] == models, "explicit variable list changed lookup")
    return Counter(expected.values())


def stock_targets(binary, path, db, statements, outcomes):
    """Check the original unresolved DROP obligations and their stock resolutions."""
    from check_initial_standalone_objects_cli import restore

    forms, rows = paired(binary, path, EMPTY, statements)
    supplied = path.with_name("supplied.json")
    again, pending = paired(binary, supplied, dict(EMPTY, rawModeVariables=["x"]), statements)
    require(forms == again, "schema-dependent rendering")
    pairs = [(i, q, form) for i, (q, form) in enumerate(zip(statements, forms, strict=True))]
    direct(binary, path, pairs, rows)
    for (_, q, form), row, prior, (state, failure, target) in zip(pairs, rows, pending, outcomes, strict=True):
        contract = prior["staticContract"]
        require(prior["status"] == "unsupported" and code(prior) == "object_drop.catalog"
                and "objectEffect" not in prior and "skipped" not in prior and "targetAnalysis" not in prior
                and contract["obligations"] and contract == row["staticContract"], (q, prior, row))
        require("objectEffect" not in row and "skipped" not in row and row["externalConditions"], row)
        if failure is None:
            require(restore(row, state) == prior and row["standaloneObjects"]["rule"] == "relation-lookup", row)
        else:
            skipped = state == "00000"
            phase = "if-exists" if GUARD.search(q) else "required"
            facts = dict(failure=failure, skipped=skipped, target=target)
            require(row["targetAnalysis"] == dict(phase=phase, facts=facts, sqlstate=None if skipped else state)
                    and row["priorDiagnostic"] == prior["diagnostic"], row)
            if skipped:
                require(row["status"] == "valid" and code(row) is None and row["catalogUnchanged"]
                        and row["outputColumns"] == [] and "removedAddresses" not in row, row)
            else:
                require(row["status"] == "invalid" and code(row) == "postgresql." + state
                        and "outputColumns" not in row, row)
        concurrent = q.startswith("DROP INDEX CONCURRENTLY")
        require(contract["requiresTopLevel"] == concurrent, q)
        for text in (q, form):
            with (nullcontext() if concurrent else db.transaction(force_rollback=True)):
                require(observe(db, text) == state, (text, state))


def controls(binary, path, db):
    def compare(snapshot, statements, wanted):
        forms, models = paired(binary, path, snapshot, statements)
        for q, row in zip(statements, models, strict=True):
            if wanted == "lookup":
                lookup(row, bool(GUARD.search(q)))
            elif wanted == "conditional":
                qualified(row, [["denied", "idx" if q.startswith("DROP INDEX") else "missing"]])
            else:
                require(row["status"] == "unsupported" and code(row) == "object_drop.catalog" and
                        row["staticContract"]["obligations"] and "skipped" not in row, (q, row))
        cases = [(i, q, f) for i, (q, f) in enumerate(zip(statements, forms, strict=True))]
        direct(binary, path, cases, models)
        return cases, models

    concurrent = "DROP INDEX CONCURRENTLY IF EXISTS idx"
    cases, models = compare(EMPTY, [concurrent], "lookup")
    require(models[0]["staticContract"]["requiresTopLevel"] and
            any("autocommit" in s for s in models[0]["externalConditions"]), models)
    for text in cases[0][1:]:
        require(observe(db, text) == "00000", text)
        with db.transaction(force_rollback=True):
            require(observe(db, text) == "25001", text)
    conflicts = [concurrent + ", other", concurrent + " CASCADE"]
    forms, models = paired(binary, path, EMPTY, conflicts)
    for q, form, row in zip(conflicts, forms, models, strict=True):
        require(code(row) == "object_drop.impossible" and
                observe(db, q) == observe(db, form) == "0A000", (q, row))

    table = dict(name="t", schema="public", exposeUnqualified=True, columns=[dict(name="a", type="int")])
    env = dict(tables=[table])
    # A present table can be removed even when a different path is missing.
    # The inventory alone cannot settle dependencies or relation kinds.
    live = ["DROP TABLE IF EXISTS absent, t", "DROP INDEX IF EXISTS t", "DROP POLICY IF EXISTS p ON t",
            "DROP TABLE public.t", "DROP FOREIGN TABLE IF EXISTS t", "DROP VIEW IF EXISTS t, u"]
    cases, _ = compare(env, live, "defer")
    for (i, q, f), expected in zip(cases, ["00000", "42809", "00000", "00000", "42809", "42809"], strict=True):
        for text in (q, f):
            with db.transaction(force_rollback=True):
                db.execute("CREATE TABLE t(a int)")
                require(observe(db, text) == expected, (text, expected))
                if expected == "00000":
                    gone = db.execute("SELECT to_regclass('t') IS NULL").fetchone()[0]
                    require(gone == (i in (0, 3)), text)
    cases, rows = compare(env, ["DROP POLICY IF EXISTS t ON absent", "DROP TABLE IF EXISTS u, u, v"], "lookup")
    for _, q, f in cases:
        with db.transaction(force_rollback=True):
            db.execute("CREATE TABLE t(a int)")
            require(observe(db, q) == observe(db, f) == "00000", q)
            require(db.execute("SELECT to_regclass('t') IS NOT NULL").fetchone()[0], q)
    require(rows[1]["resolvedObjectAddresses"] == [None] * 3, rows)

    # A permission check can precede an independently missing target. A
    # guarded qualified path still needs schema USAGE even for an absent name.
    denied = ["DROP INDEX IF EXISTS denied.idx", "DROP TABLE IF EXISTS denied.missing",
              "DROP TRIGGER IF EXISTS trig ON denied.missing"]
    cases, _ = compare(EMPTY, denied, "conditional")
    order, rows = compare(dict(tables=[dict(table, schema="denied", exposeUnqualified=False)]),
                          ["DROP TABLE denied.t, absent", "DROP TABLE absent, denied.t"], "lookup")
    require(all(m["staticContract"]["absentPaths"] == [["absent"]] for m in rows), rows)
    with db.transaction(force_rollback=True):
        db.execute("CREATE ROLE guest_drop; CREATE SCHEMA denied; SET LOCAL ROLE guest_drop")
        for _, q, f in cases:
            for text in (q, f):
                with db.transaction(force_rollback=True):
                    require(observe(db, text) == "42501", text)
        db.execute("RESET ROLE; CREATE TABLE denied.t(a int); SET LOCAL ROLE guest_drop")
        for (i, q, f), expected in zip(order, ["42501", "42P01"], strict=True):
            for text in (q, f):
                with db.transaction(force_rollback=True):
                    require(observe(db, text) == expected, (i, text))

    stock_targets(binary, path, db, [
        "DROP INDEX db.public.idx", "DROP TABLE IF EXISTS pg_class, absent",
        "DROP INDEX pg_temp.idx", "DROP INDEX pg_class",
    ], [("0A000", "database", ["db", "public", "idx"]), ("42501", None, None),
        ("3F000", "schema", ["pg_temp", "idx"]), ("42809", None, None)])
    for snapshot in (dict(EMPTY, unregistered=True), dict(tables=[dict(table, exposeUnqualified=False)]),
                     dict(tables=[dict(table, name="other", primaryKey=["a"])]),
                     dict(tables=[dict(table, name="other", primaryKey=["a"], namedKeys={"t": ["a"]})])):
        compare(snapshot, ["DROP INDEX IF EXISTS t", "DROP TABLE IF EXISTS missing, t"], "defer")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    catalog = probes() + probes(True)
    pairs = [(i, catalog[i]["sql"]) for i in sorted(GENERATED)]
    require(digest(pairs) == PRODUCTIONS, "changed DROP production witnesses")
    expected = {q: state(i, q, {2922, 2956}) for i, q in pairs}
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "schema.json"
        source = check(args, path, db, corpus(), changed())
        generated = check(args, path, db, pairs, expected, True)
        if not args.baseline:
            controls(args.binary, path, db)
    print("Closed DROP", "baseline" if args.baseline else "current", "vendored", source, "pairs", generated)


if __name__ == "__main__":
    main()
