#!/usr/bin/env python3
"""Check primary-key functional dependencies for grouped visible routines."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_visible_system_applications_cli as matrix
import check_visible_system_grouping_aggregates_cli as ag
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_scalar_catalog_cli import PROFILE
from check_visible_system_application_population import key

PRIOR = "a2879c570e2ebf1403833614c357bba1e238b3ca5681ad00a878605b556697fb"
SOURCES = "b3f4f4873b5cfe14c11b4d248822a2ef8eaf7814b9c5237701f5efd4bce07a5f"
SYNTAX = "37a8beda1524f76f121ed820ce18d7ee366c62554961ce25ee6303c8f35192ef"
NATIVE = "191d17fdeacdefbbc59ee61cfa50b2632e455512b176aff1b7b2cef396ed83c9"
BEFORE = "a0e055f2479db282361c359173a5a5670e16b9319f5a81afe2e55ccbfb6388aa"
REASONS = {"group_by": 1824, "aggregate_having": 96, "aggregate_order": 96}
STATES = {"00000": 768, "42803": 1248}
TYPES = {16: "bool", 20: "bigint", 25: "text"}


def programs(attr, cols):
    f = f"sys_score(m.{attr})"
    key_list = ", ".join("m." + c for c in cols)
    reverse = ", ".join(reversed(cols))
    for label, target, group in (
        ("base", f, key_list),
        ("reverse", f + " AS v", reverse),
        ("schema", "public." + f + " AS v", key_list),
        ("extra", f, "m.flag, " + key_list),
        ("label", f + " AS i", ", ".join(cols)),
        ("repeat", f + " AS v", key_list + ", m.i"),
        ("condition", "NOT " + f + " AS v", key_list),
        ("typed", f + "::text AS v", key_list),
        ("predicate", f, key_list + " HAVING " + f),
        ("predicateOnly", "count(*) AS n", key_list + " HAVING " + f),
        ("sort", f, key_list + " ORDER BY m.flag"),
        ("sortOnly", "count(*) AS n", key_list + " ORDER BY " + f),
        ("count", f + " AS v, count(*) AS n", key_list),
        ("sets", f, f"GROUPING SETS (({key_list}), ({key_list}, m.flag))"),
        ("mixed", f, f"{key_list}, ROLLUP(m.flag)"),
        ("aliasSort", f + " AS v", key_list + " ORDER BY v"),
        ("rollup", f, f"ROLLUP({key_list})"),
        ("setsEmpty", f, f"GROUPING SETS (({key_list}), ())"),
        ("mask", f"grouping({f}) AS mask", key_list),
        ("maskNested", f + ", grouping(" + f + ") AS mask", key_list),
        ("maskSorted", f, f"{key_list} ORDER BY grouping({f})"),
    ):
        yield label, attr, f"SELECT {target} FROM public.measurements AS m GROUP BY {group}"


def retained(attr, cols):
    """These errors already had decisions even before the additional metadata."""
    f = f"sys_score(m.{attr})"
    key_list = ", ".join("m." + c for c in cols)
    yield "missing", attr, f"SELECT {f} FROM public.measurements AS m GROUP BY m.n"
    yield "noLabel", attr, f"SELECT {f} FROM public.measurements AS m GROUP BY {key_list} ORDER BY no_field"


def batches(table):
    for cols in (["i"], ["i", "n"]):
        cases = [row for attr in calls.TYPES for row in programs(attr, cols)]
        for deferrable in (False, True):
            t = dict(ag.with_primary(table, cols), primaryKeyDeferrable=deferrable)
            for sig in ("anyelement", "anycompatible"):
                for path in matrix.survey.PATHS:
                    registry = dict(searchPath=path, definitions=matrix.definitions(sig))
                    yield sig, dict(tables=[t], routineRegistry=registry), cases


def inventory(table):
    for _, ctx, cases in batches(table):
        for _, _, sql in cases:
            yield ctx, sql


def retained_inventory(table):
    for _, ctx, _ in batches(table):
        for attr in calls.TYPES:
            for _, _, sql in retained(attr, ctx["tables"][0]["primaryKey"]):
                yield ctx, sql


def variants(ctx, items):
    cols = ctx["tables"][0]["primaryKey"]
    qualified = ", ".join("m." + c for c in cols)
    reversed_keys = ", ".join(reversed(cols))
    for i, (label, attr, sql) in enumerate(items):
        if label == "sets":
            yield i, attr, sql.replace(f"({qualified}, m.flag)", f"({reversed_keys}, m.flag)")


def normalized_inventory(table):
    for _, ctx, items in batches(table):
        for _, _, sql in variants(ctx, items):
            yield ctx, sql


def setup(db, table, sig, ctx):
    relation, = ctx["tables"]
    ag.primary_key(db, table, relation["primaryKey"], relation["primaryKeyDeferrable"])
    registry = ctx["routineRegistry"]
    path = registry["searchPath"]
    matrix.install(db, sig, registry["definitions"])
    db.execute("SET LOCAL search_path TO " + ", ".join(path))
    effective, = db.execute("SELECT current_schemas(true)").fetchone()
    require(effective == (path if "pg_catalog" in path else ["pg_catalog"] + path), effective)


def initially_deferred(db, cols, rows, observations):
    """Confirm that the initial mode of a deferrable key is immaterial."""
    db.execute("ALTER TABLE public.measurements DROP CONSTRAINT measurements_pkey")
    db.execute("ALTER TABLE public.measurements ADD PRIMARY KEY (" + ", ".join(cols) +
               ") DEFERRABLE INITIALLY DEFERRED")
    flags = db.execute("""
        SELECT condeferrable, condeferred FROM pg_constraint
         WHERE conrelid='public.measurements'::regclass AND contype='p'""").fetchall()
    require(flags == [(True, True)], flags)
    for row, result in zip(rows, observations, strict=True):
        require(calls.observe(db, row["source"]) == calls.observe(db, row["canonical"]) == result,
                ("initially deferred", row["source"], result))
    return 2 * len(rows)


def verify_dependency(db, sql, fields):
    """The view's rewrite rule must depend on the actual primary-key constraint."""
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + sql)
        constraints = db.execute("""
            SELECT k.contype, k.condeferrable, k.conrelid='public.measurements'::regclass, d.deptype
              FROM pg_catalog.pg_rewrite r
              JOIN pg_catalog.pg_depend d ON d.classid='pg_catalog.pg_rewrite'::regclass AND d.objid=r.oid
              JOIN pg_catalog.pg_constraint k ON d.refclassid='pg_catalog.pg_constraint'::regclass
                                            AND d.refobjid=k.oid
             WHERE r.ev_class='pg_temp.observed'::regclass AND r.rulename='_RETURN'""").fetchall()
        columns = db.execute("""
            SELECT attname, atttypid, attcollation FROM pg_catalog.pg_attribute
             WHERE attrelid='pg_temp.observed'::regclass AND attnum>0 ORDER BY attnum""").fetchall()
    require(constraints == [("p", False, True, "n")]
            and columns == [(n, t, 100 if t == 25 else 0) for n, t in fields], (sql, constraints, columns))


def normalized_keys(db, binary, schema, ctx, sig, items, rows):
    """Mix qualified and unqualified references and reverse composite key order."""
    pairs = list(variants(ctx, items))
    forms = calls.replay(binary, schema, ctx, [q for _, _, q in pairs])
    for (i, attr, _), row in zip(pairs, forms, strict=True):
        original = rows[i]
        result = calls.observe(db, row["source"])
        require(row["source"] != original["source"] and row["static"] == original["static"]
                and result == calls.observe(db, row["canonical"]), row["source"])
        verify(row, result, sig, ctx["routineRegistry"]["searchPath"], "sets", attr)
    return {key(ctx, row["source"]) for row in forms}


def malformed(binary, tmp, ctx, sql):
    """Bad key declarations must never provide or refute a dependency."""
    table, = ctx["tables"]
    raw = json.dumps(ctx)
    cases = {
        "duplicateFlag": raw.replace('"primaryKeyDeferrable": false',
                                     '"primaryKeyDeferrable": true, "primaryKeyDeferrable": false'),
        "duplicateColumns": raw.replace('"primaryKey": ["i"]', '"primaryKey": ["n"], "primaryKey": ["i"]'),
        "duplicateRelation": json.dumps(dict(ctx, tables=[table, table])),
        "missingKey": json.dumps(dict(ctx, tables=[{k: v for k, v in table.items() if k != "primaryKey"}])),
    }
    for label, edit in (
        ("emptyKey", dict(primaryKey=[])),
        ("unknownColumn", dict(primaryKey=["i", "missing"])),
        ("repeatedColumn", dict(primaryKey=["i", "i"])),
        ("nullable", dict(columns=[dict(c, nullable=True) for c in table["columns"]])),
        ("nullFlag", dict(primaryKeyDeferrable=None)),
        ("numericFlag", dict(primaryKeyDeferrable=0)),
        ("stringFlag", dict(primaryKeyDeferrable="false")),
        ("inconsistentMode", dict(primaryKeyInitiallyDeferred=True)),
    ):
        cases[label] = json.dumps(dict(ctx, tables=[dict(table, **edit)]))
    path = tmp / "malformed.json"
    outcomes = {}
    for label, schema in cases.items():
        require(schema != raw, label)
        path.write_text(schema)
        report = direct(binary, path, sql, "contract")
        require((report["status"] == "unsupported" or
                 (report["status"] == "invalid" and report["diagnostic"]["code"] == "invalid_environment"))
                and report["evidence"] == "none" and "outputColumns" not in report, (label, report))
        outcomes[label] = report["diagnostic"]["code"]
    return outcomes


def verify(row, native, sig, path, label, attr):
    sql, report = row["source"], row["static"]
    state, fields = native
    ns = "public" if label == "schema" else None
    trace = matrix.binding(sig, path, "sys_score", attr, ns, ("00000", [("v", 16)]))["visibleSystemCalls"]
    require(report["profile"] == PROFILE and report["assurance"] == "declarative"
            and report["externalConditions"] and {k: v for k, v in report.items() if k.startswith("visible")} ==
            dict(visibleRoutines=[], visibleSystemCalls=trace * sql.count("sys_score(")), (sql, report))
    if state == "00000":
        cols = [dict(name=n, type=TYPES[t], nullable=t != 20) for n, t in fields]
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation"
                and report["typePrecision"] == "exact" and report["catalogUnchanged"]
                and report["outputColumns"] == cols
                and report["outputCollations"] == ["default" if t == 25 else None for _, t in fields]
                and "diagnostic" not in report, (sql, cols, report))
    else:
        require(report["status"] == "invalid" and report["diagnostic"]["code"] == "postgresql." + state
                and report["evidence"] == "none" and "outputColumns" not in report, (sql, native, report))


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    native, before, syntax, checks = [], [], [], []
    kept, retained_ids, retained_states = [], set(), Counter()
    mapped = {False: set(), True: set()}
    deferred_checks, dependencies, normalized = 0, 0, set()
    with calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        table = calls.table_snapshot(db)
        boundary = ag.boundary(db, binary, tmp, table)
        cases = list(batches(table))
        refusals = malformed(binary, tmp, cases[0][1], cases[0][2][0][2])
        for i, (sig, ctx, items) in enumerate(cases):
            t, = ctx["tables"]
            cols, flag = t["primaryKey"], t["primaryKeyDeferrable"]
            path = ctx["routineRegistry"]["searchPath"]
            controls = [item for attr in calls.TYPES for item in retained(attr, cols)]
            with db.transaction(force_rollback=True):
                setup(db, table, sig, ctx)
                schema = tmp / f"catalog-{i}.json"
                sql = [q for _, _, q in items + controls]
                rows = calls.replay(binary, schema, ctx, sql)
                old = calls.replay(prior, schema, ctx, sql) if prior else None
                for j, ((label, attr, q), row) in enumerate(zip(items + controls, rows, strict=True)):
                    result = calls.observe(db, q)
                    require(result == calls.observe(db, row["canonical"]), q)
                    verify(row, result, sig, path, label, attr)
                    if prior:
                        require(all(old[j][k] == row[k] for k in ("ast", "canonical")), q)
                    if j >= len(items):
                        if prior:
                            verify(old[j], result, sig, path, label, attr)
                        retained_states[result[0]] += 1
                        retained_ids.add(key(ctx, q))
                        kept.append((schema, row))
                        continue
                    # Project each annotated variant back to the original six
                    # cases. They stay open when deferrability is omitted.
                    if label == "base" and cols == ["i"] and sig == "anyelement" and path == ["public"]:
                        require(result == (("42803", []) if flag else ("00000", [("sys_score", 16)])), q)
                        bare = {k: v for k, v in t.items() if k != "primaryKeyDeferrable"}
                        mapped[flag].add(key(dict(ctx, tables=[bare]), q))
                    if prior:
                        before.append(old[j]["static"])
                    if result[0] == "00000":
                        for form in (q, row["canonical"]):
                            verify_dependency(db, form, result[1])
                            dependencies += 1
                    syntax.append((row["ast"], row["canonical"]))
                    native.append(result)
                    checks.append((schema, row))
                normalized.update(normalized_keys(db, binary, schema, ctx, sig, items, rows[:len(items)]))
                if flag:
                    deferred_checks += initially_deferred(db, cols, rows[:len(items)], native[-len(items):])
    states = Counter(s for s, _ in native)
    if prior:
        require(fingerprint(before) == BEFORE and all(r["status"] == "unsupported" for r in before)
                and Counter(r["diagnostic"]["code"] for r in before) == REASONS, "changed baseline")
    ids = {key(ctx, q) for ctx, q in inventory(table)}
    size = len(ids)
    require(fingerprint(cases) == SOURCES and fingerprint(syntax) == SYNTAX and fingerprint(native) == NATIVE
            and states == STATES and len(checks) == size == deferred_checks == 2016, "key inventory changed")
    require(dependencies == 2*states["00000"] and len(normalized) == 96
            and not normalized & (ids | retained_ids), "key dependency checks changed")
    require(len(kept) == len(retained_ids) == 192 and not retained_ids & ids
            and retained_states == {"42703": 96, "42803": 96}, "retained inventory changed")
    require(len(mapped[False]) == boundary["deferred"] == 6 and mapped[True] == mapped[False]
            and fingerprint(sorted(mapped[False])) == boundary["contextsSha256"]
            == "30b22dde079bfe2f51a099b2f63c315de3e7f690398daf1c9b66835e6b7132a1",
            "changed ambiguous key contexts")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda item: matrix.tiers(binary, *item), checks + kept):
            pass
    require(start == digest(binary) and pg == digest(bins / "postgres")
            and (not prior or digest(prior) == PRIOR), "changed executable")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), matrixDriverSha256=digest(Path(matrix.__file__)),
                aggregateDriverSha256=digest(Path(ag.__file__)), sharedDriverSha256=digest(Path(calls.__file__)),
                contexts=size, contextsSha256=fingerprint(sorted(ids)),
                distinctSources=len({row["source"] for _, row in checks}), priorReasons=REASONS,
                sourcesSha256=SOURCES, syntaxSha256=SYNTAX, nativeSha256=NATIVE, priorReportsSha256=BEFORE,
                reportsSha256=fingerprint([r["static"] for _, r in checks]), nativeStates=states,
                resolvedStates=states, deferred=0, typedChecks=2*size, nativeChecks=2*size, assuranceChecks=4*size,
                initiallyDeferredChecks=deferred_checks, viewDependencyChecks=dependencies,
                normalizedKeyControls=dict(contexts=len(normalized), contextsSha256=fingerprint(sorted(normalized)),
                                           typedChecks=2*len(normalized), nativeChecks=2*len(normalized)),
                omittedMetadata=boundary, malformedMetadata=refusals,
                retainedControls=dict(contexts=len(kept), contextsSha256=fingerprint(sorted(retained_ids)),
                                      nativeStates=retained_states, typedChecks=2*len(kept),
                                      nativeChecks=2*len(kept), assuranceChecks=4*len(kept)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        result = run(args.binary, args.local_bin, Path(tmp), args.prior_binary, args.jobs)
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "grouped primary-key contexts", result["resolvedStates"])
