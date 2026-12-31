#!/usr/bin/env python3
"""Exercise application overloads in operators, predicates, sorting and aggregation.

A predicate may reject a call whose return type is valid in the target
list. Observe each inner call independently of its enclosing expression.
Keep explicit GROUP BY controls separate from implicit aggregation.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_visible_system_applications_cli as matrix
import check_visible_system_row_calls_cli as calls
from audit_visible_system_applications import PATHS
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PROFILE

PRIOR = "0ca80eedda6a3e8b31d909ea5854b6da95c4873fe364d9af3a44cf27b91f2e30"
SOURCES = "f45022cf316bfddf530ac8c1c3745117c1b3d7f8e693cab909907b23793cf31a"
SYNTAX = "29de4d8ab10cd9ec0fb89549035ab0f89697c0ba15cb323f08615e550f7fcd84"
BEFORE = "13f887637f4c640d8a5249e675e421cd24f82444423bb95994b6582b3ed45247"
NATIVE = "00e1129e1d18135c3631c06474a170ce4c007de394e29f9d3c83b39631697b97"
REASONS = {"whole_row_function": 270, "function_signature": 126}
GROUP_SOURCES = "2c08460dc0aa530bfa7da5d93c5ee524cdd4076063372eadc666300b52798eda"
GROUP_SYNTAX = "4206c208a58c271d7ae76562f86cd9baf759013e2b719d152173390b2cd214a7"
GROUP_BEFORE = "9492e97b690063d486838579a2c37d864734793df04d842407f255b7a156d4a7"
GROUP_NATIVE = "fbd424262271e96284dcbab86a0e1e7e7d35a7a53dc8c25c36efe8cf0cc00c3a"
LABELS = {16: "bool", 20: "bigint", 23: "int32", 25: "text"}

SIGNATURES = {
    "tid": "ctid",
    "xid": "xmin",
    "cid": "cmin",
    "oid": "tableoid",
    "regclass": "tableoid",
    "xid, integer DEFAULT 1": "xmax",
    "VARIADIC tid[]": "ctid",
    "anyelement": "cmax",
    "anycompatible": "xmin",
}


def programs(signature):
    col = "m." + SIGNATURES[signature]
    f = f"sys_score({col})"
    q = f"public.sys_score({col})"
    call = f"abs({col})"
    for expr, clause, names in (
        (f"NOT {f} AS v", "", "sys_score"),
        (f"{f} AND m.flag AS v", "", "sys_score"),
        (f"m.flag OR {q} AS v", "", "public.sys_score"),
        (f"{f} = m.flag AS v", "", "sys_score"),
        (f"{q} IS NULL AS v", "", "public.sys_score"),
        (f"{call} IS NOT NULL AS v", "", "abs"),
        (f"{call} + 1 AS v", "", "abs"),
        (f"lower({f}::text) AS v", "", "sys_score"),
        (f"length({q}::text) AS v", "", "public.sys_score"),
        (f"coalesce({q},m.flag) AS v", "", "public.sys_score"),
        (f"case when {f} then 1 else 2 end AS v", "", "sys_score"),
        ("m.i", f" WHERE {call}", "abs"),
        ("m.i", f" WHERE NOT {q}", "public.sys_score"),
        ("m.i", f" WHERE {f} AND {call}", "sys_score abs"),
        ("m.i", f" ORDER BY {q}", "public.sys_score"),
        (f"count({col}) AS v", f" ORDER BY {f}", "count sys_score"),
        (f"{f} AS v, count({col}) AS c", "", "sys_score count"),
        (f"count({col}) AS v", f" WHERE {f}", "count sys_score"),
        (f"count({col}) AS v", f" WHERE {f} ORDER BY {q}", "count sys_score public.sys_score"),
        (f"{q} AS v", f" WHERE {f} ORDER BY {call}", "public.sys_score sys_score abs"),
        ("m.i", f" WHERE quote_literal({col})", "quote_literal"),
        ("m.i", f" WHERE pg_typeof({col})", "pg_typeof"),
    ):
        yield names.split(), f"SELECT {expr} FROM public.measurements AS m{clause}"


def inventory(table, controls=False):
    for sig, attr in SIGNATURES.items():
        if controls:
            call = f"sys_score(m.{attr})"
            items = [(["sys_score", "sys_score"],
                      f"SELECT {call} AS v FROM public.measurements AS m GROUP BY {call}")]
        else:
            items = list(programs(sig))
        for search in PATHS:
            registry = dict(searchPath=search, definitions=matrix.definitions(sig))
            yield dict(tables=[table], routineRegistry=registry), items


def inner_calls(db, apps, sig, search, items):
    attr = SIGNATURES[sig]
    results = {}
    for callee in sorted({n for names, _ in items for n in names}):
        schema, _, name = callee.rpartition(".")
        query = f"SELECT {callee}(m.{attr}) AS v FROM public.measurements AS m"
        native = calls.observe(db, query)
        witness = matrix.binding(sig, search, name, attr, schema or None, native)
        if native[0] == "00000":
            entry, = witness["visibleSystemCalls"]
            if name == "count":
                entry["kind"] = "aggregate"
            argument = matrix.ATTR_TYPES[calls.TYPES[attr]]
            if entry["schema"] == "public":
                fact = dict(kind="scalar", oid=apps[name], argument=argument, result=16, many=False)
            else:
                fact = matrix.stock()[name, argument]
            require(native[1] == [("v", fact["result"])], (query, native))
            calls.probe(db, query, attr, fact)
        results[callee] = witness
    return results


def verify(row, native, names, bindings):
    sql, report = row["source"], row["static"]
    state, fields = native
    evidence = {k: v for k, v in report.items() if k.startswith("visible")}
    if state == "42725":
        require(len(names) == 1 and "visibleAmbiguity" in bindings[names[0]], (sql, report))
        target = bindings[names[0]]
    else:
        target = dict(visibleSystemCalls=[bindings[n]["visibleSystemCalls"][0] for n in names])
    require(report["profile"] == PROFILE and report["assurance"] == "declarative"
            and report["externalConditions"] and evidence == dict(target, visibleRoutines=[]), (sql, target, report))
    if state == "00000":
        nullable = not any(t in sql for t in (" IS NULL", " IS NOT NULL", "case when"))
        columns = [dict(name=n, type=LABELS[t], nullable=nullable) for n, t in fields]
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation"
                and report["catalogUnchanged"] and report["typePrecision"] == "exact" and "diagnostic" not in report
                and report["outputColumns"] == columns and report["outputCollations"] ==
                ["default" if t == 25 else None for _, t in fields], (sql, native, report))
    else:
        require(report["status"] == "invalid" and report["evidence"] == "none"
                and report["diagnostic"]["code"] == "postgresql." + state
                and not {"outputColumns", "outputCollations"}.intersection(report), (sql, native, report))


def summary(batches, observations, prior, controls):
    sources, syntax, before, native = ((GROUP_SOURCES, GROUP_SYNTAX, GROUP_BEFORE, GROUP_NATIVE)
                                       if controls else (SOURCES, SYNTAX, BEFORE, NATIVE))
    reasons = {"group_by": 18} if controls else REASONS
    old, rows, results = zip(*observations, strict=True)
    reports = [r["static"] for r in rows]
    total = len(reports)
    require(fingerprint(batches) == sources and fingerprint(results) == native
            and fingerprint([(r["ast"], r["canonical"]) for r in rows]) == syntax, "expression inventory changed")
    if prior:
        require(all(o["status"] == "unsupported" for o in old) and fingerprint(old) == before
                and Counter(o["diagnostic"]["code"] for o in old) == reasons, "changed prior decisions")
    counts = Counter(r[0] for r in results)
    return dict(contexts=total, distinctSources=len({r["source"] for r in rows}), priorReasons=reasons,
                sourcesSha256=sources, syntaxSha256=syntax, nativeSha256=native, priorReportsSha256=before,
                reportsSha256=fingerprint(reports), nativeStates=counts, resolvedStates=counts,
                deferred=0, typedChecks=2*total, nativeChecks=2*total, assuranceChecks=4*total)


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    main, groups, checks = [], [], []
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        table = calls.table_snapshot(db)
        batches, controls = list(inventory(table)), list(inventory(table, True))
        require(fingerprint(batches) == SOURCES and fingerprint(controls) == GROUP_SOURCES, "unexpected inputs")
        signatures = [sig for sig in SIGNATURES for _ in PATHS]
        for sig, (context, items), (other, extra) in zip(signatures, batches, controls, strict=True):
            registry = context["routineRegistry"]
            search = registry["searchPath"]
            require(context == other, "changed control catalog")
            with db.transaction(force_rollback=True):
                apps = matrix.install(db, sig, registry["definitions"])
                db.execute("SET LOCAL search_path TO " + ", ".join(search))
                effective, = db.execute("SELECT current_schemas(true)").fetchone()
                require(effective == (search if "pg_catalog" in search else ["pg_catalog"] + search), effective)
                bindings = inner_calls(db, apps, sig, search, items)
                path = tmp / f"schema-{len(checks)}.json"
                sources = [q for _, q in items + extra]
                old = calls.replay(prior, path, context, sources) if prior else None
                rows = calls.replay(binary, path, context, sources)
                for i, ((names, sql), row) in enumerate(zip(items + extra, rows, strict=True)):
                    if prior:
                        require(all(old[i][k] == row[k] for k in ("ast", "canonical")), ("changed syntax", sql))
                    observed = calls.observe(db, sql)
                    require(calls.observe(db, row["canonical"]) == observed, ("native round trip", sql))
                    verify(row, observed, names, bindings)
                    if i >= len(items):
                        require(observed == ("00000", [("v", 16)]), (sql, observed))
                    dest = main if i < len(items) else groups
                    dest.append((old[i]["static"] if prior else None, row, observed))
                    checks.append((path, row))
    result = summary(batches, main, prior, False)
    grouped = summary(controls, groups, prior, True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda pair: matrix.tiers(binary, *pair), checks):
            pass
    require(digest(binary) == start and digest(bins / "postgres") == pg
            and (not prior or digest(prior) == PRIOR), "executable changed")
    return dict(result, serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), matrixDriverSha256=digest(Path(matrix.__file__)),
                groupControls=grouped)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args.binary, args.local_bin, Path(tmp), args.prior_binary, args.jobs)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "system application expressions", report["resolvedStates"])
