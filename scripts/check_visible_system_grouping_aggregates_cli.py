#!/usr/bin/env python3
"""Check mixed stock aggregates, system keys and primary-key boundaries."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_visible_system_applications_cli as matrix
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PROFILE
from check_visible_system_application_population import key

PRIOR = "32e27fc4686c6cb2ada81c3ced2c5b7a4bede0fceac552972cdcc2fa5872694d"
SOURCES = "2194acd76ef6affc87895c07f0a524e9a350c5528c256a3329d0bd9f36eb3164"
SYNTAX = "1fbfefcea20e6d220f58ed7c401723cb511cdf777f25981cc3c65991bf6532d7"
NATIVE = "6b548f8a1a82675cedcc5229472b00fe4a9550cb10207045ccce73173ed3de20"
BEFORE = "860b4ac321fad84b173f44cf6b7950dcafc100e0d75e33a716d2885c0e313a0b"
REASONS = {"group_by": 1056, "having": 96}
STATES = {"00000": 688, "42601": 48, "42803": 304, "42804": 48, "42883": 64}
TYPES = {16: "bool", 20: "bigint", 23: "int32"}


def programs(attr):
    raw = "m." + attr
    f = f"sys_score({raw})"
    q = "public." + f
    # The leftmost call is in the target. A second occurrence in a key
    # follows HAVING and sorting. Both spellings must preserve this order.
    for label, target, clause in (
        ("implicit", f, "HAVING count(*) > 0"),
        ("rawPredicate", f, "HAVING " + f),
        ("inferred", f, "GROUP BY sys_score"),
        ("explicit", f + " AS sys_score", "GROUP BY sys_score"),
        ("star", f + ", count(*)", "GROUP BY 1"),
        ("starKey", f, "GROUP BY count(*)"),
        ("starAlias", f + ", count(*) AS nrows", "GROUP BY nrows"),
        ("starPredicate", f, f"GROUP BY {raw} HAVING count(*) > 0"),
        ("starSort", f, f"GROUP BY {raw} ORDER BY count(*)"),
        ("starFilter", f, "WHERE count(*) > 0 GROUP BY 1"),
        ("distinct", f + ", count(DISTINCT m.i)", "GROUP BY 1"),
        ("ordinary", f + ", count(m.i)", "GROUP BY 1"),
        ("mixed", f + ", min(m.i), max(m.i), sum(m.i), count(*)", "GROUP BY 1"),
        ("expression", f + ", sum(m.i) + 1 AS total", "GROUP BY 1 ORDER BY total"),
        ("predicate", f, f"GROUP BY {q} HAVING max(m.i) > 0"),
        ("badPredicate", f, "GROUP BY 1 HAVING count(*)"),
        ("partKey", f, "GROUP BY m.i"),
        ("rawSort", f, f"GROUP BY {raw} ORDER BY {raw}"),
        ("rawSortFree", f, f"GROUP BY {f} ORDER BY {raw}"),
        ("boolCast", f + "::boolean", "GROUP BY " + q),
        ("boolCastKey", f, f"GROUP BY {q}::boolean"),
        ("comparison", f + " = false AS score", "GROUP BY 1"),
        ("null", f, "GROUP BY NULL"),
        ("multiSort", f, f"GROUP BY 1 ORDER BY 1, {f}"),
    ):
        yield attr, label, f"SELECT {target} FROM public.measurements AS m {clause}"


def with_primary(table, cols):
    if not cols:
        return table
    fields = [dict(c, nullable=False) if c["name"] in cols else c for c in table["columns"]]
    return dict(table, primaryKey=cols, columns=fields)


def batches(table):
    items = [item for attr in calls.TYPES for item in programs(attr)]
    for keys in ([], ["i", "n"]):
        for sig in ("anyelement", "anycompatible"):
            for path in matrix.survey.PATHS:
                registry = dict(searchPath=path, definitions=matrix.definitions(sig))
                yield sig, dict(tables=[with_primary(table, keys)], routineRegistry=registry), items


def inventory(table):
    for _, context, items in batches(table):
        for _, _, sql in items:
            yield context, sql


def primary_key(db, table, cols, deferrable):
    if cols:
        db.execute("ALTER TABLE public.measurements ADD PRIMARY KEY (" + ", ".join(cols) + ") " +
                   ("DEFERRABLE" if deferrable else "NOT DEFERRABLE"))
    descriptor = calls.table_snapshot(db)
    keys = db.execute("""
        SELECT array_agg(a.attname ORDER BY k.ord), p.condeferrable
          FROM pg_constraint p, unnest(p.conkey) WITH ORDINALITY AS k(num, ord), pg_attribute a
         WHERE p.conrelid='public.measurements'::regclass AND p.contype='p'
           AND a.attrelid=p.conrelid AND a.attnum=k.num
         GROUP BY p.oid, p.condeferrable""").fetchall()
    require(keys == ([(cols, deferrable)] if cols else []), keys)
    if cols:
        descriptor["primaryKey"] = cols
    require(descriptor == with_primary(table, cols), descriptor)


def boundary(db, binary, tmp, table):
    """The same supplied schema admits two different PostgreSQL outcomes."""
    defs = matrix.definitions("anyelement")
    ctx = dict(tables=[with_primary(table, ["i"])], routineRegistry=dict(searchPath=["public"], definitions=defs))
    queries = [sql for attr in calls.TYPES for _, label, sql in programs(attr) if label == "partKey"]
    rows = calls.replay(binary, tmp / "boundary.json", ctx, queries)
    observations = []
    for deferrable in (False, True):
        with db.transaction(force_rollback=True):
            primary_key(db, table, ["i"], deferrable)
            matrix.install(db, "anyelement", defs)
            db.execute("SET LOCAL search_path TO public")
            for row in rows:
                state = row["static"]
                require(state["status"] == "unsupported" and state["evidence"] == "none", state)
                native = calls.observe(db, row["source"])
                require(native == calls.observe(db, row["canonical"])
                        and native == (("42803", []) if deferrable else ("00000", [("sys_score", 16)])),
                        (deferrable, row["source"], native))
                observations.append((row["source"], deferrable, native))
    return dict(contexts=len(rows), deferred=len(rows), nativeChecks=2 * len(observations),
                nativeSha256=fingerprint(observations), contextsSha256=fingerprint(sorted(key(ctx, q) for q in queries)))


def verify(row, native, sig, path, attr):
    sql, report = row["source"], row["static"]
    state, fields = native
    qualifications = [None]
    # An unavailable ordering operator prevents a subsequent key lookup.
    if state != "42883":
        qualifications.extend(["public"] * sql.count("public.sys_score("))
        qualifications.extend([None] * (sql.count("sys_score(") - len(qualifications)))
    expected = [matrix.binding(sig, path, "sys_score", attr, ns, ("00000", [("v", 16)]))["visibleSystemCalls"][0]
                for ns in qualifications]
    require(report["profile"] == PROFILE and report["assurance"] == "declarative"
            and report["externalConditions"] and {k: v for k, v in report.items() if k.startswith("visible")} ==
            dict(visibleRoutines=[], visibleSystemCalls=expected), (sql, report))
    if state == "00000":
        cols = [dict(name=n, type=TYPES[t], nullable=n != "count") for n, t in fields]
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation"
                and report["typePrecision"] == "exact" and report["catalogUnchanged"]
                and report["outputColumns"] == cols and report["outputCollations"] == [None] * len(cols)
                and "diagnostic" not in report, (sql, cols, report))
    else:
        require(report["status"] == "invalid" and report["diagnostic"]["code"] == "postgresql." + state
                and report["evidence"] == "none" and "outputColumns" not in report, (sql, native, report))


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    native, before, syntax, checks = [], [], [], []
    with calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        table = calls.table_snapshot(db)
        controls = boundary(db, binary, tmp, table)
        cases = list(batches(table))
        for i, (sig, ctx, items) in enumerate(cases):
            with db.transaction(force_rollback=True):
                primary_key(db, table, ctx["tables"][0].get("primaryKey", []), False)
                registry = ctx["routineRegistry"]
                path = registry["searchPath"]
                matrix.install(db, sig, registry["definitions"])
                db.execute("SET LOCAL search_path TO " + ", ".join(path))
                effective, = db.execute("SELECT current_schemas(true)").fetchone()
                require(effective == (path if "pg_catalog" in path else ["pg_catalog"] + path), effective)
                schema = tmp / f"catalog-{i}.json"
                sql = [q for _, _, q in items]
                rows = calls.replay(binary, schema, ctx, sql)
                old = calls.replay(prior, schema, ctx, sql) if prior else None
                for j, ((attr, _, q), row) in enumerate(zip(items, rows, strict=True)):
                    if prior:
                        require(all(old[j][k] == row[k] for k in ("ast", "canonical")), q)
                        before.append(old[j]["static"])
                    syntax.append((row["ast"], row["canonical"]))
                    result = calls.observe(db, q)
                    require(result == calls.observe(db, row["canonical"]), q)
                    verify(row, result, sig, path, attr)
                    native.append(result)
                    checks.append((schema, row))
    states = Counter(s for s, _ in native)
    if prior:
        require(fingerprint(before) == BEFORE and all(r["status"] == "unsupported" for r in before)
                and Counter(r["diagnostic"]["code"] for r in before) == REASONS, "changed baseline")
    ids = {key(ctx, q) for ctx, q in inventory(table)}
    size = len(ids)
    require(fingerprint(cases) == SOURCES and fingerprint(syntax) == SYNTAX and fingerprint(native) == NATIVE
            and states == STATES and len(checks) == size == 1152, "aggregate inventory changed")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda item: matrix.tiers(binary, *item), checks):
            pass
    require(start == digest(binary) and pg == digest(bins / "postgres")
            and (not prior or digest(prior) == PRIOR), "changed executable")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), matrixDriverSha256=digest(Path(matrix.__file__)),
                sharedDriverSha256=digest(Path(calls.__file__)), contexts=size, contextsSha256=fingerprint(sorted(ids)),
                distinctSources=len({row["source"] for _, row in checks}), priorReasons=REASONS,
                sourcesSha256=SOURCES, syntaxSha256=SYNTAX, nativeSha256=NATIVE, priorReportsSha256=BEFORE,
                reportsSha256=fingerprint([r["static"] for _, r in checks]), nativeStates=states,
                resolvedStates=states, deferred=0, typedChecks=2*size, nativeChecks=2*size, assuranceChecks=4*size,
                primaryKeyControls=controls)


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
    print(result["contexts"], "grouped aggregate contexts", result["resolvedStates"])
