#!/usr/bin/env python3
"""Stress PostgreSQL 16.15 window analysis separately from the coverage inventory.

Use a disposable local cluster or a DSN for a test database with an empty
public schema. All fixtures and probes are contained in a rolled-back transaction.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import psycopg

import check_visible_system_window_edges_cli as edge
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_application_population import key

PRIOR = "d8924f93de4ec7bdc2d515d25d1d02486f28d16c1e70c0173221a8e90ebac749"
SOURCES = "280a2d75261890f8a7612df398e39e85197c4716516fbaeed31667d6bf99254f"
CONTEXTS = "2c8fc6f92ebb1c807dbd21eb6045da6f057b8ac04a6bcb7d580a7e166685449d"
SYNTAX = "855a3a7e10fd2650cafa1869bf0258fd51aa523410c180d518a5e066c4ae5d05"
NATIVE = "5f0eddff698ec6d906770820abd77b86571e1339903a01d0073215f7aedac98e"
BEFORE = "ed479ee3ce5ab4f98ad778cd2a4186e1578f5aec0402b4d88f161a506d8c067b"
TYPES = {16: "bool", 20: "bigint", 21: "smallint", 23: "int32", 25: "text", 1700: "numeric"}

# Positions are zero-based in the pinned, deduplicated source list.
# Grammar errors never count as static decisions. For the five old copy
# errors, the missing ORDER BY column takes precedence over inheritance.
GRAMMAR = {123, 124, 125, 126}
PRIOR_WRONG = {370, 374, 375, 376, 378}
PRIOR_DECIDED = {
    192, 193, 196, 197, 209, 210, 213, 214, 225, 226, 227, 228, 229, 230, 231, 242, 243,
    244, 245, 246, 247, 248, 327, 334, 353, 354, 355, 364, 367, 368, 370, 371, 372, 373,
    374, 375, 376, 378, 380, 384, 387, 388, 389, 390, 415, 416, 417, 418, 419, 420, 422,
}


def cases():
    f = "sys_score(m.ctid)"
    lag = f"lag({f}) OVER ()"
    fr = " FROM public.measurements AS m"
    for value in (
        lag, "count(*) OVER ()", f"count(*) FILTER (WHERE {f})",
        f"row_number() OVER (ORDER BY {f})", f"rank() OVER (PARTITION BY {f})",
        f"first_value({f}) OVER ()", f"count({f}) OVER (ORDER BY m.i)",
    ):
        for output in (
            value, value + "::text", value + "::text::text", f"CASE WHEN true THEN NULL ELSE {value} END",
            f"CASE WHEN false THEN NULL ELSE {value}::text END", f"CASE WHEN true THEN {value} ELSE NULL END",
            f"coalesce({value},NULL)",
        ):
            prefix = "" if f in value else f + ", "
            yield "label", f"SELECT {prefix}{output}{fr}"
    for k in (
        "m.i,m.i", "i,m.i DESC", 'm.i,"i"', "m.i,m.i::int", "m.i,m.n", f, f + "," + f,
        f + ",public." + f, "m.i,m.i NULLS FIRST", "m.i,m.i+0", "m.i", "m.n", "m.flag", "m.label",
    ):
        yield "rangeKey", f"SELECT lag({f}) OVER (ORDER BY {k} RANGE 1 PRECEDING){fr}"
    for mode in ("RANGE", "ROWS", "GROUPS"):
        for bound in (
            f + "::integer", f + "::integer + 1", f, "m.i", "m.label", "m.missing", "TRUE", "-1", "NULL", "0.1",
            "'foo'", "'50000000000000000000000'", lag, lag + "::integer", "count(*)", "sum(m.i)",
        ):
            yield "offset", f"SELECT lag({f}) OVER (ORDER BY m.i {mode} {bound} PRECEDING){fr}"
        for left in ("m.i", "TRUE", lag, lag + "::integer"):
            yield "offsetOrder", (f"SELECT lag({f}) OVER (ORDER BY m.i {mode} "
                                  f"BETWEEN {left} PRECEDING AND m.missing FOLLOWING){fr}")
    for spec in (
        "ROWS 1 FOLLOWING", "ROWS UNBOUNDED FOLLOWING", "ROWS BETWEEN CURRENT ROW AND 1 PRECEDING",
        "GROUPS BETWEEN 1 FOLLOWING AND 1 PRECEDING", "RANGE 1 PRECEDING", "GROUPS CURRENT ROW",
        "PARTITION BY m.flag GROUPS 1 PRECEDING", "RANGE BETWEEN CURRENT ROW AND CURRENT ROW EXCLUDE TIES",
    ):
        yield "bounds", f"SELECT lag({f}) OVER ({spec}){fr}"
    for value in (
        lag, "count(*) OVER ()", "lag(m.flag) OVER missing_window", "count(*)", "sum(m.i)", "m.i", "m.missing",
        "row_number() OVER ()", f"count({f}) OVER ()", f"count(DISTINCT {f}) OVER ()", "lag(m.flag) OVER ()",
    ):
        for wrapper in (
            "count({})", "sum({})", "lag({}) OVER ()", "count({}) OVER ()", "sum({}) OVER ()",
            "count(*) FILTER (WHERE {})", "count(*) FILTER (WHERE {}) OVER ()",
            "row_number() OVER (ORDER BY {})", "rank() OVER (PARTITION BY {})",
        ):
            yield "nested", f"SELECT {f}, {wrapper.format(value)}{fr}"
        for place in (
            " WHERE {}", " HAVING {}", " GROUP BY {}", " ORDER BY {}",
            " WHERE {} AND m.missing", " HAVING {} AND m.missing",
            " GROUP BY {}, m.missing", " ORDER BY {}, m.missing",
        ):
            yield "placement", f"SELECT {f}{fr}" + place.format(value)
    for expr in (lag, "count(*)", "sum(m.i)", "rank() OVER ()", "lag(m.i) OVER ()", "m.missing"):
        for form in (
            "CASE WHEN {} THEN m.missing ELSE false END", "{} AND m.missing", "m.missing AND {}",
            "coalesce({},m.missing)", "lag({},m.missing) OVER ()", "count({}) FILTER (WHERE m.missing)",
            "count(*) FILTER (WHERE {} AND m.missing)",
        ):
            yield "order", f"SELECT {f}, {form.format(expr)}{fr}"
    for spec in (
        "w", "(w)", "(w ORDER BY m.i)", "(w PARTITION BY m.i)", "(w ORDER BY m.missing)",
        "(w ROWS 1 PRECEDING)", "(w RANGE 1 PRECEDING)", "unknown_window",
    ):
        for base in ("ORDER BY m.i", "ORDER BY m.i ROWS CURRENT ROW", "PARTITION BY m.n", "ORDER BY m.missing"):
            yield "copy", f"SELECT lag({f}) OVER {spec}{fr} WINDOW w AS ({base})"
    for target in (
        lag, f"row_number() OVER (ORDER BY {f})", f"count({f}) OVER ()", f,
        "lag(m.i) OVER ()", f"count(*) FILTER (WHERE {f})",
    ):
        for clause in (
            f" GROUP BY {f}", f" GROUP BY NOT {f}", " GROUP BY 1", " GROUP BY 2",
            " GROUP BY m.i", " HAVING count(*)>0", " ORDER BY 3", " GROUP BY m.i ORDER BY 3",
        ):
            yield "group", f"SELECT {f}, {target}{fr}{clause}"
    for a in (f, "m.i", "m.flag", "m.n", "true", "NULL", "1", "1.5", "m.missing"):
        for b in (f, "m.i", "m.n", "false", "NULL"):
            yield "signature", f"SELECT {f}, lag({a},1,{b}) OVER (){fr}"
            yield "signature", f"SELECT {f}, lead({a},{b}) OVER (){fr}"

    # RANGE counts distinct analyzed sort entries. Qualification,
    # redundant casts and repeated aggregate arguments need separate tests.
    for keys in (
        f"count({f}),count({f})", f"count({f}),count(public.{f})", "m.i,(i+0)",
        "m.i,m.i::int::int", "m.i::int8,i::bigint", "i::int,i::int4", "sum(m.i),sum(i)",
        "count(*),count(*) DESC", "m.i, m.i + 0", "1, 1", "1, 1::integer", "1::smallint, 1::integer",
    ):
        spec = f"OVER (ORDER BY {keys} RANGE 1 PRECEDING)"
        yield "aggregateKey", f"SELECT count({f}) {spec}{fr}"
        yield "rankKey", f"SELECT row_number() {spec}{fr} WHERE {f}"


@contextmanager
def database(bins, dsn):
    if bins:
        with edge.calls.local_cluster(bins) as db:
            yield db
    else:
        with psycopg.connect(dsn, autocommit=True, prepare_threshold=None) as db:
            yield db


def parse_failure(db, binary, path, sql, prior):
    # Check the actual parser error origin. SQLSTATE 42P20 can also
    # arise during semantic analysis of syntactically legal windows.
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
    except psycopg.Error as exc:
        require(exc.sqlstate == "42P20" and exc.diag.source_function == "base_yyparse",
                (sql, exc.sqlstate, exc.diag.source_function))
        position = int(exc.diag.statement_position)
    else:
        raise AssertionError(("expected a frame grammar rejection", sql))
    for exe in ([binary, prior] if prior else [binary]):
        raw = subprocess.run([exe, "--postgres"], input=sql, capture_output=True, text=True, timeout=30)
        require(raw.returncode == 1 and raw.stderr.startswith("parse error:"), (sql, raw))
        typed = subprocess.run([exe, "--postgres-typed", "--schema", path], input=sql,
                               capture_output=True, text=True, timeout=30)
        require(typed.returncode == 3 and not typed.stderr
                and json.loads(typed.stdout)["status"] == "typed-unavailable", (sql, typed))
    return position


def agrees(doc, native):
    state, fields = native
    if state == "00000":
        return (doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
                and "diagnostic" not in doc
                and [(x["name"], x["type"]) for x in doc["outputColumns"]] == [(n, TYPES[t]) for n, t in fields])
    return (doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + state
            and doc["evidence"] == "none" and "outputColumns" not in doc)


def baseline(prior, path, ctx, sources, positions, native):
    rows = edge.calls.replay(prior, path, ctx, sources)
    reports = [row["static"] for row in rows]
    require(fingerprint(reports) == BEFORE and fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX,
            "predecessor changed")
    for i, doc in zip(positions, reports, strict=True):
        if i in PRIOR_WRONG:
            require(native[i][0] == "42703" and doc["diagnostic"]["code"] == "postgresql.42P20", i)
        elif i in PRIOR_DECIDED:
            require(agrees(doc, native[i]), (i, doc))
        else:
            require(doc["status"] == "unsupported", (i, doc))


def run(binary, bins, tmp, prior, jobs, dsn=None):
    start = digest(binary)
    pg = digest(bins / "postgres") if bins else None
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    samples = list(dict.fromkeys(cases()))
    require(len(samples) == len({q for _, q in samples}) == 553 and fingerprint(samples) == SOURCES,
            "window control sources changed")
    positions = [i for i in range(len(samples)) if i not in GRAMMAR]
    sources = [samples[i][1] for i in positions]
    path = tmp / "schema.json"
    grammar, checks, problems, fixed = [], [], [], []
    resolved, deferred, retained = Counter(), Counter(), Counter()
    with database(bins, dsn) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        db.execute("SET LOCAL statement_timeout='8s'")
        db.execute("SET LOCAL search_path TO pg_catalog, public")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        table = edge.calls.table_snapshot(db)
        sig, ctx, _ = next(edge.batches(table))
        edge.install(db, sig, ctx)
        ids = {key(ctx, q) for _, q in samples}
        require(len(ids) == len(samples) and fingerprint(sorted(ids)) == CONTEXTS,
                "changed system column catalog")
        native = [edge.calls.observe(db, q) for _, q in samples]
        require(fingerprint(native) == NATIVE, "changed PostgreSQL outcomes")
        if prior:
            baseline(prior, path, ctx, sources, positions, native)
        rows = edge.calls.replay(binary, path, ctx, sources)
        require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX,
                "typed window control syntax changed")
        for i in sorted(GRAMMAR):
            sql = samples[i][1]
            require(native[i] == ("42P20", []), (i, native[i]))
            position = parse_failure(db, binary, path, sql, prior)
            grammar.append(dict(index=i, sql=sql, state="42P20", parser="base_yyparse", position=position))
        for i, row in zip(positions, rows, strict=True):
            label, sql = samples[i]
            doc, state = row["static"], native[i][0]
            require(edge.calls.observe(db, row["canonical"]) == native[i], ("native round trip", sql))
            if doc["status"] == "unsupported":
                require(doc["evidence"] == "none" and doc["diagnostic"]["code"], (sql, doc))
                if i in PRIOR_DECIDED:
                    problems.append((i, label, sql, "lost predecessor decision", state))
                deferred[state] += 1
                continue
            if not agrees(doc, native[i]):
                problems.append((i, label, sql, native[i], doc["status"],
                                 doc.get("diagnostic", {}).get("code"), doc.get("outputColumns")))
                continue
            if i in PRIOR_WRONG:
                require(state == "42703", (i, state))
                fixed.append(dict(index=i, sql=sql, previousState="42P20", nativeState=state))
            elif i in PRIOR_DECIDED:
                retained[state] += 1
            else:
                resolved[state] += 1
            checks.append(row)
    require(not problems, ("window control disagreements", len(problems), problems))
    require(sum(retained.values()) == 46 and len(fixed) == 5
            and len(checks) + sum(deferred.values()) == len(rows) == 549, "lost predecessor decisions")
    require(not deferred and sum(resolved.values()) == 498, ("undecided window controls", deferred))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda row: edge.matrix.tiers(binary, path, row), checks):
            pass
    require(start == digest(binary) and (not bins or pg == digest(bins / "postgres"))
            and (not prior or digest(prior) == PRIOR), "changed executable")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), edgeDriverSha256=digest(Path(edge.__file__)),
                sharedDriverSha256=digest(Path(edge.calls.__file__)), matrixDriverSha256=digest(Path(edge.matrix.__file__)),
                contexts=len(samples), contextsSha256=CONTEXTS, sourcesSha256=SOURCES, nativeSha256=NATIVE,
                syntaxSha256=SYNTAX, priorReportsSha256=BEFORE, reportsSha256=fingerprint([r["static"] for r in rows]),
                typedContexts=len(rows), typedChecks=2*len(rows), nativeChecks=2*len(rows), assuranceChecks=4*len(checks),
                nativeStates=Counter(native[i][0] for i in positions), decided=len(checks), retainedStates=retained,
                correctedPriorErrors=fixed, resolvedStates=resolved, deferred=sum(deferred.values()), deferredStates=deferred,
                grammarControls=dict(contexts=len(grammar), nativeChecks=len(grammar), parserChecks=2*len(grammar),
                                     errors=grammar))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--local-bin", type=Path)
    source.add_argument("--dsn", help="PostgreSQL 16.15 test database with an empty public schema")
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args.binary, args.local_bin, Path(tmp), args.prior_binary, args.jobs, args.dsn)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["typedContexts"], "typed window stress probes,", report["decided"], "decisions,",
          report["deferred"], "deferred,", report["grammarControls"]["contexts"], "grammar rejections")
