#!/usr/bin/env python3
"""Compare GROUP BY identity, alias precedence and first errors with PostgreSQL.

Both schemas supply the same signature returning boolean. A change in
search path can therefore change grouping legality without changing any
column type. Inspect the selected routine in a stored view to identify it.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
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
SOURCES = "27e2ba94b2fe5747d8dd943c49f94e9da7e6df95eae1ffc24305f76a2293881d"
NATIVE = "1a5e7955cc24244422fdc29d38bf29bb6c8100206119a0301bf9b68a69c09674"
BEFORE = "2e131f75e50fe4bb53436c7c99d7f448763a0ee1bdd13a13351294b3d32bd1ce"
SYNTAX = "2f2e94675d5f86b015710d3b93206516a37411fba4060125472bcb368f002de7"
REASONS = {"group_by": 780}
SIGNATURES = (
    ("xid", "xmin", "xmax"),
    ("cid", "cmin", "cmax"),
    ("xid, integer DEFAULT 1", "xmax", "xmin"),
    ("anyelement", "cmax", "cmin"),
    ("anycompatible", "xmin", "xmax"),
)
PATHS = (["public", "r2"], ["r2", "public", "pg_catalog"])


def programs(attr, other):
    raw = "m." + attr
    unqualified = f"sys_score({attr})"
    f = f"sys_score({raw})"
    q = "public." + unqualified
    r = "r2." + unqualified
    g = f"sys_score(m.{other})"
    a = f"public.abs({raw})"
    count = f"count({raw})"
    missing = f"missing({raw})"
    k = f"{f} AS k"
    # A tuple gives targets, grouping, HAVING, ORDER BY and WHERE.
    for kind, items in (
        ("aliases", [
            (f"{f} AS i", "i"),
            (f"{f} AS flag", "flag"),
            (f"{f} AS {attr}", attr),
            (f"{f} AS {other}", other),
            (f"{f} AS i", f, "", "i"),
            (f"{f} AS i", f, "", "m.i"),
            (k, f, "k"),
            (f"{f} AS flag", f, "flag"),
            (k, f, "", "k"),
            (k, f, "", "1"),
            (k, f, "", "2"),
            (k, "0"),
            (k, "1,2"),
            (k, "2,1"),
            (k, f"1,{q}"),
            (k, f"k,{unqualified}"),
            (f"{k}, {count} AS n", "2"),
            (f"{k}, {count} AS n", "n"),
            (f"{k}, {count} AS j", "j"),
        ]),
        ("identity", [
            (k, unqualified),
            (k, q, unqualified),
            (k, r, unqualified),
            (k, g),
            (k, "m." + other),
            (k, a),
            (k, f, "", a),
            (k, f, a),
            (k, f, "", g),
            (k, f, g),
            (k, f, raw),
            (k, f, q),
            (k, f, r),
            (k, f, "", q),
            (k, f, "", r),
            (k, raw, a),
            (k, raw, "", a),
            (k, f, "", "", a),
            (k, f, "", "", g),
            (k, f"NOT {f}"),
            (k, f"{f}::text"),
            (f"{f}::text AS k", f"{q}::text"),
            (f"{f}::text AS k", unqualified),
            (f"NOT {f} AS k", f"NOT {q}"),
            (f"NOT {f} AS k", f"NOT {a}"),
        ]),
        ("duplicates", [
            (f"{k}, {f} AS k", "k"),
            (f"{k}, {q} AS k", "k"),
            (f"{k}, {r} AS k", "k"),
            (f"{k}, {a} AS k", "k"),
            (f"{k}, {g} AS k", "k"),
            (f"{f} AS i, {g} AS i", "i"),
            (f"{k}, {unqualified} AS k", "1", "", "k"),
            (f"{k}, {g} AS k", "1", "", "k"),
            (f"{k}, {a} AS k", raw, "", "k"),
            (f"{k}, {q} AS k", raw, "", "k"),
            (f"{k}, {r} AS k", raw, "", "k"),
        ]),
        ("precedence", [
            (k, "2", "no_field"),
            (k, "2", "", "no_field"),
            (k, "2", missing),
            (k, "2", raw),
            (k, missing, "no_field"),
            (k, missing, "", "no_field"),
            (k, count, "no_field"),
            (k, count, "", "no_field"),
            (k, "no_field", missing),
            (k, "no_field", "", missing),
            (k, f, missing, "no_field"),
            (k, f, "no_field", missing),
            (k, f, "m.i", missing),
            (k, f, g, missing),
            (k, f, "no_field", "2"),
            (k, f, missing, "2"),
            (k, f, "no_field", "", missing),
            (k, f, missing, "", "no_field"),
            (k, f, missing, "", count),
            (k, f, "no_field", "", "m.i"),
            (f"{missing} AS k", f, "no_field"),
            (f"{k}, {g} AS k", "2", "no_field", "k"),
            (f"{k}, {g} AS k", "no_field", "", "k"),
        ]),
    ):
        for target, grouping, *optional in items:
            having, ordering, where = optional + [""] * (3 - len(optional))
            sql = f"SELECT {target} FROM public.measurements AS m"
            if where:
                sql += " WHERE " + where
            sql += " GROUP BY " + grouping
            if having:
                sql += " HAVING " + having
            if ordering:
                sql += " ORDER BY " + ordering
            yield kind, sql


def batches(table):
    for signature, attr, other in SIGNATURES:
        defs = [f"CREATE FUNCTION {name}({signature}) RETURNS boolean LANGUAGE SQL AS $$ SELECT true $$"
                for name in ("public.sys_score", "r2.sys_score", "public.abs")]
        for search in PATHS:
            context = dict(tables=[table], routineRegistry=dict(searchPath=search, definitions=defs))
            yield signature, context, list(programs(attr, other))


def inventory(table):
    for _, context, items in batches(table):
        for _, sql in items:
            yield context, sql


CALL = re.compile(r"(?:(public|r2)\.)?(sys_score|abs|count|missing)\((?:m\.)?([a-z]+)\)")


def bindings(db, signature, registry, items):
    for ddl in registry["definitions"]:
        db.execute(ddl)
    path = registry["searchPath"]
    db.execute("SET LOCAL search_path TO " + ", ".join(path))
    effective, = db.execute("SELECT current_schemas(true)").fetchone()
    require(effective == (path if "pg_catalog" in path else ["pg_catalog"] + path), effective)
    apps = {}
    for ns, name, oid, inputs, defaults, result in db.execute("""
            SELECT n.nspname, p.proname, p.oid, p.proargtypes::oid[], p.pronargdefaults, p.prorettype
              FROM pg_catalog.pg_proc p JOIN pg_catalog.pg_namespace n ON n.oid=p.pronamespace
             WHERE n.nspname IN ('public','r2')"""):
        require(result == 16 and inputs == matrix.DECLARED[signature] and defaults == len(inputs)-1, signature)
        apps[ns, name] = oid
    require(set(apps) == {("public", "abs"), ("public", "sys_score"), ("r2", "sys_score")}, apps)
    results = {}
    for fragment in sorted({m[0] for _, sql in items for m in CALL.finditer(sql)}):
        schema, name, attr = CALL.fullmatch(fragment).groups()
        query = f"SELECT {fragment} AS v FROM public.measurements AS m"
        observed = calls.observe(db, query)
        evidence = matrix.binding(signature, path, name, attr, schema, observed)
        if name == "missing":
            require(observed == ("42883", []), (query, observed))
        else:
            entry, = evidence["visibleSystemCalls"]
            argument = matrix.ATTR_TYPES[calls.TYPES[attr]]
            if name == "count":
                fact = matrix.stock()[name, argument]
                entry["kind"] = "aggregate"
            else:
                ns = schema or path[0]
                entry["schema"] = ns
                fact = dict(oid=apps[ns, name], argument=argument, result=16, many=False, kind="scalar")
            require(observed == ("00000", [("v", fact["result"])]), (query, observed))
            calls.probe(db, query, attr, fact)
        results[fragment] = evidence
    return results


def trace(sql, state, witnesses):
    # The generated templates contain no subqueries. Check each binding
    # through the first analysis failure, including repeated occurrences.
    target, _, tail = sql.partition(" FROM public.measurements AS m")
    before, _, rest = tail.partition(" GROUP BY ")
    where = before.removeprefix(" WHERE ")
    grouped, _, order = rest.partition(" ORDER BY ")
    group, _, having = grouped.partition(" HAVING ")
    expected, seen = dict(visibleRoutines=[]), []
    for site, clause in (("target", target), ("where", where), ("having", having), ("order", order), ("group", group)):
        for match in CALL.finditer(clause):
            evidence = witnesses[match[0]]
            if "visibleMissing" in evidence:
                require(state == "42883", (sql, state))
                return dict(expected, **evidence)
            seen.extend(evidence["visibleSystemCalls"])
            expected["visibleSystemCalls"] = seen
        if clause in ("no_field", "m.i") and site in ("where", "having"):
            break
        if site == "where" and clause.startswith("count("):
            break
        if site == "having" and (clause == "k" or clause.startswith("m.")):
            break
        if site == "order" and clause and state in ("42703", "42702", "42P10"):
            break
    return expected


def verify(row, native, witnesses):
    sql, report = row["source"], row["static"]
    state, fields = native
    require(report.get("profile") == PROFILE and report["assurance"] == "declarative"
            and report["externalConditions"], (sql, report))
    actual = {k: v for k, v in report.items() if k.startswith("visible")}
    expected = trace(sql, state, witnesses)
    require(actual == expected, (sql, actual, expected))
    if state == "00000":
        columns = [dict(name=n, type={16: "bool", 25: "text"}[t], nullable=True) for n, t in fields]
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation"
                and report["catalogUnchanged"] and report["typePrecision"] == "exact" and "diagnostic" not in report
                and report["outputColumns"] == columns and report["outputCollations"] ==
                ["default" if t == 25 else None for _, t in fields], (sql, native, report))
    else:
        require(report["status"] == "invalid" and report["evidence"] == "none"
                and report["diagnostic"]["code"] == "postgresql." + state
                and not {"outputColumns", "outputCollations"}.intersection(report), (sql, native, report))
    return actual


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    before, checks, observations, traces = [], [], [], []
    kinds = {}
    with calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        db.execute("CREATE SCHEMA r2")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        table = calls.table_snapshot(db)
        groups = list(batches(table))
        identities = {key(c, q) for c, q in inventory(table)}
        require(fingerprint(groups) == SOURCES and len(identities) == 780, "changed grouping edge inputs")
        probes = 0
        for i, (sig, ctx, items) in enumerate(groups):
            with db.transaction(force_rollback=True):
                witnesses = bindings(db, sig, ctx["routineRegistry"], items)
                probes += sum("visibleSystemCalls" in w for w in witnesses.values())
                path = tmp / f"schema-{i}.json"
                sqls = [sql for _, sql in items]
                rows = calls.replay(binary, path, ctx, sqls)
                if prior:
                    for r, p in zip(rows, calls.replay(prior, path, ctx, sqls), strict=True):
                        require(all(r[k] == p[k] for k in ("ast", "canonical")), ("syntax changed", r["source"]))
                        before.append(p["static"])
                for (kind, sql), row in zip(items, rows, strict=True):
                    observed = calls.observe(db, sql)
                    require(calls.observe(db, row["canonical"]) == observed, ("native round trip", sql))
                    traces.append(verify(row, observed, witnesses))
                    observations.append(observed)
                    checks.append((path, row))
                    kinds.setdefault(kind, Counter())[observed[0]] += 1
    total = len(checks)
    require(total == len(identities) and fingerprint(observations) == NATIVE
            and fingerprint([(r["ast"], r["canonical"]) for _, r in checks]) == SYNTAX, "changed grouping observations")
    if prior:
        require(fingerprint(before) == BEFORE and all(r["status"] == "unsupported" for r in before)
                and Counter(r["diagnostic"]["code"] for r in before) == REASONS, "changed prior grouping reports")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda pair: matrix.tiers(binary, *pair), checks):
            pass
    require(digest(binary) == start and digest(bins / "postgres") == pg
            and (not prior or digest(prior) == PRIOR), "changed executable")
    states = Counter(state for state, _ in observations)
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), matrixDriverSha256=digest(Path(matrix.__file__)),
                sharedDriverSha256=digest(Path(calls.__file__)), contexts=total, contextsSha256=fingerprint(sorted(identities)),
                distinctSources=len({r["source"] for _, r in checks}), priorReasons=REASONS, sourcesSha256=SOURCES,
                syntaxSha256=SYNTAX, nativeSha256=NATIVE, priorReportsSha256=BEFORE, bindingsSha256=fingerprint(traces),
                reportsSha256=fingerprint([r["static"] for _, r in checks]), nativeStates=states, resolvedStates=states,
                deferred=0, groups=kinds, storedCallProbes=probes, typedChecks=2*total, nativeChecks=2*total,
                assuranceChecks=4*total)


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
    print(report["contexts"], "grouping alias, identity and precedence cases", report["resolvedStates"])
