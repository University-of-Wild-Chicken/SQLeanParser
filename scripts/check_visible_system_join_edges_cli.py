#!/usr/bin/env python3
"""Compare visible routines in nested and outer joins on PostgreSQL 16.15.

Both schemas contain a measurements table with non-null input fields. The
fixtures include matching and unmatched rows, so every nullable projected
input has a NULL witness in addition to the rewrite tree's nulling relation.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import audit_visible_system_joins as survey
import check_visible_system_applications_cli as matrix
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PROFILE
from check_visible_system_application_population import key

PRIOR = "41d62d4db97c8418b1dca03f9eb137b359b01bc6c604240190cbb92b7b777c43"
SOURCES = "ecf816f79ab49e252baf737107bff302512cb84cb555f5d41640547db79e7c9e"
SYNTAX = "cd4bec0f8e7423203c4be678480f60e8267b5f44f0c455992202057e308b4bfe"
BEFORE = "b6d9ac00841a57f50824f3c4162a93e5611b0045381cbec3a16d1840531403bb"
NATIVE = "f43334b042fe49743a596bcefdedaaa605c3aba5ca3331e46901cff5aedb7e75"
BINDINGS = "b55e64935ce3a14637bcfc0cf73b2e0a9b377650c9b6ad112ecbe26a36f6ce93"
VIEWS = "3a8e3f7bb78680f0756006254323ab5b187fc866edb51c1c897b636b05b56ed3"
REASONS = {"whole_row_function": 672, "system_column": 48}
STATES = {"00000": 552, "42883": 72, "42804": 48, "42P01": 24, "42703": 24}
ERRORS = {"missingFirst": "42883", "wrongFirst": "42804", "missingTarget": "42883",
          "badTarget": "42P01", "earlierMissing": "42883", "earlierType": "42804", "usingHidden": "42703"}


def programs(attr):
    left = "public.measurements AS a"
    right = "archive.measurements AS b"
    third = "public.measurements AS c"
    f, g, h = [f"sys_score({name}.{attr})" for name in "abc"]
    bare = f"sys_score({attr})"
    missing = f"missing(b.{attr})"
    ghost = f"sys_score(ghost.{attr})"
    inner = f"{left} JOIN {right} ON a.i = b.i"
    outer = f"{left} LEFT JOIN {right} ON a.i = b.i"
    equal = f"{left} JOIN {right} USING (i)"
    named = equal + " AS k"
    first = f"{left} JOIN {right}"
    fields = "a.i AS x, b.i AS y, a.flag AS ax, b.flag AS byflag, "
    for label, target, source in (
        ("inner", fields + f, inner),
        ("left", fields + g, outer),
        ("right", fields + f, f"{left} RIGHT JOIN {right} ON a.i=b.i"),
        ("full", fields + g, f"{left} FULL JOIN {right} USING (i)"),
        ("leftUsing", fields + f, f"{left} LEFT JOIN {right} USING (i)"),
        ("fullUsing", "i AS x, " + f, f"{left} FULL JOIN {right} USING (i)"),
        ("self", fields + g, f"{left} LEFT JOIN public.measurements AS b ON a.i=b.i+1"),
        ("nullRead", "b.i AS x, " + f, f"{outer} WHERE {g}"),
        ("natural", fields + g, f"{left} NATURAL LEFT JOIN {right}"),
        ("not", f"NOT (NOT {g})", outer),
        ("coalesce", f"coalesce({f}, public.{g}, false)", outer),
        ("pred", f"coalesce({g}, true)", f"{first} ON NOT (NOT {f})"),
        ("compound", g, f"{first} ON {f} AND b.flag WHERE coalesce(public.{g}, false) ORDER BY a.i"),
        ("missingFirst", ghost, f"{first} ON {missing}"),
        ("wrongFirst", ghost, f"{first} ON ({f})::integer"),
        ("missingTarget", missing, f"{first} ON {f}"),
        ("badTarget", ghost, f"{first} ON {f}"),
        ("rightNest", g, f"{left} JOIN ({right} JOIN {third} ON {h}) ON {g}"),
        ("later", h, f"{inner} JOIN {third} ON {f}"),
        # Only the direct table contributes bare system attributes to
        # the outer ON. The nested join contributes ordinary columns.
        ("bareLeft", g, f"{left} JOIN ({right} JOIN {third} ON b.i=c.i) ON {bare}"),
        ("bareRight", g, f"{inner} JOIN {third} ON {bare}"),
        ("nullOn", "b.i AS x, c.i AS y, " + g, f"{outer} LEFT JOIN {third} ON {g} AND b.i=c.i"),
        ("nullOn2", f"coalesce({h}, {g})", f"{outer} LEFT JOIN {third} ON coalesce(public.{g}, false)"),
        ("nullBoth", fields + h, f"{outer} RIGHT JOIN {third} ON {g} AND a.i=c.i+1"),
        ("earlierMissing", h, f"{first} ON {missing} JOIN {third} ON {ghost}"),
        ("earlierType", h, f"{first} ON ({g})::integer JOIN {third} ON {ghost}"),
        ("usingAlias", "k.i AS x, " + f, named),
        ("usingHidden", f"sys_score(k.{attr})", named),
        ("usingOn", f, f"{named} JOIN {third} ON {g} AND k.i=c.i"),
        ("usingOuter", "k.i AS x, b.i AS y, " + g, f"{left} LEFT JOIN {right} USING (i) AS k"),
    ):
        yield label, f"SELECT {target} AS v FROM {source}"


def tables(table):
    columns = [dict(c, nullable=False) if c["name"] in ("i", "flag") else c for c in table["columns"]]
    primary = dict(table, columns=columns)
    return [primary, dict(primary, schema="archive", exposeUnqualified=False)]


def batches(table):
    items = [(attr, label, sql) for attr in calls.TYPES for label, sql in programs(attr)]
    for sig in ("anyelement", "anycompatible"):
        for path in matrix.survey.PATHS:
            registry = dict(searchPath=path, definitions=matrix.definitions(sig))
            yield sig, dict(tables=tables(table), routineRegistry=registry), items


def inventory(table):
    for _, ctx, items in batches(table):
        for _, _, q in items:
            yield ctx, q


def setup(db):
    db.execute("CREATE SCHEMA archive")
    for ns in ("public", "archive"):
        db.execute(f"CREATE TABLE {ns}.measurements(i integer NOT NULL, flag boolean NOT NULL, label text, n smallint)")
    db.execute("INSERT INTO public.measurements VALUES (1,true,'x',1), (2,false,'y',2)")
    db.execute("INSERT INTO archive.measurements VALUES (2,false,'y',2), (3,true,'z',3)")
    return calls.table_snapshot(db)


def install(db, sig, ctx):
    registry = ctx["routineRegistry"]
    apps = matrix.install(db, sig, registry["definitions"])
    path = registry["searchPath"]
    db.execute("SET LOCAL search_path TO " + ", ".join(path))
    effective, = db.execute("SELECT current_schemas(true)").fetchone()
    require(effective == (path if "pg_catalog" in path else ["pg_catalog"] + path), effective)
    relations = {}
    for table in ctx["tables"]:
        ns = table["schema"]
        oid, visible = db.execute("""
            SELECT c.oid, pg_catalog.pg_table_is_visible(c.oid)
              FROM pg_catalog.pg_class c JOIN pg_catalog.pg_namespace n ON n.oid=c.relnamespace
             WHERE c.relkind='r' AND n.nspname=%s AND c.relname='measurements'""", (ns,)).fetchone()
        columns = db.execute("""
            SELECT attname, pg_catalog.format_type(atttypid, atttypmod), NOT attnotnull, attcollation
              FROM pg_catalog.pg_attribute WHERE attrelid=%s AND attnum>0 AND NOT attisdropped
             ORDER BY attnum""", (oid,)).fetchall()
        require(visible == table["exposeUnqualified"] and columns ==
                [(c["name"], c["type"], c["nullable"], 100 if c["type"] == "text" else 0) for c in table["columns"]],
                (table, columns))
        relations[ns] = oid
    require(len(set(relations.values())) == 2, "expected distinct tables")
    return apps["sys_score"], relations


def witnesses(db, sig, path, oid):
    # Check overloads in isolation even for cases that cannot form a view.
    results = {}
    for attr in calls.TYPES:
        for name, schema in (("sys_score", None), ("sys_score", "public"), ("missing", None)):
            call = name if not schema else schema + "." + name
            sql = f"SELECT {call}(b.{attr}) AS v FROM archive.measurements AS b"
            result = calls.observe(db, sql)
            require(result == (("42883", []) if name == "missing" else ("00000", [("v", 16)])), (sql, result))
            if name != "missing":
                fact = dict(kind="scalar", oid=oid, argument=matrix.ATTR_TYPES[calls.TYPES[attr]], result=16, many=False)
                calls.probe(db, sql, attr, fact)
            results[attr, name, schema] = matrix.binding(sig, path, name, attr, schema, result)
    return results


# ON predicates are analyzed from the innermost join outwards, followed by
# targets and WHERE. Uppercase aliases mark calls qualified with public.
ALIASES = {
    "inner": "a", "left": "b", "right": "a", "full": "b", "leftUsing": "a", "fullUsing": "a",
    "self": "b", "nullRead": "ab", "natural": "b", "not": "b", "coalesce": "aB", "pred": "ab",
    "compound": "abB", "wrongFirst": "a", "missingTarget": "a", "badTarget": "a", "rightNest": "cbb",
    "bareLeft": "ab", "bareRight": "cb", "later": "ac", "nullOn": "bb", "nullOn2": "Bcb", "nullBoth": "bc", "earlierType": "b",
    "usingAlias": "a", "usingOn": "ba", "usingOuter": "b",
}


def trace(bindings, attr, label):
    expected = dict(visibleRoutines=[])
    for alias in ALIASES.get(label, ""):
        ns = "public" if alias.isupper() else None
        item, = bindings[attr, "sys_score", ns]["visibleSystemCalls"]
        expected.setdefault("visibleSystemCalls", []).append(dict(item, relationAlias=alias.lower()))
    if label in ("missingFirst", "missingTarget", "earlierMissing"):
        expected["visibleMissing"] = dict(bindings[attr, "missing", None]["visibleMissing"], relationAlias="b")
    return expected


MATCH = (2, 2, False, False, True)
LEFT = (1, None, True, None, True)
RIGHT = (None, 3, None, True, True)
EXPECTED = {
    "inner": [MATCH], "left": [LEFT, MATCH], "right": [RIGHT, MATCH], "full": [LEFT, RIGHT, MATCH],
    "leftUsing": [LEFT, MATCH], "fullUsing": [(1, True), (2, True), (3, True)],
    "self": [LEFT, (2, 1, False, True, True)], "nullRead": [(None, True), (2, True)],
    "natural": [LEFT, MATCH], "nullOn": [(None, None, True), (2, 2, True)],
    "nullBoth": [MATCH, (None, None, None, None, True)], "usingAlias": [(2, True)],
    "usingOuter": [(1, None, True), (2, 2, True)],
}
MULTIPLICITY = {"not": 2, "coalesce": 2, "pred": 4, "compound": 2, "rightNest": 8,
                "bareLeft": 2, "bareRight": 2, "later": 2, "nullOn2": 4, "usingOn": 1}
JOINS = {
    "left": [1], "right": [3], "full": [2], "leftUsing": [1], "fullUsing": [2], "self": [1],
    "nullRead": [1], "natural": [1], "not": [1], "coalesce": [1], "rightNest": [0, 0], "later": [0, 0],
    "bareLeft": [0, 0], "bareRight": [0, 0],
    "nullOn": [1, 1], "nullOn2": [1, 1], "nullBoth": [3, 1], "usingOn": [0, 0], "usingOuter": [1],
}


def view(db, oid, relations, attr, label, sql, fields):
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + sql)
        tree, = db.execute("""
            SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
        cols = db.execute("""
            SELECT attname, atttypid, attcollation FROM pg_catalog.pg_attribute
             WHERE attrelid='pg_temp.observed'::regclass AND attnum>0 ORDER BY attnum""").fetchall()
        rows = db.execute("SELECT * FROM observed").fetchall()
    require(cols == [(n, t, 0) for n, t in fields], (sql, cols))
    expected = EXPECTED[label] if label in EXPECTED else [(True,)] * MULTIPLICITY[label]
    require(Counter(rows) == Counter(expected), (sql, rows, expected))
    body = tree.partition(" :jointree ")[2].partition(" :limitOffset")[0]
    joins = [int(n) for n in re.findall(r"{JOINEXPR :jointype (\d+)", body)]
    require(joins == JOINS.get(label, [0]), (sql, joins))
    names = ["a", "b", "c"] if len(joins) == 2 else ["a", "b"]
    aliases = re.findall(r":alias {ALIAS :aliasname (\w+)", tree)
    relids = [int(n) for n in re.findall(r":rtekind 0 :relid (\d+)", tree)]
    require(aliases == names and relids == [relations["archive" if a == "b" and label != "self" else "public"]
                                             for a in names], (sql, aliases, relids))
    using_alias = ':join_using_alias {ALIAS :aliasname k :colnames ("i")}' in body
    require(using_alias == (label in ("usingAlias", "usingOn", "usingOuter")), (sql, using_alias))
    # The stored jointree puts WHERE before the target list. Relation 3
    # is the first join RTE, and relation 5 is the second join RTE.
    order = "ba" if label == "nullRead" else ALIASES[label].lower()
    varno = {"a": 1, "b": 2, "c": 3 if label in ("rightNest", "bareLeft") else 4}
    nullable = {1: "b", 2: "ab", 3: "a", 0: ""}[joins[-1]]
    nulling = dict.fromkeys(nullable, " 3")
    if label == "nullOn2":
        nulling["c"] = " 5"
    variables = [(int(v), int(n), int(t), extra) for v, n, t, extra in re.findall(
        r":varno (\d+) :varattno (-\d+) :vartype (\d+) [^{}]*?:varnullingrels \(b(.*?)\)", body)]
    required = [(varno[a], calls.SYSTEM[attr], matrix.ATTR_TYPES[calls.TYPES[attr]], nulling.get(a, "")) for a in order]
    funcs = [int(n) for n in re.findall(r":funcid (\d+) :funcresulttype 16 :funcretset false", body)]
    require(variables == required and funcs == [oid] * len(order), (sql, variables, required, funcs))
    return aliases, joins, using_alias, variables, cols, sorted(rows, key=repr)


def verify(row, label, native, expected):
    sql, report = row["source"], row["static"]
    state, fields = native
    evidence = {k: v for k, v in report.items() if k.startswith("visible")}
    require(state == ERRORS.get(label, "00000") and report["profile"] == PROFILE
            and report["assurance"] == "declarative" and report.get("externalConditions")
            and evidence == expected, (sql, native, expected, report))
    if state == "00000":
        types = {16: "bool", 23: "int32"}
        # i and flag are NOT NULL in both tables. Each projected nullable
        # input is witnessed by an unmatched fixture row. Scalar functions
        # remain nullable unless COALESCE has a non-null fallback.
        columns = []
        for i, (name, t) in enumerate(fields):
            nullable = (label not in ("coalesce", "pred") if name == "v"
                        else any(values[i] is None for values in EXPECTED[label]))
            columns.append(dict(name=name, type=types[t], nullable=nullable))
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation"
                and report["typePrecision"] == "exact" and report["catalogUnchanged"]
                and report["outputColumns"] == columns and report["outputCollations"] == [None] * len(columns)
                and "diagnostic" not in report, (sql, columns, report))
    else:
        require(report["status"] == "invalid" and report["evidence"] == "none"
                and report["diagnostic"]["code"] == "postgresql." + state
                and not {"outputColumns", "outputCollations"}.intersection(report), (sql, native, report))


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    native, syntax, before, bindings, views, checks = [], [], [], [], [], []
    with calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        table = setup(db)
        cases = list(batches(table))
        for i, (sig, ctx, items) in enumerate(cases):
            with db.transaction(force_rollback=True):
                oid, relations = install(db, sig, ctx)
                refs = witnesses(db, sig, ctx["routineRegistry"]["searchPath"], oid)
                path = tmp / f"catalog-{i}.json"
                queries = [sql for _, _, sql in items]
                rows = calls.replay(binary, path, ctx, queries)
                old = calls.replay(prior, path, ctx, queries) if prior else None
                for j, ((attr, label, sql), row) in enumerate(zip(items, rows, strict=True)):
                    if prior:
                        require(all(row[k] == old[j][k] for k in ("ast", "canonical")), ("changed syntax", sql))
                        before.append(old[j]["static"])
                    result = calls.observe(db, sql)
                    require(result == calls.observe(db, row["canonical"]), ("native round trip", sql))
                    expected = trace(refs, attr, label)
                    verify(row, label, result, expected)
                    if result[0] == "00000":
                        left, right = [view(db, oid, relations, attr, label, form, result[1])
                                       for form in (sql, row["canonical"])]
                        require(left == right, ("changed join bindings", sql))
                        views.append(left)
                    native.append(result)
                    syntax.append((row["ast"], row["canonical"]))
                    bindings.append(expected)
                    checks.append((path, row))
    if prior:
        require(fingerprint(before) == BEFORE and all(r["status"] == "unsupported" for r in before)
                and Counter(r["diagnostic"]["code"] for r in before) == REASONS, "predecessor changed")
    ids = {key(ctx, q) for ctx, q in inventory(table)}
    size, states = len(ids), Counter(s for s, _ in native)
    require(not ids & {key(ctx, q) for ctx, q in survey.inventory(table)}, "overlapping join inventories")
    require(size == len(checks) == 720 and states == STATES and fingerprint(cases) == SOURCES
            and fingerprint(native) == NATIVE and fingerprint(syntax) == SYNTAX, "join edge inventory changed")
    require(len(views) == states["00000"] and fingerprint(views) == VIEWS and fingerprint(bindings) == BINDINGS,
            "join binding or row witnesses changed")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda pair: matrix.tiers(binary, *pair), checks):
            pass
    require(start == digest(binary) and pg == digest(bins / "postgres")
            and (not prior or digest(prior) == PRIOR), "changed executable")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), surveyDriverSha256=digest(Path(survey.__file__)),
                matrixDriverSha256=digest(Path(matrix.__file__)), sharedDriverSha256=digest(Path(calls.__file__)),
                contexts=size, contextsSha256=fingerprint(sorted(ids)), priorReasons=REASONS,
                distinctSources=len({r["source"] for _, r in checks}), sourcesSha256=SOURCES, syntaxSha256=SYNTAX,
                nativeSha256=NATIVE, priorReportsSha256=BEFORE, bindingsSha256=BINDINGS, viewsSha256=VIEWS,
                reportsSha256=fingerprint([r["static"] for _, r in checks]), nativeStates=states, resolvedStates=states,
                deferred=0, typedChecks=2*size, nativeChecks=2*size, assuranceChecks=4*size,
                viewChecks=2*len(views), rowChecks=2*len(views), innerCallChecks=len(cases)*len(calls.TYPES)*3)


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
    print(result["contexts"], "join edge contexts", result["resolvedStates"])
