#!/usr/bin/env python3
"""Check mixed raw system attributes and visible calls across joins.

PostgreSQL's physical values vary between transactions. Check them against
the corresponding base rows live and pin only the stable binding evidence.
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
import check_visible_system_join_edges_cli as edges
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PROFILE
from check_visible_system_application_population import key

PRIOR = "41d62d4db97c8418b1dca03f9eb137b359b01bc6c604240190cbb92b7b777c43"
SOURCES = "b2b49e68934e30d06fb20fb9a3baa1dae9b89604eb7bf3ac36323fe5da17fd55"
SYNTAX = "57e7bbeabe65ea926b3236c301abb8f82bd2862ea2bca9f9081004e5ac7d1b2d"
BEFORE = "c4e4070d65e421563a41dc03d09347fdeae83d7372e49d5ce00eb331960473a2"
NATIVE = "d3f6926a198105f5151b953abf676796c40e10b1578f53dd6b49c93ba7706cb6"
BINDINGS = "a3389ef5533cadee539eef81096dce6c998ca507dea4b4f858e9486c6a126606"
VIEWS = "1d5af90b55770c194b728d7ec3bd3565e332b1b2e3f9013255204caa370f3fb8"
REASONS = {"whole_row_function": 384}
STATES = {"00000": 384}
SCHEMAS = {"a": "public", "b": "archive"}
JOINS = {"inner": 0, "left": 1, "full": 2, "right": 3}
NULLABLE = {"inner": "", "left": "b", "right": "a", "full": "ab"}
MATCHES = {
    "inner": [(2, 2)], "left": [(1, None), (2, 2)], "right": [(2, 2), (None, 3)],
    "full": [(1, None), (2, 2), (None, 3)],
}
MODES = {"inner": "JOIN", "left": "LEFT JOIN", "right": "RIGHT JOIN", "full": "FULL JOIN"}


def other(attr):
    attrs = list(calls.TYPES)
    return attrs[(attrs.index(attr) + 2) % len(attrs)]


def programs(attr):
    alt = other(attr)
    for mode, spelling in MODES.items():
        source = f"public.measurements AS a {spelling} archive.measurements AS b"
        first = f"sys_score(a.{attr})"
        second = f"sys_score(b.{alt})"
        for variant, fields, clause in (
            ("plain", f"a.{attr} AS x, b.{attr} AS y, sys_score(b.{attr}) AS v", "USING (i)"),
            ("mixed", f"a.{attr} AS x, b.{alt} AS y, public.{first} AS v", "ON a.i=b.i"),
            ("swapped", f"b.{alt} AS x, NOT {second} AS v, a.{attr} AS y", "USING (i)"),
            ("predicate", f"a.{alt} AS x, b.{attr} AS y, coalesce({first}, false) AS v",
             f"ON a.i=b.i AND {second}"),
        ):
            yield mode, variant, f"SELECT {fields} FROM {source} {clause}"


def batches(table):
    items = [(attr, mode, variant, sql) for attr in calls.TYPES for mode, variant, sql in programs(attr)]
    for sig, ctx, _ in edges.batches(table):
        yield sig, ctx, items


def inventory(table):
    for _, ctx, items in batches(table):
        for _, _, _, sql in items:
            yield ctx, sql


def oid(attr):
    return matrix.ATTR_TYPES[calls.TYPES[attr]]


def base_values(db, relations):
    values = {}
    for alias, schema in SCHEMAS.items():
        rel = relations[schema]
        columns = db.execute("""
            SELECT attname, attnum, atttypid, attnotnull, attcollation
              FROM pg_catalog.pg_attribute WHERE attrelid=%s AND attnum<0""", (rel,)).fetchall()
        require(set(columns) == {(a, calls.SYSTEM[a], oid(a), True, 0) for a in calls.TYPES}, columns)
        for row in db.execute(f"SELECT i, {', '.join(calls.TYPES)} FROM {schema}.measurements"):
            require(row[-1] == rel and None not in row, (schema, row))
            values[alias, row[0]] = dict(zip(calls.TYPES, row[1:], strict=True))
    require(set(values) == {("a", 1), ("a", 2), ("b", 2), ("b", 3)}, "unexpected input rows")
    return values


def witnesses(db, sig, path, app):
    found = {}
    for attr in calls.TYPES:
        for ns in (None, "public"):
            name = "public.sys_score" if ns else "sys_score"
            sql = f"SELECT {name}(a.{attr}) AS v FROM public.measurements AS a"
            result = calls.observe(db, sql)
            require(result == ("00000", [("v", 16)]), (sql, result))
            fact = dict(kind="scalar", oid=app, argument=oid(attr), result=16, many=False)
            calls.probe(db, sql, attr, fact)
            item, = matrix.binding(sig, path, "sys_score", attr, ns, result)["visibleSystemCalls"]
            found[attr, ns] = item
    return found


def targets(attr, variant):
    """Each target has one physical input. Only v applies the function."""
    alt = other(attr)
    return {
        "plain": [("x", "a", attr), ("y", "b", attr), ("v", "b", attr)],
        "mixed": [("x", "a", attr), ("y", "b", alt), ("v", "a", attr)],
        "swapped": [("x", "b", alt), ("v", "b", alt), ("y", "a", attr)],
        "predicate": [("x", "a", alt), ("y", "b", attr), ("v", "a", attr)],
    }[variant]


def expected(refs, attr, variant, mode):
    columns, physical, bindings = [], [], []
    if variant == "predicate":
        bindings.append(dict(refs[other(attr), None], relationAlias="b"))
    for i, (name, alias, field) in enumerate(targets(attr, variant), 1):
        if name == "v":
            ns = "public" if variant == "mixed" else None
            bindings.append(dict(refs[field, ns], relationAlias=alias))
            columns.append(dict(name=name, type="bool", nullable=variant != "predicate"))
        else:
            physical.append(dict(position=i, schema=SCHEMAS[alias], table="measurements",
                                 name=field, typeOid=oid(field)))
            columns.append(dict(name=name, type=calls.TYPES[field], nullable=alias in NULLABLE[mode]))
    return dict(visibleRoutines=[], visibleSystemCalls=bindings, systemAttributes=physical, outputColumns=columns)


def view(db, sql, attr, variant, mode, fields, relations, app, values):
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + sql)
        tree, = db.execute("""
            SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
        cols = db.execute("""
            SELECT attname, atttypid, attcollation FROM pg_catalog.pg_attribute
             WHERE attrelid='pg_temp.observed'::regclass AND attnum>0 ORDER BY attnum""").fetchall()
        rows = db.execute("SELECT * FROM observed").fetchall()
    slots = targets(attr, variant)
    require(fields == [(n, 16 if n == "v" else oid(a)) for n, _, a in slots]
            and cols == [(n, t, 0) for n, t in fields], (sql, cols))
    aliases = re.findall(r":alias {ALIAS :aliasname (\w+)", tree)
    relids = [int(n) for n in re.findall(r":rtekind 0 :relid (\d+)", tree)]
    require(aliases == ["a", "b"] and relids == [relations[SCHEMAS[a]] for a in aliases], (sql, aliases, relids))
    body = tree.partition(" :jointree ")[2].partition(" :limitOffset")[0]
    joins = [int(n) for n in re.findall(r"{JOINEXPR :jointype (\d+)", body)]
    using = ':usingClause ("i")' in body
    require(joins == [JOINS[mode]] and using == (variant in ("plain", "swapped")), (sql, joins, using))
    # ON reads b before this join can null-extend it. Projected variables
    # have the nulling bit for join relation 3 on precisely the outer sides.
    variables = [(int(v), int(n), int(t), extra) for v, n, t, extra in re.findall(
        r":varno (\d+) :varattno (-\d+) :vartype (\d+) [^{}]*?:varnullingrels \(b(.*?)\)", body)]
    required = [(2, calls.SYSTEM[other(attr)], oid(other(attr)), "")] if variant == "predicate" else []
    required.extend((aliases.index(a)+1, calls.SYSTEM[k], oid(k), " 3" if a in NULLABLE[mode] else "")
                    for _, a, k in slots)
    origins = [(int(i), n, int(r), int(c)) for i, n, r, c in re.findall(
        r":resno (\d+) :resname (\w+) :ressortgroupref 0 :resorigtbl (\d+) :resorigcol (-?\d+) :resjunk false", body)]
    original = [(i, n, 0, 0) if n == "v" else (i, n, relations[SCHEMAS[a]], calls.SYSTEM[k])
                for i, (n, a, k) in enumerate(slots, 1)]
    funcs = [int(n) for n in re.findall(r":funcid (\d+) :funcresulttype 16 :funcretset false", body)]
    require(variables == required and origins == original and funcs == [app] * (2 if variant == "predicate" else 1),
            (sql, variables, origins, funcs))
    # The supplied SQL function always returns true, including for a NULL
    # argument. Compare actual tuple identities, including tableoid and ctid.
    wanted = []
    for left, right in MATCHES[mode]:
        mapping = {"a": left, "b": right}
        wanted.append(tuple(variant != "swapped" if n == "v" else
                            None if mapping[a] is None else values[a, mapping[a]][k] for n, a, k in slots))
    require(Counter(rows) == Counter(wanted), (sql, rows, wanted))
    masks = sorted(tuple(x is None for x in row) for row in rows)
    require([any(m[i] for m in masks) for i in range(3)] ==
            [n != "v" and a in NULLABLE[mode] for n, a, _ in slots], (sql, masks))
    return cols, aliases, joins, using, variables, masks


def verify(row, result):
    sql, doc = row["source"], row["static"]
    evidence = {k: v for k, v in doc.items() if k.startswith("visible") or k in ("systemAttributes", "outputColumns")}
    require(doc["profile"] == PROFILE and doc["assurance"] == "declarative"
            and doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
            and doc["typePrecision"] == "exact" and doc["catalogUnchanged"] and doc["externalConditions"]
            and doc["outputCollations"] == [None, None, None] and "diagnostic" not in doc
            and evidence == result, (sql, result, doc))


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    native, syntax, before, bindings, views, checks = [], [], [], [], [], []
    with calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        table = edges.setup(db)
        cases = list(batches(table))
        for i, (sig, ctx, items) in enumerate(cases):
            with db.transaction(force_rollback=True):
                app, relations = edges.install(db, sig, ctx)
                values = base_values(db, relations)
                refs = witnesses(db, sig, ctx["routineRegistry"]["searchPath"], app)
                path = tmp / f"catalog-{i}.json"
                queries = [sql for _, _, _, sql in items]
                rows = calls.replay(binary, path, ctx, queries)
                old = calls.replay(prior, path, ctx, queries) if prior else None
                for j, ((attr, mode, variant, sql), row) in enumerate(zip(items, rows, strict=True)):
                    if prior:
                        require(all(row[k] == old[j][k] for k in ("ast", "canonical")), ("changed syntax", sql))
                        before.append(old[j]["static"])
                    result = calls.observe(db, sql)
                    require(result[0] == "00000" and result == calls.observe(db, row["canonical"]),
                            ("native round trip", sql, result))
                    witness = expected(refs, attr, variant, mode)
                    verify(row, witness)
                    left, right = [view(db, form, attr, variant, mode, result[1], relations, app, values)
                                   for form in (sql, row["canonical"])]
                    require(left == right, ("changed physical bindings", sql))
                    views.append(left)
                    native.append(result)
                    syntax.append((row["ast"], row["canonical"]))
                    bindings.append(witness)
                    checks.append((path, row))
    if prior:
        require(fingerprint(before) == BEFORE and all(r["status"] == "unsupported" for r in before)
                and Counter(r["diagnostic"]["code"] for r in before) == REASONS, "predecessor changed")
    ids = {key(ctx, q) for ctx, q in inventory(table)}
    size, states = len(ids), Counter(s for s, _ in native)
    require(not ids & {key(ctx, q) for source in (survey, edges) for ctx, q in source.inventory(table)},
            "overlapping join inventories")
    require(size == len(checks) == 384 and states == STATES and fingerprint(cases) == SOURCES
            and fingerprint(native) == NATIVE and fingerprint(syntax) == SYNTAX, "join field inventory changed")
    require(len(views) == size and fingerprint(views) == VIEWS and fingerprint(bindings) == BINDINGS,
            "physical attribute or null-extension witnesses changed")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda pair: matrix.tiers(binary, *pair), checks):
            pass
    require(start == digest(binary) and pg == digest(bins / "postgres")
            and (not prior or digest(prior) == PRIOR), "changed executable")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), surveyDriverSha256=digest(Path(survey.__file__)),
                edgeDriverSha256=digest(Path(edges.__file__)), matrixDriverSha256=digest(Path(matrix.__file__)),
                sharedDriverSha256=digest(Path(calls.__file__)), contexts=size, contextsSha256=fingerprint(sorted(ids)),
                priorReasons=REASONS, distinctSources=len({r["source"] for _, r in checks}), sourcesSha256=SOURCES,
                syntaxSha256=SYNTAX, nativeSha256=NATIVE, priorReportsSha256=BEFORE, bindingsSha256=BINDINGS,
                viewsSha256=VIEWS, reportsSha256=fingerprint([r["static"] for _, r in checks]),
                nativeStates=states, resolvedStates=states, deferred=0, typedChecks=2*size, nativeChecks=2*size,
                assuranceChecks=4*size, viewChecks=2*len(views), rowChecks=2*len(views),
                innerCallChecks=len(cases)*len(calls.TYPES)*2)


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
    print(result["contexts"], "join field contexts", result["resolvedStates"])
