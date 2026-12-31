#!/usr/bin/env python3
"""Verify visible system-column calls under correlated EXISTS on PostgreSQL 16.15.

Each inner SELECT has a literal target and no local FROM. Trace the outer
relation through one to three query levels, even inside JOIN predicates.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import check_visible_system_applications_cli as matrix
import check_visible_system_join_lists_cli as lists
import check_visible_system_joins_cli as joins
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PROFILE
from check_visible_system_application_population import key

PRIOR = "bb9607d171752aaef13179b4ea30c59d2d1e8a7dfdb112c873449c36b3c84e5b"
CONTEXTS = "7125d1bb1dcd3360265887c74e3964366b34d7621f9f438502fb04fe58d7f8e8"
SOURCES = "7397a1259b22052724323b4e959ac300baefa330229775c50ede23b1503458dd"
NATIVE = "705af48efb01fb6687b0b316791fd7d893497bd5bdbe7d8ba30750675a66c2cb"
SYNTAX = "ec16bc607017640e23b28fa3a944bedcbb25b91b87c4c3ca06172fea5dbb0258"
BEFORE = "7ea12ca27e0b465f1946025d2f2bef88eef6331530e82258696275498b64d968"
BINDINGS = "f7e93df11055054aa55e0fa0596f853448958d9f8a3d6f25cd147ef6d18ccb7c"
VIEWS = "57f32e158916fe17e28e3624967db9766678edeaaa148bb09718bd873b327c14"
PREFIXES = "a11eb1d02470c342c2c067dbe8850168fbcfae2fe6f79138eae738ac91588915"
LABELS = "9300a6a152464b3664b24e4f717870359a1c6c9ae8f67379b7008ccf79dac8bc"
STATES = {"00000": 138, "42883": 108, "42P01": 66, "42702": 60, "42703": 36}
REASONS = {"correlated_exists": 204, "subquery_correlation": 144, "relation_source": 24, "whole_row_function": 12}
RETAINED = {"42702": 12, "42703": 12}


@dataclass(frozen=True)
class Site:
    alias: str
    depth: int = 1
    bare: bool = False
    public: bool = False
    negate: tuple = ()
    error: str = ""

    def sql(self, attr):
        arg = attr if self.bare else f"{self.alias}.{attr}"
        expr = ("public." if self.public else "") + f"sys_score({arg})"
        for level in range(self.depth, 0, -1):
            expr = ("NOT " if level in self.negate else "") + f"EXISTS (SELECT 1 WHERE {expr})"
        return expr


@dataclass(frozen=True)
class Case:
    label: str
    source: str
    target: Site | None = None
    where: Site | None = None
    order: Site | None = None
    on: Site | None = None

    def sql(self, attr):
        target = self.target.sql(attr) if self.target else "src.i"
        sql = f"SELECT {target} AS v FROM {self.source}"
        for clause, site in ((" ON ", self.on), (" WHERE ", self.where), (" ORDER BY ", self.order)):
            if site:
                sql += clause + site.sql(attr)
        return sql


def cases():
    src, ref, sample = (f"public.measurements AS {name}" for name in ("src", "ref", "sample"))
    comma = f"{src}, {ref}"
    cross = f"{src} CROSS JOIN {ref}"
    pair = f"({src} JOIN {ref} USING (i)) AS pair"
    inner = f"{src} JOIN {ref}"
    mixed = f"{src}, {ref} JOIN {sample}"
    bare = Site("src", bare=True)
    ghost = Site("ghost", error="42P01")
    ambiguous = Site("", bare=True, error="42702")
    hidden = Site("", bare=True, error="42703")
    yield Case("target", src, target=Site("src"))
    yield Case("bare", src, target=bare)
    yield Case("negative", src, target=Site("src", negate=(1,)))
    yield Case("nested", src, target=Site("src", 2))
    yield Case("innerNot", src, target=Site("src", 2, public=True, negate=(2,)))
    yield Case("deep", src, target=Site("src", 3, bare=True, negate=(1, 3)))
    yield Case("where", src, where=bare)
    yield Case("negativeWhere", src, where=Site("src", 2, negate=(1,)))
    yield Case("order", src, order=Site("src", 3, public=True))
    yield Case("unknownAlias", src, target=ghost)
    yield Case("maskedTable", src, where=Site("measurements", 2, error="42P01"))
    yield Case("comma", comma, target=Site("ref", 2))
    yield Case("ambiguous", comma, target=ambiguous)
    yield Case("ambiguousWhere", comma, where=Site("", 2, bare=True, error="42702"))
    yield Case("ambiguousOrder", comma, order=ambiguous)
    yield Case("cross", cross, target=Site("src", 3))
    yield Case("crossHidden", cross, target=hidden)
    yield Case("memberHidden", pair, target=Site("ref", error="42P01"))
    yield Case("columnHidden", pair, target=Site("pair", 2, error="42703"))
    yield Case("crossLeft", f"{cross}, {sample}", target=Site("sample", 2, bare=True))
    yield Case("crossRight", f"{comma} CROSS JOIN {sample}", where=bare)
    yield Case("on", inner, on=Site("ref"))
    yield Case("ambiguousOn", inner, on=ambiguous)
    yield Case("negativeOn", inner, on=Site("src", 3, public=True, negate=(2,)))
    yield Case("bareOn", f"{cross} JOIN {sample}", on=Site("sample", 2, bare=True))
    yield Case("outsideOn", mixed, on=Site("src", error="42P01"))
    yield Case("mixedOn", mixed, on=Site("ref", 2), target=Site("sample", 3))
    yield Case("outerOn", inner, on=Site("ref", 0, public=True), target=Site("src", 2))
    yield Case("outerWhere", comma, target=Site("ref", 3, public=True), where=Site("src", 0))
    yield Case("slots", inner, on=Site("ref", 2, public=True), target=Site("src", 3),
               where=Site("src"), order=Site("ref", public=True, negate=(1,)))
    yield Case("onFirst", inner, on=ambiguous, target=ghost)
    yield Case("targetFirst", comma, target=ghost, where=ambiguous)
    yield Case("whereFirst", cross, target=Site("src", public=True), where=hidden, order=ghost)
    yield Case("lookupFirst", inner, on=Site("src", 2), target=ghost)


def programs(attr):
    for case in cases():
        yield case.label, case.sql(attr)


def batches(table):
    return lists.batches(table, programs)


def inventory(table):
    return lists.inventory(table, programs)


FORMS = {case.label: case for case in cases()}


def is_retained(label):
    return label in ("ambiguous", "crossHidden")


def resolution(schema, case):
    # Transformation checks join conditions first, then targets, WHERE
    # and sort expressions. Only sites preceding the first error can bind.
    seen = {}
    for slot in ("on", "target", "where", "order"):
        site = getattr(case, slot)
        if not site:
            continue
        if site.error:
            return site.error, seen
        seen[slot] = site
        if schema == "pg_catalog" and not site.public:
            return "42883", seen
    return "00000", seen


def state(schema, label):
    return resolution(schema, FORMS[label])[0]


def trace(schema, case, attr, refs):
    code, sites = resolution(schema, case)
    evidence = dict(visibleRoutines=[])
    for site in sites.values():
        witness = refs[attr, "public" if site.public else None]
        location = dict(relationAlias=site.alias)
        if site.depth:
            location["correlationDepth"] = site.depth
        if "visibleMissing" in witness:
            require(code == "42883", (schema, case, code, witness))
            evidence["visibleMissing"] = dict(witness["visibleMissing"], **location)
        else:
            item, = witness["visibleSystemCalls"]
            evidence.setdefault("visibleSystemCalls", []).append(dict(item, **location))
    require(("visibleMissing" in evidence) == (code == "42883"), evidence)
    return evidence


def verify(case, row, native, expected, name="v"):
    sql, doc = row["source"], row["static"]
    code, fields = native
    evidence = {k: v for k, v in doc.items() if k.startswith("visible")}
    require(doc["profile"] == PROFILE and doc["assurance"] == "declarative" and doc.get("externalConditions")
            and evidence == expected, (sql, expected, doc))
    if code == "00000":
        # EXISTS always returns a non-null boolean. The alternative
        # projection is the nullable int4 column of the first relation.
        column = dict(name=name, type="bool" if case.target else "int32", nullable=case.target is None)
        require(fields == [(name, 16 if case.target else 23)] and doc["status"] == "valid"
                and doc["evidence"] == "declarative-derivation" and doc["typePrecision"] == "exact"
                and doc["catalogUnchanged"] and "diagnostic" not in doc
                and doc["outputColumns"] == [column] and doc["outputCollations"] == [None], (sql, native, doc))
    else:
        require(not fields and doc["status"] == "invalid" and doc["evidence"] == "none"
                and doc["diagnostic"]["code"] == "postgresql." + code
                and not {"outputColumns", "outputCollations"}.intersection(doc), (sql, native, doc))


def view(db, proc, relation, case, attr, sql):
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + sql)
        tree, = db.execute("""
            SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
        columns = db.execute("""
            SELECT attname, atttypid, attcollation FROM pg_catalog.pg_attribute
             WHERE attrelid='pg_temp.observed'::regclass AND attnum>0 ORDER BY attnum""").fetchall()
        rows = db.execute("SELECT * FROM observed").fetchall()
    ranges = re.findall(r"{RANGETBLENTRY :alias (?:{ALIAS :aliasname (\w+) :colnames <>}|<>) "
                        r":eref {ALIAS[^{}]*} :rtekind (\d+)", tree)
    names = re.findall(r"public\.measurements AS (\w+)", case.source)
    relids = [int(n) for n in re.findall(r":rtekind 0 :relid (\d+) :relkind r", tree)]
    require([alias for alias, kind in ranges if kind == "0"] == names and relids == [relation] * len(names)
            and len(ranges) == len(names) + case.source.count(" JOIN "), (sql, names, ranges, relids))

    # The stored jointree puts ON and WHERE before targetList. ORDER BY
    # contributes a hidden target. Check both the Var's physical attribute
    # and varlevelsup, which tells PostgreSQL which query owns the Var.
    sites = [s for s in (case.on, case.where, case.target, case.order) if s]
    functions = [int(n) for n in re.findall(r":funcid (\d+) :funcresulttype 16 :funcretset false", tree)]
    variables = [tuple(map(int, group)) for group in re.findall(
        r":args \(\{VAR :varno (\d+) :varattno (-\d+) :vartype (\d+) [^{}]*?"
        r":varnullingrels \(b\) :varlevelsup (\d+)", tree)]
    expected = [(ranges.index((s.alias, "0")) + 1, calls.SYSTEM[attr], matrix.ATTR_TYPES[calls.TYPES[attr]], s.depth)
                for s in sites]
    require(functions == [proc] * len(sites) and variables == expected
            and tree.count("{SUBLINK :subLinkType 0") == sum(s.depth for s in sites)
            and tree.count(":boolop not") == sum(len(s.negate) for s in sites)
            and tree.count(":resjunk true") == int(case.order is not None), (sql, functions, expected, variables))

    # sys_score returns true on every fixture row. A no-FROM SELECT
    # returns a single row if its predicate holds and zero otherwise.
    count = 2 ** len(names)
    if any(s and len(s.negate) % 2 for s in (case.on, case.where)):
        count = 0
    if case.target:
        required = [(len(case.target.negate) % 2 == 0,)] * count
    else:
        required = [(1,), (None,)] * (count // 2)
    require(columns == [("v", 16 if case.target else 23, 0)] and Counter(rows) == Counter(required),
            (sql, columns, rows, required))
    return columns, ranges, variables, sorted(rows, key=repr)


def probe(db, proc, relation, schema, case, attr, row, native):
    code, sites = resolution(schema, case)
    sql = row["source"]
    require(code == native[0], (schema, sql, native, code))
    if code == "00000":
        a, b = [view(db, proc, relation, case, attr, q) for q in (sql, row["canonical"])]
        require(a == b, ("stored bindings changed", sql))
        return a, None
    if not sites:
        return None, None
    # An invalid statement cannot become a view. Keep only the prefix
    # analyzed through the last bound argument and expose any missing routine
    # by qualifying it. The original error is checked independently above.
    prefix = Case(case.label, case.source, **{slot: replace(site, public=True) for slot, site in sites.items()})
    query = prefix.sql(attr)
    return None, (code, query, view(db, proc, relation, prefix, attr, query))


def setup(db):
    require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
    db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
    db.execute("INSERT INTO public.measurements VALUES (1,true),(NULL,false)")
    table = calls.table_snapshot(db)
    relation, = db.execute("SELECT 'public.measurements'::regclass::oid").fetchone()
    apps = matrix.install(db, "anyelement", matrix.definitions("anyelement"))
    return table, apps, relation


def references(db, schema, ctx, apps):
    db.execute("SET LOCAL search_path TO " + schema)
    effective, = db.execute("SELECT current_schemas(true)").fetchone()
    require(effective == (["pg_catalog", "public"] if schema == "public" else ["pg_catalog"])
            and calls.table_snapshot(db) == ctx["tables"][0], (schema, effective))
    return {(attr, ns): joins.inner_call(db, apps, "anyelement", [schema], attr, ns)
            for attr in calls.TYPES for ns in (None, "public")}


def label_programs(attr):
    source = "public.measurements AS src"
    call = f"sys_score(src.{attr})"
    for label, negation, test in (
        ("positive", "", call),
        ("negative", "NOT ", call),
        ("stock", "", f"pg_catalog.pg_column_size(src.{attr})"),
        ("cast", "", call + "::text"),
    ):
        yield label, f"SELECT {negation}EXISTS (SELECT 1 WHERE {test}) FROM {source}"


def control_batches(table):
    yield next(lists.batches(table, label_programs))


def control_inventory(table):
    for _, ctx, items in control_batches(table):
        for _, _, sql in items:
            yield ctx, sql


def label_controls(db, binary, prior, tmp, table, refs):
    (schema, ctx, items), = control_batches(table)
    catalog = tmp / "labels.json"
    queries = [q for _, _, q in items]
    rows = calls.replay(binary, catalog, ctx, queries)
    old = calls.replay(prior, catalog, ctx, queries) if prior else None
    fact = db.execute("""
        SELECT oid, proargtypes::oid[], prorettype, proretset FROM pg_catalog.pg_proc
         WHERE pronamespace='pg_catalog'::regnamespace AND proname='pg_column_size'""").fetchall()
    require(fact == [(1269, [2276], 23, False)], fact)
    ids, states, records = set(), Counter(), []
    for i, ((attr, label, sql), row) in enumerate(zip(items, rows, strict=True)):
        case = FORMS["negative" if label == "negative" else "target"]
        expected = trace(schema, case, attr, refs)
        name = "?column?" if label == "negative" else "exists"
        if label == "stock":
            # Isolate the resolved nonboolean call from the WHERE failure.
            arg = matrix.ATTR_TYPES[calls.TYPES[attr]]
            inner = f"SELECT pg_catalog.pg_column_size(src.{attr}) AS v FROM public.measurements AS src"
            calls.probe(db, inner, attr, dict(kind="scalar", oid=1269, argument=arg, result=23, many=False))
            expected["visibleSystemCalls"] = [dict(name="pg_column_size", schema="pg_catalog", callSchema="pg_catalog",
                inputs=[calls.TYPES[attr]], searchPath=["pg_catalog", "public"], systemColumn=attr,
                kind="function", stockOid=1269, inputOid=2276, declaredResultOid=23, resultOid=23, variadic=False,
                returnsSet=False, correlationDepth=1, relationAlias="src")]
        native = calls.observe(db, sql)
        require(native == calls.observe(db, row["canonical"]) and
                native == (("42804", []) if label in ("stock", "cast") else ("00000", [(name, 16)])), (sql, native))
        verify(case, row, native, expected, name)
        if prior:
            require(all(row[k] == old[i][k] for k in ("ast", "canonical")) and old[i]["static"]["status"] == "unsupported"
                    and old[i]["static"]["diagnostic"]["code"] == "correlated_exists", ("prior label", sql))
        states[native[0]] += 1
        ids.add(key(ctx, sql))
        records.append((sql, row["canonical"], row["static"], native))
    require(len(ids) == len(records) == 24 and fingerprint(sorted(ids)) == LABELS, "changed label controls")
    report = dict(contexts=len(ids), contextsSha256=LABELS, nativeStates=states, reportsSha256=fingerprint(records),
                  typedChecks=2*len(ids), nativeChecks=2*len(ids), assuranceChecks=4*len(ids))
    return ids, report, [(catalog, row) for row in rows]


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    records, syntax, before, bindings, views, prefixes, checks = [], [], [], [], [], [], []
    resolved, retained, forms = Counter(), Counter(), {}
    with calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        table, apps, relation = setup(db)
        for schema, ctx, items in batches(table):
            refs = references(db, schema, ctx, apps)
            if schema == "public":
                controls, labels, additional = label_controls(db, binary, prior, tmp, table, refs)
            catalog = tmp / f"{schema}.json"
            sources = [sql for _, _, sql in items]
            rows = calls.replay(binary, catalog, ctx, sources)
            old = calls.replay(prior, catalog, ctx, sources) if prior else None
            for i, ((attr, label, sql), row) in enumerate(zip(items, rows, strict=True)):
                case = FORMS[label]
                native = calls.observe(db, sql)
                require(calls.observe(db, row["canonical"]) == native, ("native round trip", sql))
                expected = trace(schema, case, attr, refs)
                verify(case, row, native, expected)
                stored, prefix = probe(db, apps["sys_score"], relation, schema, case, attr, row, native)
                if stored:
                    views.append(stored)
                if prefix:
                    prefixes.append(prefix)
                if prior:
                    previous = old[i]["static"]
                    require(all(row[k] == old[i][k] for k in ("ast", "canonical")), ("changed syntax", sql))
                    if is_retained(label):
                        verify(case, old[i], native, expected)
                    else:
                        require(previous["status"] == "unsupported" and previous["evidence"] == "none",
                                ("unexpected prior decision", sql, previous))
                    before.append(previous)
                target = retained if is_retained(label) else resolved
                target[native[0]] += 1
                forms.setdefault(label, Counter())[row["static"]["status"]] += 1
                records.append((key(ctx, sql), schema, attr, label, sql, native))
                syntax.append((row["ast"], row["canonical"]))
                bindings.append(expected)
                checks.append((catalog, row))
    if prior:
        require(fingerprint(before) == BEFORE and Counter(r["diagnostic"]["code"] for r in before
                if r["status"] == "unsupported") == REASONS, "changed prior correlated outcomes")
    ids = {r[0] for r in records}
    previous_ids = {key(ctx, sql) for inventory_fn in (lists.inventory, lists.mixed_inventory)
                    for ctx, sql in inventory_fn(table)}
    require(controls.isdisjoint(ids | previous_ids), "label controls overlap join or correlated population")
    size, states = len(ids), resolved + retained
    require(size == len(records) == 408 and len({r[4] for r in records}) == 204 and ids.isdisjoint(previous_ids)
            and states == STATES and retained == RETAINED and fingerprint(sorted(ids)) == CONTEXTS
            and fingerprint([r[:5] for r in records]) == SOURCES and fingerprint([r[5] for r in records]) == NATIVE
            and fingerprint(syntax) == SYNTAX, "changed correlated inventory")
    qualified = sum(code == "42883" for code, _, _ in prefixes)
    require(len(views) == states["00000"] and qualified == states["42883"] and len(prefixes) == qualified + 18
            and fingerprint(bindings) == BINDINGS and fingerprint(views) == VIEWS and fingerprint(prefixes) == PREFIXES,
            "changed correlation bindings or stored results")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda pair: matrix.tiers(binary, *pair), checks + additional):
            pass
    require(start == digest(binary) and pg == digest(bins / "postgres") and (not prior or digest(prior) == PRIOR),
            "executable changed during correlated replay")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), listDriverSha256=digest(Path(lists.__file__)),
                joinDriverSha256=digest(Path(joins.__file__)), matrixDriverSha256=digest(Path(matrix.__file__)),
                sharedDriverSha256=digest(Path(calls.__file__)), contexts=size, contextsSha256=CONTEXTS,
                distinctSources=len({r[4] for r in records}), sourcesSha256=SOURCES, nativeSha256=NATIVE,
                syntaxSha256=SYNTAX, bindingsSha256=BINDINGS, viewsSha256=VIEWS, prefixesSha256=PREFIXES,
                priorReportsSha256=BEFORE, reportsSha256=fingerprint([r["static"] for _, r in checks]),
                priorReasons=REASONS, nativeStates=states, resolvedStates=resolved, retainedStates=retained,
                canonicalStateDifferences=0, priorCanonicalStateDifferences=0,
                deferred=0, typedChecks=2*size, nativeChecks=2*size, assuranceChecks=4*size, byForm=forms,
                viewChecks=2*len(views), rowChecks=2*len(views), qualifiedViewChecks=qualified,
                prefixViewChecks=len(prefixes)-qualified, innerCallChecks=4*len(calls.TYPES), labelControls=labels)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        result = run(args.binary, args.local_bin, Path(tmp), args.prior_binary, args.jobs)
    if args.report_json:
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(result["contexts"], "correlated contexts,", sum(result["resolvedStates"].values()), "new decisions")
