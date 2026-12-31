#!/usr/bin/env python3
"""Replay SELECT and WHERE [NOT] EXISTS with an inner FROM on PostgreSQL 16.15.

A derived table can hide an outer alias without supplying a system column.
Inspect pg_rewrite to distinguish local (level 0) from outer (level 1) Vars,
including self-joins and identical aliases in different scopes.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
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
from check_visible_system_application_population import key

PRIOR = "bb9607d171752aaef13179b4ea30c59d2d1e8a7dfdb112c873449c36b3c84e5b"
CONTEXTS = "08c0529948e687165785f6efac9fca8f79cbdf8b33d6d176bd165565f9f14448"
SOURCES = "3012ad0316298a3fcaaafda83111489a84a3f394d3fcd44394506e1c044ec059"
NATIVE = "e1395b21cd0853560aff57196a888c9003344ce012bd787497c2be2cecd431e6"
BEFORE = "4134ccd93cd293197c326ec088d1578236093f46b8419d0d7cc78d565c9cbfb5"
SYNTAX = "5f66fed2f8a6b1d05550e7677c90900d191359b2d135187bc4a9da0f3392be1c"
BINDINGS = "7b6c35543453a6f7703c00237820abd001e6a505bd0fdccc3bf5207f99799b6c"
VIEWS = "11bf5f2199b0fa788266d6698aa466479a328071f8eaf1ffd118fee29c9e44f8"
CONTROL_CONTEXTS = "70ed7bc962d39001ffccdbbd0d3d119efe72eb3938beb543474d6cc8ae4bf081"
CONTROL_SOURCES = "ec53b555f738b8b2eb5cc2f4077ba4797a7b087065936b3c2bd24fef64d006d5"
CONTROL_SYNTAX = "a953857dfbbd4a306f074a139ee5643ce17c3ec348c9570435b668d26b57cbfb"
CONTROL_NATIVE = "67d1860f462fc6376b427a77de36ebd1d10b0151a7930a56e4d55ceb1e368349"
CONTROL_BEFORE = "925f7f1bd02b5968d11be495ed1f7ecf0d80d33db75cbebb9d10765fdc579468"
CONTROL_VIEWS = "a991fc1ed9387db03bddcb88a80302f25ce90252b6ce5d37f3d7374a7ed1caaf"
REASONS = {"system_column": 192, "whole_row_function": 240, "correlated_exists": 624}
STATES = {"00000": 456, "42883": 360, "42P01": 48, "42702": 48, "42703": 144}

SRC = "public.measurements AS src"
REF = "public.measurements AS ref"
CROSS = SRC + " CROSS JOIN " + REF
COMMA = SRC + ", " + REF
LEFT = SRC + " LEFT JOIN " + REF + " ON true"
LOCAL = "public.measurements AS inner_alias"
DERIVED = "(SELECT 1 AS i) AS d"
SHADOW = "(SELECT 1 AS i) AS src"

# Outer FROM, inner FROM, argument prefix, owner or first error, levels up.
SHAPES = {
    "bareLocal": (SRC, LOCAL, "", "inner_alias", 0),
    "qualifiedLocal": (SRC, LOCAL, "inner_alias.", "inner_alias", 0),
    "qualifiedOuter": (SRC, LOCAL, "src.", "src", 1),
    "shadowLocal": (SRC, SRC, "src.", "src", 0),
    "bareShadow": (SRC, SRC, "", "src", 0),
    "missingAlias": (SRC, LOCAL, "missing.", "42P01", None),
    "fallback": (SRC, DERIVED, "", "src", 1),
    "explicit": (SRC, DERIVED, "src.", "src", 1),
    "derivedMissing": (SRC, DERIVED, "d.", "42703", None),
    "shadowMissing": (SRC, SHADOW, "src.", "42703", None),
    "bareHidden": (SRC, SHADOW, "", "src", 1),
    "localOverJoin": (CROSS, LOCAL, "", "inner_alias", 0),
    "outerJoin": (CROSS, LOCAL, "ref.", "ref", 1),
    "joinMiss": (CROSS, DERIVED, "", "42703", None),
    "joinQualified": (CROSS, DERIVED, "src.", "src", 1),
    "localOverList": (COMMA, LOCAL, "", "inner_alias", 0),
    "outerList": (COMMA, LOCAL, "src.", "src", 1),
    "listAmbiguous": (COMMA, DERIVED, "", "42702", None),
    "listQualified": (COMMA, DERIVED, "ref.", "ref", 1),
    "joinNullable": (LEFT, DERIVED, "ref.", "ref", 1),
    "publicLocal": (COMMA, LOCAL, "inner_alias.", "inner_alias", 0),
    "publicOuter": (CROSS, DERIVED, "ref.", "ref", 1),
}
FORMS = ("target", "notTarget", "filter", "notFilter")


def programs(attr):
    for shape, (outer, inner, prefix, _, _) in SHAPES.items():
        callee = "public.sys_score" if shape.startswith("public") else "sys_score"
        exists = f"EXISTS (SELECT 1 FROM {inner} WHERE {callee}({prefix}{attr}))"
        for form in FORMS:
            expr = "NOT " + exists if form.startswith("not") else exists
            sql = (f"SELECT {expr} AS v FROM {outer}" if form in ("target", "notTarget")
                   else f"SELECT src.i AS v FROM {outer} WHERE {expr}")
            yield shape + "/" + form, sql


def batches(table):
    return lists.batches(table, programs)


def inventory(table):
    return lists.inventory(table, programs)


def state(schema, label):
    shape, _ = label.split("/")
    _, _, _, owner, depth = SHAPES[shape]
    if depth is None:
        return owner
    return "00000" if schema == "public" or shape.startswith("public") else "42883"


def trace(schema, label, attr, refs, native):
    shape, form = label.split("/")
    _, _, _, owner, depth = SHAPES[shape]
    status = state(schema, label)
    oid = 16 if form in ("target", "notTarget") else 23
    require(native == (status, [("v", oid)] if status == "00000" else []), (label, attr, schema, native))
    if depth is None:
        return dict(visibleRoutines=[])
    binding = refs[attr, "public" if shape.startswith("public") else None]
    where = dict(relationAlias=owner, correlationDepth=depth)
    if status == "42883":
        return dict(visibleRoutines=[], visibleMissing=dict(binding["visibleMissing"], **where))
    fact, = binding["visibleSystemCalls"]
    return dict(visibleRoutines=[], visibleSystemCalls=[dict(fact, **where)])


def verify(row, native, expected):
    if native[0] != "00000" or native[1] == [("v", 23)]:
        joins.verify(row, native, expected)
        return
    # EXISTS and NOT EXISTS are always non-null, whereas src.i is nullable.
    doc = row["static"]
    visible = {k: v for k, v in doc.items() if k.startswith("visible")}
    (name, oid), = native[1]
    require(oid == 16 and doc["profile"] == joins.PROFILE and doc["assurance"] == "declarative"
            and doc.get("externalConditions") and visible == expected and doc["status"] == "valid"
            and doc["evidence"] == "declarative-derivation" and doc["catalogUnchanged"]
            and doc["typePrecision"] == "exact" and "diagnostic" not in doc
            and doc["outputColumns"] == [dict(name=name, type="bool", nullable=False)]
            and doc["outputCollations"] == [None], (row["source"], native, expected, doc))


def syntax(row, label, attr):
    shape, form = label.split("/")
    outer, inner, prefix, _, _ = SHAPES[shape]
    select = row["ast"]["query"]["query"]["body"]["select"]
    target, = select["items"]
    require(target["alias"] == "v", (label, target))
    source = select["source"]
    if outer == SRC:
        require(source["constructor"] == "table" and source["alias"] == "src", source)
    else:
        expected = {COMMA: ("cross", "comma"), CROSS: ("cross", "none"), LEFT: ("left", "on")}
        require((source["kind"], source["condition"]["constructor"]) == expected[outer]
                and [source[side]["alias"] for side in ("left", "right")] == ["src", "ref"], source)
    if form in ("target", "notTarget"):
        require(select["whereClause"] is None, select)
        expr = target["expr"]
    else:
        require(target["expr"] == dict(constructor="column", name="i", qualifier="src", schema=None), target)
        expr = select["whereClause"]
    if form.startswith("not"):
        require(expr["constructor"] == "unary" and expr["op"] == "not", expr)
        expr = expr["arg"]
    nested = expr["query"]["body"]["select"]
    source = nested["source"]
    name = ["public", "sys_score"] if shape.startswith("public") else ["sys_score"]
    argument = dict(constructor="column", name=attr, qualifier=prefix.rstrip(".") or None, schema=None)
    require(expr["constructor"] == "exists" and source["alias"] == inner.split()[-1]
            and source["constructor"] == ("derived" if inner in (DERIVED, SHADOW) else "table")
            and nested["whereClause"] == dict(constructor="call", name=name, args=[argument]), (label, expr))
    return row["ast"], row["canonical"]


def view(db, sql, attr, label, proc, relation, hidden):
    shape, form = label.split("/")
    outer, inner, _, owner, depth = SHAPES[shape]
    if hidden:
        # Qualify only the missing function. Keep both scopes unchanged.
        sql, n = re.subn(r'("sys_score"|sys_score)\(', r'public.\1(', sql)
        require(n == 1, sql)
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + sql)
        tree, = db.execute("""
            SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
        columns = db.execute("""
            SELECT attname, atttypid, attcollation FROM pg_catalog.pg_attribute
             WHERE attrelid='pg_temp.observed'::regclass AND attnum>0 ORDER BY attnum""").fetchall()
        rows = db.execute("SELECT v FROM observed ORDER BY v").fetchall()
    target, negated = form in ("target", "notTarget"), form.startswith("not")
    copies = 1 if outer == SRC else 2
    expected = [(not negated,)] * (2 * copies) if target else ([] if negated else [(1,), (2,)] * copies)
    require(columns == [("v", 16 if target else 23, 0)] and rows == sorted(expected), (sql, columns, rows))
    ranges = re.findall(r"{RANGETBLENTRY :alias (?:{ALIAS :aliasname (\w+) :colnames <>}|<>) "
                        r":eref {ALIAS[^{}]*} :rtekind (\d+)", tree)
    outer_ranges = [("src", "0")]
    if outer != SRC:
        outer_ranges.append(("ref", "0"))
        if outer != COMMA:
            outer_ranges.append(("", "2"))
    inner_ranges = [(inner.split()[-1], "1" if inner in (DERIVED, SHADOW) else "0")]
    relids = [int(n) for n in re.findall(r":rtekind 0 :relid (\d+) :relkind r", tree)]
    require(ranges == outer_ranges + inner_ranges and relids == [relation for _, kind in ranges if kind == "0"]
            and tree.count("{SUBLINK :subLinkType 0 ") == 1
            and tree.count("{BOOLEXPR :boolop not ") == int(negated), (sql, ranges, relids))
    variables = [(int(v), int(n), int(t), rels, int(level)) for v, n, t, rels, level in re.findall(
        r":varno (\d+) :varattno (-\d+) :vartype (\d+) [^{}]*?:varnullingrels \(b(.*?)\) :varlevelsup (\d+)", tree)]
    functions = [int(n) for n in re.findall(r":funcid (\d+) :funcresulttype 16 :funcretset false", tree)]
    # varno is relative to the query selected by varlevelsup. Both
    # measurements tables have the same OID, so relid alone cannot tell.
    varno = (inner_ranges if depth == 0 else outer_ranges).index((owner, "0")) + 1
    reference = (varno, calls.SYSTEM[attr], matrix.ATTR_TYPES[calls.TYPES[attr]], " 3" if outer == LEFT else "", depth)
    require(variables == [reference] and functions == [proc], (sql, variables, reference, functions))
    return columns, ranges, variables, rows


def control_programs(attr):
    # If d has no ctid, d.ctid can invoke the visible function ctid(d).
    # An ordinary field, or a physical attribute, takes precedence.
    joined = SRC + " CROSS JOIN " + DERIVED
    mask = f"(SELECT 1 AS {attr}) AS d"
    for label, outer, inner, prefix in (
        ("localRecord", SRC, DERIVED, "d."),
        ("outerRecord", joined, None, "d."),
        ("shadowRecord", SRC, SHADOW, "src."),
        ("ordinary", SRC, mask, "d."),
        ("bareOrdinary", SRC, mask, ""),
        ("physical", SRC, SRC, "src."),
        ("negative", SRC, DERIVED, "d."),
    ):
        source = " FROM " + inner if inner else ""
        pred = f"EXISTS (SELECT 1{source} WHERE sys_score({prefix}{attr}))"
        yield label, f"SELECT {'NOT ' if label == 'negative' else ''}{pred} FROM {outer}"
    yield "directRecord", f"SELECT sys_score(d.{attr}) FROM {joined}"


def extra_functions():
    return [f"CREATE FUNCTION public.{a}(anyelement) RETURNS boolean LANGUAGE SQL AS $$ SELECT true $$"
            for a in calls.TYPES]


def control_batches(table):
    schema, ctx, items = next(lists.batches(table, control_programs))
    ctx["routineRegistry"]["definitions"].extend(extra_functions())
    yield schema, ctx, items


def control_inventory(table):
    for _, ctx, items in control_batches(table):
        for _, _, sql in items:
            yield ctx, sql


def control_view(db, sql, attr, label, apps):
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + sql)
        tree, = db.execute("""
            SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
        rows = db.execute("SELECT * FROM observed").fetchall()
    names = ["sys_score"]
    if label == "physical":
        expected = (1, calls.SYSTEM[attr], matrix.ATTR_TYPES[calls.TYPES[attr]], 0)
    elif label in ("ordinary", "bareOrdinary"):
        expected = (1, 1, 23, 0)
    else:
        names.append(attr)
        # A whole-row variable of anonymous record type, not a system Var.
        expected = (2 if label in ("outerRecord", "directRecord") else 1, 0, 2249, int(label == "outerRecord"))
    functions = [int(oid) for oid in re.findall(r":funcid (\d+)", tree)]
    variables = [tuple(map(int, match)) for match in re.findall(
        r":varno (\d+) :varattno (-?\d+) :vartype (\d+) [^{}]*?:varlevelsup (\d+) "
        r":varnosyn \d+ :varattnosyn -?\d+ :location \d+", tree)]
    require(functions == [apps[n] for n in names] and variables == [expected]
            and rows == [(label != "negative",)] * 2, (sql, functions, variables, rows))
    return names, variables, rows


def notation_controls(db, binary, prior, tmp, table, apps):
    db.execute("SET LOCAL search_path TO public")
    for ddl in extra_functions():
        db.execute(ddl)
    names = dict(db.execute("""
        SELECT proname, oid FROM pg_catalog.pg_proc
         WHERE pronamespace='public'::regnamespace AND prokind='f'
           AND proargtypes::oid[] = '2283'::oidvector::oid[] AND prorettype=16""").fetchall())
    require(set(names) == set(apps) | set(calls.TYPES), names)
    schema, ctx, items = next(control_batches(table))
    inputs = [(key(ctx, sql), schema, attr, label, sql) for attr, label, sql in items]
    texts = [sql for _, _, sql in items]
    catalog = tmp / "notation.json"
    rows = calls.replay(binary, catalog, ctx, texts)
    if prior:
        old = calls.replay(prior, catalog, ctx, texts)
        require(fingerprint([r["static"] for r in old]) == CONTROL_BEFORE
                and all(a["canonical"] == b["canonical"] and a["ast"] == b["ast"]
                        for a, b in zip(old, rows, strict=True)), "notation baseline changed")
    native, views, counts = [], [], Counter()
    for (attr, label, sql), row in zip(items, rows, strict=True):
        name = {"negative": "?column?", "directRecord": "sys_score"}.get(label, "exists")
        left, right = [calls.observe(db, q) for q in (sql, row["canonical"])]
        require(left == right == ("00000", [(name, 16)]), (sql, left, right))
        native.append(left)
        a, b = [control_view(db, q, attr, label, names) for q in (sql, row["canonical"])]
        require(a == b, ("changed notation on rendering", sql))
        views.append(a)
        doc = row["static"]
        if label == "physical":
            binding = matrix.binding("anyelement", [schema], "sys_score", attr, None, left)
            witness, = binding["visibleSystemCalls"]
            verify(row, left, dict(visibleRoutines=[], visibleSystemCalls=[
                dict(witness, relationAlias="src", correlationDepth=0)]))
        else:
            require(not doc.get("visibleSystemCalls") and doc["status"] in ("valid", "unsupported"),
                    ("a record or ordinary field was treated as a physical column", sql, doc))
        if doc["status"] == "unsupported":
            require(doc["evidence"] == "none" and "outputColumns" not in doc, (sql, doc))
            joins.deferred_tiers(binary, catalog, row)
        else:
            require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
                    and doc["outputColumns"] == [dict(name=name, type="bool", nullable=label == "directRecord")]
                    and doc["outputCollations"] == [None], (sql, doc))
            matrix.tiers(binary, catalog, row)
        counts[doc["status"]] += 1
    size = len(inputs)
    ids = sorted({item[0] for item in inputs})
    trees = [(row["ast"], row["canonical"]) for row in rows]
    hashes = tuple(map(fingerprint, [ids, inputs, trees, native, views]))
    require(size == len(ids) == len(set(texts)) == 48 and
            hashes == (CONTROL_CONTEXTS, CONTROL_SOURCES, CONTROL_SYNTAX, CONTROL_NATIVE, CONTROL_VIEWS),
            ("changed field notation controls", size, hashes))
    return dict(contexts=size, distinctSources=size, contextsSha256=CONTROL_CONTEXTS, sourcesSha256=CONTROL_SOURCES,
                syntaxSha256=CONTROL_SYNTAX, nativeSha256=CONTROL_NATIVE, viewsSha256=CONTROL_VIEWS,
                priorReportsSha256=CONTROL_BEFORE, reportsSha256=fingerprint([r["static"] for r in rows]),
                nativeStates={"00000": size}, accepted=counts["valid"], deferred=counts["unsupported"],
                typedChecks=2*size, nativeChecks=2*size, viewChecks=2*size, rowChecks=2*size, assuranceChecks=4*size)


def check_error_order(db, binary, catalog, ctx):
    """Small regression guards outside the measured replay."""
    # Even if an inner relation is named ctid, an outer column is tried
    # first. Its ambiguity precedes any overload or predicate-type error.
    local = "(SELECT 1 AS i) AS ctid"
    ambiguous = [f"SELECT EXISTS (SELECT 1 FROM {local} WHERE {name}(ctid)) FROM {COMMA}"
                 for name in ("pg_catalog.pg_typeof", "abs", "sys_score")]
    # Looking for hints for a missing s.ctid can itself hit an ambiguity
    # in a different derived relation. Include a partial column alias list.
    pair = "(SELECT 1 AS ctid, 2 AS ctid) d, (SELECT 1 AS i) s"
    duplicates = [
        f"SELECT sys_score(s.ctid) FROM {pair}",
        f"SELECT EXISTS (SELECT 1 WHERE public.sys_score(src.ctid)) FROM {SRC}, "
        "(SELECT 1 AS xyz, 2 AS xyz) AS d WHERE src.xyz",
        f"SELECT EXISTS (SELECT 1 WHERE sys_score(s.ctid)) FROM {pair}",
        "SELECT EXISTS (SELECT 1 FROM (SELECT 1 AS k, 2 AS ctid) AS d(ctid) "
        f"WHERE EXISTS (SELECT 1 FROM (SELECT 1 AS i) AS src WHERE sys_score(src.ctid))) FROM {SRC}",
    ]
    for row in calls.replay(binary, catalog, ctx, ambiguous + duplicates):
        for text in (row["source"], row["canonical"]):
            require(calls.observe(db, text) == ("42702", []), ("expected ambiguity", text))
        doc = row["static"]
        if row["source"] in duplicates and doc["status"] == "unsupported":
            require(doc["evidence"] == "none", doc)
            joins.deferred_tiers(binary, catalog, row)
        else:
            require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql.42702",
                    ("column lookup must come first", row["source"], doc))
            matrix.tiers(binary, catalog, row)


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected correlated scope predecessor")
    inputs, before, native, trees, traces, views, checks = [], [], [], [], [], [], []
    reasons, forms = Counter(), {}
    with calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        db.execute("INSERT INTO public.measurements VALUES (1,true),(2,false)")
        table = calls.table_snapshot(db)
        relation, = db.execute("SELECT 'public.measurements'::regclass::oid").fetchone()
        apps = matrix.install(db, "anyelement", matrix.definitions("anyelement"))
        for schema, ctx, items in batches(table):
            db.execute("SET LOCAL search_path TO " + schema)
            effective, = db.execute("SELECT current_schemas(true)").fetchone()
            require(effective == (["pg_catalog", "public"] if schema == "public" else ["pg_catalog"])
                    and calls.table_snapshot(db) == ctx["tables"][0], (schema, effective))
            refs = {(a, p): joins.inner_call(db, apps, "anyelement", [schema], a, p)
                    for a in calls.TYPES for p in (None, "public")}
            catalog = tmp / f"scope-{schema}.json"
            check_error_order(db, binary, catalog, ctx)
            texts = [sql for _, _, sql in items]
            rows = calls.replay(binary, catalog, ctx, texts)
            if prior:
                previous = calls.replay(prior, catalog, ctx, texts)
                for old, row in zip(previous, rows, strict=True):
                    doc = old["static"]
                    require(doc["status"] == "unsupported" and doc["evidence"] == "none"
                            and "outputColumns" not in doc and old["ast"] == row["ast"]
                            and old["canonical"] == row["canonical"], ("changed predecessor", old["source"], doc))
                    reasons[doc["diagnostic"]["code"]] += 1
                    before.append(doc)
            for (attr, label, sql), row in zip(items, rows, strict=True):
                inputs.append((key(ctx, sql), schema, attr, label, sql))
                trees.append(syntax(row, label, attr))
                result = calls.observe(db, sql)
                require(result == calls.observe(db, row["canonical"]), ("changed native outcome", sql, result))
                expected = trace(schema, label, attr, refs, result)
                verify(row, result, expected)
                native.append(result)
                traces.append(expected)
                if result[0] in ("00000", "42883"):
                    left, right = [view(db, q, attr, label, apps["sys_score"], relation, result[0] == "42883")
                                   for q in (sql, row["canonical"])]
                    require(left == right, ("changed stored scope", sql))
                    views.append(left)
                forms.setdefault(label, Counter())[row["static"]["status"]] += 1
                checks.append((catalog, row))
        controls = notation_controls(db, binary, prior, tmp, table, apps)
    size = len(inputs)
    ids = sorted({r[0] for r in inputs})
    sources = len({r[4] for r in inputs})
    states = Counter(status for status, _ in native)
    require(len(ids) == size == 1056 and sources == 528 and states == STATES
            and len(views) == states["00000"] + states["42883"], ("changed scope counts", size, states))
    hashes = tuple(map(fingerprint, [ids, inputs, native, trees, traces, views]))
    require(hashes == (CONTEXTS, SOURCES, NATIVE, SYNTAX, BINDINGS, VIEWS), ("changed scope evidence", hashes))
    require(not prior or (fingerprint(before) == BEFORE and reasons == REASONS),
            ("changed correlated scope reports", fingerprint(before), reasons))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda pair: matrix.tiers(binary, *pair), checks):
            pass
    require(start == digest(binary) and pg == digest(bins / "postgres") and (not prior or digest(prior) == PRIOR),
            "executable changed during scope replay")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                notationControls=controls,
                driverSha256=digest(Path(__file__)), listDriverSha256=digest(Path(lists.__file__)),
                joinDriverSha256=digest(Path(joins.__file__)), matrixDriverSha256=digest(Path(matrix.__file__)),
                sharedDriverSha256=digest(Path(calls.__file__)), contexts=size, contextsSha256=CONTEXTS,
                distinctSources=sources, sourcesSha256=SOURCES, nativeSha256=NATIVE, syntaxSha256=SYNTAX,
                bindingsSha256=BINDINGS, viewsSha256=VIEWS, priorReportsSha256=BEFORE,
                reportsSha256=fingerprint([row["static"] for _, row in checks]), priorReasons=REASONS,
                nativeStates=states, resolvedStates=states, retainedStates={}, deferred=0, byForm=forms,
                priorCanonicalStateDifferences=0, canonicalStateDifferences=0, typedChecks=2*size,
                nativeChecks=2*size, assuranceChecks=4*size, innerCallChecks=4*len(calls.TYPES),
                viewChecks=2*states["00000"], qualifiedViewChecks=2*states["42883"], rowChecks=2*len(views))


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
    print(result["contexts"], "EXISTS scope contexts,", result["rowChecks"], "stored-view executions")
