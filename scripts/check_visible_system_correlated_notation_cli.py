#!/usr/bin/env python3
"""Replay the 48 PostgreSQL 16.15 field-notation controls from the EXISTS survey.

Distinguish a computed field of an anonymous row from a real output column
or physical system attribute. The stored view identifies the function OIDs,
Var type, attribute number, input relation position and levels traversed.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import check_visible_system_applications_cli as matrix
import check_visible_system_correlated_scopes_cli as scopes
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE, ROOT
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PROFILE
from check_visible_system_application_population import key

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-29-correlated-system/visible-system-correlated-scopes.json"
BASE_SHA = "08dd82ca34a6c12b30e7806ab1b6d28f8f49bc31bcd66a109b27c82fd44c33ff"
PRIOR = "ce0a5dc9d7ccae9a12b97e27c005d05d86dc38cfa18259fe67a02d4a9cbd9bb7"
BEFORE = "2aaa2a0575b62f9c351619f173076df7f2d142613348ad0ab6e5a148807579c7"
RETAINED = "19dd6a3923e4e674b634f7b68cff461f0e1f6d54d62250e6ab04581a5b2d2c76"
BINDINGS = "68b37352148bc7507242f94b0c7ab3a6d6a9cb09c433b54339faea4a1287da49"
EQUIVALENTS = "62202f2e4c09aa4d5a9995ae356bd8ad599631d75998d253ad8fac7205493c70"
PRECEDENCE = "8daf3d883ad07e8fec41e21fa1858873299d37dd698cf5010c9afe343a381d33"
COLLATIONS = "44be1e99f8a49e08f7d2aed07721dc5b971536c961f8e61d80a89d16a4969c60"
CONTEXTS, SOURCES = scopes.CONTROL_CONTEXTS, scopes.CONTROL_SOURCES
NATIVE, SYNTAX, VIEWS = scopes.CONTROL_NATIVE, scopes.CONTROL_SYNTAX, scopes.CONTROL_VIEWS
STATES = {"00000": 48}
REASONS = {"whole_row_function": 24, "correlated_exists": 6, "function_signature": 12}
RECORDS = {"localRecord", "outerRecord", "shadowRecord", "negative", "directRecord"}
COLUMNS = {"ordinary", "bareOrdinary"}
batches, inventory = scopes.control_batches, scopes.control_inventory


def state(schema, label):
    require(schema == "public" and label in RECORDS | COLUMNS | {"physical"}, (schema, label))
    return "00000"


def is_retained(label):
    return label == "physical"


def owner(label):
    return "src" if label in ("shadowRecord", "physical") else "d"


def argument(name, kind, oid, *, alias="d", depth=0, column=None, result=16, stock=None):
    schema = "pg_catalog" if stock else None
    return dict(name=name, schema=schema or "public", callSchema=schema, searchPath=["pg_catalog", "public"],
                kind="function", stockOid=stock, inputOid=25 if stock == 1283 else 2283, resultOid=result,
                argumentOid=oid, relationAlias=alias, correlationDepth=depth, argumentKind=kind, columnName=column)


def trace(attr, label, native):
    alias, depth = owner(label), int(label == "outerRecord")
    if is_retained(label):
        physical = matrix.binding("anyelement", ["public"], "sys_score", attr, None, native)
        witness, = physical["visibleSystemCalls"]
        return dict(visibleRoutines=[], visibleSystemCalls=[dict(witness, relationAlias=alias, correlationDepth=depth)])

    entries = ([argument("sys_score", "column", 23, column=attr)] if label in COLUMNS else
               [argument(attr, "record", 2249, alias=alias, depth=depth),
                argument("sys_score", "result", 16, alias=alias, depth=depth)])
    return dict(visibleRoutines=[], visibleArgumentCalls=entries)


def verify(row, label, native, expected):
    doc = row["static"]
    visible = {k: v for k, v in doc.items() if k.startswith("visible")}
    name = {"negative": "?column?", "directRecord": "sys_score"}.get(label, "exists")
    require(native == ("00000", [(name, 16)]) and doc["profile"] == PROFILE
            and doc["status"] == "valid" and doc["assurance"] == "declarative"
            and doc["evidence"] == "declarative-derivation" and doc["typePrecision"] == "exact"
            and doc.get("externalConditions") and doc["catalogUnchanged"] and "diagnostic" not in doc
            and doc["outputColumns"] == [dict(name=name, type="bool", nullable=label == "directRecord")]
            and doc["outputCollations"] == [None] and visible == expected,
            (row["source"], native, expected, doc))


def check_prior(previous, rows, items):
    reasons = Counter()
    for (_, label, sql), old, row in zip(items, previous, rows, strict=True):
        doc = old["static"]
        require(old["ast"] == row["ast"] and old["canonical"] == row["canonical"], ("changed syntax", sql))
        if is_retained(label):
            require(doc == row["static"] and doc["status"] == "valid", ("changed physical call", sql, doc))
        else:
            require(doc["status"] == "unsupported" and doc["evidence"] == "none" and "outputColumns" not in doc,
                    ("unexpected prior decision", sql, doc))
            reasons[doc["diagnostic"]["code"]] += 1
    require(reasons == REASONS and fingerprint([row["static"] for row in previous]) == BEFORE,
            ("changed notation baseline", reasons))


def setup(db):
    require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
    db.execute("SET LOCAL search_path TO public")
    db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
    db.execute("INSERT INTO public.measurements VALUES (1,true),(2,false)")
    return calls.table_snapshot(db)


def install(db):
    apps = matrix.install(db, "anyelement", matrix.definitions("anyelement"))
    for ddl in scopes.extra_functions():
        db.execute(ddl)
    names = dict(db.execute("""
        SELECT proname, oid FROM pg_catalog.pg_proc
         WHERE pronamespace='public'::regnamespace AND prokind='f'
           AND proargtypes::oid[] = '2283'::oidvector::oid[] AND prorettype=16
           AND pronargdefaults=0 AND provariadic=0 AND NOT proretset""").fetchall())
    effective, = db.execute("SELECT current_schemas(true)").fetchone()
    require(effective == ["pg_catalog", "public"] and set(names) == set(apps) | set(calls.TYPES)
            and apps.items() <= names.items(), (effective, names))
    return names


# Outer routine, field, field type, optional stock OID, projected collation and value.
COLLATION_CASES = (
    ("gname", "ctid", 16, None, "C", "x"),
    ("gtext", "xmax", 19, None, "C", "x"),
    ("gtext", "ctid", 16, None, "default", "x"),
    ("quote_literal", "tableoid", 25, 1283, "default", "'x'"),
    ("quote_literal", "ctid", 16, 1285, "default", "'true'"),
)


def collation_inventory(table):
    definitions = [
        f"CREATE FUNCTION public.{name}(anyelement) RETURNS {ty} LANGUAGE SQL AS $$ SELECT {body} $$"
        for name, ty, body in (("gname", "name", "'x'::name"), ("gtext", "text", "'x'::text"),
                              ("ctid", "boolean", "true"), ("xmax", "name", "'x'::name"),
                              ("tableoid", "text", "'x'::text"))]
    ctx = dict(tables=[table], routineRegistry=dict(searchPath=["public"], definitions=definitions))
    for name, attr, _, stock, _, _ in COLLATION_CASES:
        expr = ("pg_catalog." if stock else "") + f"{name}(d.{attr})" + ("::text" if name == "gname" else "")
        yield ctx, f"SELECT {expr} AS v FROM {scopes.SRC} CROSS JOIN {scopes.DERIVED}"


def collation_controls(db, binary, tmp, table):
    """Follow a name collation through a cast or a second routine call."""
    items = list(collation_inventory(table))
    ctx = items[0][0]
    for ddl in ctx["routineRegistry"]["definitions"]:
        db.execute(ddl)
    names = dict(db.execute("""
        SELECT proname, oid FROM pg_catalog.pg_proc
         WHERE pronamespace='public'::regnamespace AND proargtypes::oid[]='2283'::oidvector::oid[]"""))
    catalog = tmp / "collations.json"
    rows = calls.replay(binary, catalog, ctx, [sql for _, sql in items])
    for (name, attr, oid, stock, collation, value), row in zip(COLLATION_CASES, rows, strict=True):
        inner = argument(attr, "record", 2249, result=oid)
        result = argument(name, "result", oid, result=19 if name == "gname" else 25, stock=stock)
        doc = row["static"]
        require(doc["profile"] == PROFILE and doc["status"] == "valid" and doc["assurance"] == "declarative"
                and doc["evidence"] == "declarative-derivation" and doc["typePrecision"] == "exact"
                and doc["outputColumns"] == [dict(name="v", type="text", nullable=True)]
                and doc["outputCollations"] == [collation] and doc["visibleArgumentCalls"] == [inner, result]
                and doc["visibleRoutines"] == [] and "visibleSystemCalls" not in doc, (row["source"], doc))
        # PostgreSQL stores the name-to-text cast as a separate function.
        procs = ([406] if name == "gname" else []) + [stock or names[name], names[attr]]
        for sql in (row["source"], row["canonical"]):
            require(calls.observe(db, sql) == ("00000", [("v", 25)]), sql)
            with db.transaction(force_rollback=True):
                db.execute("CREATE TEMP VIEW observed AS " + sql)
                tree, = db.execute("""
                    SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
                     WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
                fields = db.execute("""
                    SELECT attname, atttypid, collname FROM pg_catalog.pg_attribute
                      JOIN pg_catalog.pg_collation c ON c.oid=attcollation
                     WHERE attrelid='pg_temp.observed'::regclass AND attnum>0""").fetchall()
                observed = db.execute("SELECT v FROM observed").fetchall()
                require([int(n) for n in re.findall(r":funcid (\d+)", tree)] == procs
                        and fields == [("v", 25, collation)] and observed == [(value,), (value,)],
                        (sql, fields, observed, procs))
        matrix.tiers(binary, catalog, row)
    ids = sorted({key(ctx, sql) for ctx, sql in items})
    require(len(ids) == len(rows) == 5 and fingerprint(ids) == COLLATIONS, ("changed collation controls", ids))
    return dict(contexts=len(ids), contextsSha256=COLLATIONS, reportsSha256=fingerprint([r["static"] for r in rows]),
                typedChecks=2*len(ids), nativeChecks=2*len(ids), viewChecks=2*len(ids), rowChecks=2*len(ids),
                assuranceChecks=4*len(ids))


def precedence(db, names):
    """Native-only contrasts. Function notation can bind a different input."""
    composite, = db.execute("SELECT 'public.measurements'::regtype::oid").fetchone()
    observations = []
    # The first expression is a qualified column reference. The second
    # performs explicit routine lookup, resolving bare d as a column first.
    for source, field, argument in (
        ("(SELECT 1 AS d) AS d", (0, 2249), (1, 23)),
        ("(SELECT 1 AS ctid) AS d", (1, 23), (0, 2249)),
        ("public.measurements AS d", (-1, 27), (0, composite)),
        ("(SELECT 1 AS ctid, 2 AS ctid) AS d", None, (0, 2249)),
    ):
        for expr, expected in (("d.ctid", field), ("ctid(d)", argument)):
            sql = f"SELECT sys_score({expr}) AS v FROM {source}"
            native = calls.observe(db, sql)
            if expected is None:
                require(native == ("42702", []), (sql, native))
                observations.append((sql, native))
                continue
            require(native == ("00000", [("v", 16)]), (sql, native))
            with db.transaction(force_rollback=True):
                db.execute("CREATE TEMP VIEW observed AS " + sql)
                tree, = db.execute("""
                    SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
                    WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
                rows = db.execute("SELECT v FROM observed").fetchall()
            attno, oid = expected
            functions = ["sys_score", "ctid"] if expr == "ctid(d)" or attno == 0 else ["sys_score"]
            procs = [int(n) for n in re.findall(r":funcid (\d+)", tree)]
            variables = [tuple(map(int, v)) for v in re.findall(r":varattno (-?\d+) :vartype (\d+)", tree)]
            require(procs == [names[f] for f in functions] and variables == [expected]
                    and rows == [(True,)] * (2 if source.startswith("public.") else 1),
                    (sql, procs, variables, rows))
            observations.append((sql, native, functions, attno, "public.measurements" if oid == composite else oid, rows))
    return observations


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(digest(BASE) == BASE_SHA and (not prior or digest(prior) == PRIOR), "unexpected notation predecessor")
    base = json.loads(BASE.read_bytes())
    control = base["notationControls"]
    require(base["binarySha256"] == PRIOR and control["reportsSha256"] == BEFORE
            and control["contextsSha256"] == CONTEXTS and control["accepted"] == 6 and control["deferred"] == 42,
            "changed archived controls")
    inputs, native, views, traces, equivalents, kept = [], [], [], [], [], []
    resolved, retained, forms = Counter(), Counter(), {}
    catalog = tmp / "notation.json"
    with calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        table = setup(db)
        with db.transaction(force_rollback=True):
            collations = collation_controls(db, binary, tmp, table)
        names = install(db)
        (schema, ctx, items), = batches(table)
        require(ctx["tables"] == [table] and ctx["routineRegistry"] == dict(searchPath=["public"],
                definitions=matrix.definitions("anyelement") + scopes.extra_functions()), "changed supplied catalog")
        texts = [sql for _, _, sql in items]
        rows = calls.replay(binary, catalog, ctx, texts)
        if prior:
            check_prior(calls.replay(prior, catalog, ctx, texts), rows, items)
        for (attr, label, sql), row in zip(items, rows, strict=True):
            inputs.append((key(ctx, sql), schema, attr, label, sql))
            spellings = sql, row["canonical"]
            left, right = [calls.observe(db, q) for q in spellings]
            require(left == right and left[0] == state(schema, label), (sql, left, right))
            a, b = [scopes.control_view(db, q, attr, label, names) for q in spellings]
            require(a == b, ("changed view on rendering", sql, a, b))
            if label in RECORDS:
                # Only these 30 inputs have a whole-row fallback and no
                # conflicting column named after the relation itself.
                alias = owner(label)
                explicit = sql.replace(f"{alias}.{attr}", f"{attr}({alias})")
                require(explicit != sql and calls.observe(db, explicit) == left
                        and scopes.control_view(db, explicit, attr, label, names) == a,
                        ("unequal computed field and explicit call", sql, explicit))
                equivalents.append((explicit, left, a))
            expected = trace(attr, label, left)
            verify(row, label, left, expected)
            native.append(left)
            views.append(a)
            traces.append(expected)
            if is_retained(label):
                kept.append(row["static"])
                retained[left[0]] += 1
            else:
                resolved[left[0]] += 1
            forms.setdefault(label, Counter())[row["static"]["status"]] += 1
        contrasts = precedence(db, names)
    ids = sorted({r[0] for r in inputs})
    size = len(inputs)
    syntax = [(row["ast"], row["canonical"]) for row in rows]
    hashes = tuple(map(fingerprint, [ids, inputs, syntax, native, views, traces, kept, equivalents, contrasts]))
    require(len(ids) == len(set(texts)) == size == 48 and resolved == {"00000": 42}
            and retained == {"00000": 6} and resolved + retained == STATES
            and len(equivalents) == 30 and len(contrasts) == 8
            and hashes == (CONTEXTS, SOURCES, SYNTAX, NATIVE, VIEWS, BINDINGS, RETAINED, EQUIVALENTS, PRECEDENCE),
            ("changed notation observations", hashes, resolved, retained))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda row: matrix.tiers(binary, catalog, row), rows):
            pass
    require(start == digest(binary) and pg == digest(bins / "postgres") and (not prior or digest(prior) == PRIOR),
            "changed executable during notation replay")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                baselineSha256=BASE_SHA, driverSha256=digest(Path(__file__)),
                scopeDriverSha256=digest(Path(scopes.__file__)), listDriverSha256=digest(Path(scopes.lists.__file__)),
                matrixDriverSha256=digest(Path(matrix.__file__)), sharedDriverSha256=digest(Path(calls.__file__)),
                contexts=size, contextsSha256=CONTEXTS, distinctSources=len(set(texts)), sourcesSha256=SOURCES,
                nativeSha256=NATIVE, syntaxSha256=SYNTAX, bindingsSha256=BINDINGS, viewsSha256=VIEWS,
                priorReportsSha256=BEFORE, retainedReportsSha256=RETAINED, priorReasons=REASONS,
                reportsSha256=fingerprint([row["static"] for row in rows]), byForm=forms,
                nativeStates=STATES, resolvedStates=resolved, retainedStates=retained, deferred=0,
                priorCanonicalStateDifferences=0, canonicalStateDifferences=0, typedChecks=2*size,
                nativeChecks=2*size, viewChecks=2*size, rowChecks=2*size, assuranceChecks=4*size,
                collationControls=collations,
                supplementalNative=dict(explicitCalls=len(equivalents), explicitCallsSha256=EQUIVALENTS,
                                        precedenceChecks=len(contrasts), precedenceSha256=PRECEDENCE))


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
    print(result["contexts"], "field notation contexts,", result["resolvedStates"]["00000"], "new decisions")
