#!/usr/bin/env python3
"""Verify stock unary calls on table rows against PostgreSQL 16.15.

Match the pinned deferred population and check both public assurance tiers.
Parse/Describe and stored view trees reveal binding without running the calls.
Keep application overloads and shadowed range names in separate controls.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_visible_stock_row_calls as audit
import generate_postgresql_row_stock as stock
from audit_visible_row_notation import observe
from check_assurance_cli import EXE, ROOT
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_nominal_fields_cli import sources
from check_visible_row_fields_cli import lookup
from check_visible_row_results_cli import probe, verify
from check_visible_table_expressions_cli import replay, table_snapshot

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-29-composite-calls/stock-call-boundary.json"
BASE_SHA = "6ef7ae90eaaa0df41ba90e9af82fdf1fb46ce16f5b7142f346454f7dcc902687"
DDL = [
    "CREATE FUNCTION public.array_agg(public.measurements) RETURNS integer LANGUAGE SQL AS $$ SELECT 1 $$",
    "CREATE FUNCTION public.pg_column_size(public.readings) RETURNS integer LANGUAGE SQL AS $$ SELECT 2 $$",
]
CONTROLS = {
    "exact": "SELECT array_agg(m.*) AS v FROM public.measurements AS m",
    "qualified": "SELECT pg_catalog.array_agg(m.*) AS v FROM public.measurements AS m",
    "otherTable": "SELECT pg_column_size(m) AS v FROM public.measurements AS m",
    "sameTable": "SELECT pg_column_size(m) AS v FROM public.readings AS m",
    "sourceSchema": "SELECT pg_catalog.pg_typeof(public.measurements.*) AS v FROM public.measurements",
    "column": "SELECT count(m) AS v FROM public.measurements AS m(m,flag,label,n)",
    "star": "SELECT count(m.*) AS v FROM public.measurements AS m(m,flag,label,n)",
    "calledColumn": "SELECT count(m) AS v FROM public.measurements AS m(count,flag,label,n)",
    "systemStar": "SELECT count(ctid.*) AS v FROM public.measurements AS ctid",
    "group": "SELECT count(m.*), m.i FROM public.measurements AS m",
    "where": "SELECT m.i FROM public.measurements AS m WHERE count(m.*) > 0",
    "missing": "SELECT public.count(m.*) AS v FROM public.measurements AS m",
}
CONTROL_SOURCES = "681ce74e8562419b38172962b1659b775d4b1011dbf95a1b9a258eff2f946905"
CONTROL_PRIOR = "4a8827a742c247f2d65d358a4392574beb4063dcb76a26fff1c3b9e3f1503583"
RETAINED = {"exact", "sameTable", "column"}
RETAINED_SHA = "2b158d89bc0a00f11a0b5886bf4600ba6b13e4aa79c132103bfc58f876340a1a"
CONTROL_SYNTAX = "e8814a411b7fb70d8c341b2e92043f56b9046f7d7bb1ac09e0cb98a85bc0f685"


def text_collation(db, sql):
    # Inspect the outer text column, including casts of polymorphic results.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW as_text AS " + sql)
        label, = db.execute("""
            SELECT c.collname FROM pg_catalog.pg_attribute a
              JOIN pg_catalog.pg_collation c ON a.attcollation=c.oid
             WHERE attrelid='pg_temp.as_text'::regclass AND attnum=1 AND atttypid=25""").fetchone()
        return label


def check_stock(db, binary, path, base, prior):
    routines, _, choices = stock.inventory()
    stock.validate_catalog(db, routines)
    row, array, _ = stock.validate_row(db)
    context = dict(tables=[table_snapshot(db)], routineRegistry=dict(searchPath=["public"], definitions=[]))
    programs = list(audit.programs(choices))
    items = {expr: audit.TEMPLATE.format(expr) for expr, _, _ in programs}
    require(context == base["context"] and fingerprint(list(items.values())) == base["sourcesSha256"]
            and fingerprint(choices) == base["inventorySha256"] and len(items) == 320
            and base["outcomes"] == {"deferred": 320}, "changed stock call population")
    canonical, reports = replay(binary, path, context, items, base["syntaxSha256"])
    if prior:
        for spelling in (items, canonical):
            old = typed(prior, path, list(spelling.values()), context)
            require(fingerprint([(r["ast"], r["canonical"]) for r in old]) == base["syntaxSha256"]
                    and fingerprint([r["static"] for r in old]) == base["reportsSha256"],
                    "changed baseline reports")
    facts = lookup(db)
    observed = {}
    collation_checks = 0
    for index, (expr, name, cast) in enumerate(programs):
        candidate = choices[name]
        evidence = dict(facts[candidate["oid"]], qualifier="m", argument="star" if ".*)" in expr else "row",
                        callSchema="pg_catalog" if expr.startswith("pg_catalog.") else None)
        collation = None
        for spelling in (items, canonical):
            observation = audit.native(db, spelling[expr], name, candidate, cast, row, array)
            require(observation == base["cases"][expr]["native"], (expr, observation))
            if observation.get("type") == "text":
                collation = text_collation(db, spelling[expr])
                require(collation == "default", (expr, collation))
                collation_checks += 1
        observed[expr] = observation
        verify("table", "stock", expr, reports[2 * index], dict(observation, field=evidence, collation=collation))
    states = Counter(v["sqlstate"] for v in observed.values())
    require(states == {"00000": 248, "42809": 72} and fingerprint(observed) == base["nativeSha256"], states)
    return dict(names=len(choices), contexts=len(items), resolvedStates=states, syntaxSha256=base["syntaxSha256"],
                sourcesSha256=base["sourcesSha256"], nativeSha256=base["nativeSha256"],
                priorReportsSha256=base["reportsSha256"], reportsSha256=fingerprint(reports),
                viewChecks=2*states["00000"], collationChecks=collation_checks)


def controls(db, binary, path, prior):
    require(fingerprint([DDL, CONTROLS]) == CONTROL_SOURCES, "changed lookup controls")
    table = table_snapshot(db)
    db.execute("CREATE TABLE public.readings (LIKE public.measurements)")
    for sql in DDL:
        db.execute(sql)
    context = dict(tables=[table, dict(table, name="readings")],
                   routineRegistry=dict(searchPath=["public"], definitions=DDL))
    canonical, reports = replay(binary, path, context, CONTROLS, CONTROL_SYNTAX)
    if prior:
        previous, before = replay(prior, path, context, CONTROLS, CONTROL_SYNTAX)
        require(previous == canonical and fingerprint(before) == CONTROL_PRIOR
                and all(old[1]["status"] == "unsupported" for key, old in zip(CONTROLS, before[::2], strict=True)
                        if key not in RETAINED), "changed control baseline")
    # Pin the original declarative result for count(column). Its executable
    # result is now checked separately against the same aggregate output.
    retained = {k: (v[:2] if k == "column" else v)
                for k, v in zip(CONTROLS, reports[::2], strict=True) if k in RETAINED}
    require(fingerprint(retained) == RETAINED_SHA, "an existing decision changed")
    ids = sources(db, context["tables"])
    stocks = {fact["name"]: fact for fact in lookup(db).values()}
    named = db.execute("""
        SELECT oid, proname, proargtypes[0], prorettype FROM pg_catalog.pg_proc
         WHERE pronamespace='public'::regnamespace AND pronargs=1 AND prokind='f'""").fetchall()
    selected = {(name, arg): oid for oid, name, arg, ret in named if ret == 23}
    require(len(selected) == len(DDL), named)
    array = db.execute("SELECT typarray FROM pg_type WHERE oid=%s", (ids["measurements"],)).fetchone()[0]
    observations = {}
    for index, key in enumerate(CONTROLS):
        report = reports[2 * index]
        pair = CONTROLS[key], canonical[key]
        state, fields = observe(db, pair[0])
        require(observe(db, pair[1]) == (state, fields), ("control round trip", key))
        if key == "missing":
            missing = dict(name="count", qualifier="m", inputs=['"public"."measurements"'],
                           searchPath=["pg_catalog", "public"], variadicNotation=False,
                           callSchema="public", argument="star")
            require(state == "42883" and not fields and report[1]["status"] == "invalid"
                    and report[1]["diagnostic"]["code"] == "postgresql.42883"
                    and report[1]["visibleMissing"] == missing and "visibleRowFields" not in report[1]
                    and report[2] == dict(report[1], assurance="executable", status="rejected"), (key, report))
            observations[key] = dict(sqlstate=state)
            continue
        if key == "column":
            # Bare m binds the integer column in both assurance tiers.
            require(state == "00000" and fields == [("v", 20)] and "visibleRowFields" not in report[1]
                    and report[1]["status"] == "valid" and report[1]["profile"] == "sqlean-pg16-aggregate-v0.1"
                    and report[2] == dict(report[1], assurance="executable", status="checked",
                                          evidence="checker-acceptance", typePrecision="family"), (key, report))
            for sql in pair:
                with db.transaction(force_rollback=True):
                    db.execute("CREATE TEMP VIEW shadowed AS " + sql)
                    tree, = db.execute("""
                        SELECT ev_action::text FROM pg_catalog.pg_rewrite
                         WHERE ev_class='pg_temp.shadowed'::regclass AND rulename='_RETURN'""").fetchone()
                    require(":aggfnoid 2147 " in tree and ":varattno 1 :vartype 23 " in tree, key)
            observations[key] = dict(sqlstate=state, type="bigint", typeOid=20, argumentColumn=1)
            continue
        table_name = "readings" if key == "sameTable" else "measurements"
        row = ids[table_name]
        name = {"exact": "array_agg", "qualified": "array_agg", "sourceSchema": "pg_typeof",
                "otherTable": "pg_column_size", "sameTable": "pg_column_size"}.get(key, "count")
        oid = {"exact": 23, "qualified": array, "sourceSchema": 2206,
               "otherTable": 23, "sameTable": 23}.get(key, 20)
        if key in ("group", "where"):
            require(state == "42803" and not fields, (key, state, fields))
            # Project the aggregate alone to recover its binding before the grouping error.
            pair = ("SELECT count(m.*) AS v FROM public.measurements AS m",)
            require(observe(db, pair[0]) == ("00000", [("v", oid)]), key)
        else:
            require(state == "00000" and fields == [("v", oid)], (key, state, fields))
        if key in ("exact", "sameTable"):
            target = selected[name, row]
            fact = dict(name=name, kind="function", schema="public", stockOid=None, variadic=False,
                        searchPath=["pg_catalog", "public"], inputs=[f'"public"."{table_name}"'], result="integer")
        else:
            fact = stocks[name].copy()
            target = fact["stockOid"]
        for sql in pair:
            probe(db, sql, name, oid, row, dict(kind=fact["kind"], stockOid=target))
        fact.update(argument="star" if ".*)" in pair[0] else "row",
                    callSchema="pg_catalog" if "pg_catalog." in pair[0] else None,
                    qualifier={"sourceSchema": "measurements", "systemStar": "ctid"}.get(key, "m"))
        if key == "sourceSchema":
            fact["sourceSchema"] = "public"
        result = dict(sqlstate=state, field=fact, collation=None)
        if oid == array:
            result.update(type='"public"."measurements"[]',
                          typeIdentity=dict(schema="public", name="measurements", array=True))
        elif fields:
            result.update(type=audit.TYPES[oid], typeOid=oid)
        verify("table", "stock", key, report, result)
        observations[key] = result
    states = Counter(v["sqlstate"] for k, v in observations.items() if k not in RETAINED)
    require(states == {"00000": 6, "42803": 2, "42883": 1}
            and fingerprint(observations) == "97b755674c94a77fec769be0b410d4066ecd73afa4fb2aa8cc0fb654a43f7a44",
            ("changed native control bindings", states, fingerprint(observations)))
    return dict(context=context, statements=CONTROLS, contexts=len(CONTROLS), resolvedStates=states,
                retainedValid=3, deferred=0, observations=observations, nativeSha256=fingerprint(observations),
                sourcesSha256=CONTROL_SOURCES, syntaxSha256=CONTROL_SYNTAX, priorReportsSha256=CONTROL_PRIOR,
                reportsSha256=fingerprint(reports), witnessChecks=2, viewChecks=20)


def run(binary, bins, path, prior=None):
    start = digest(binary)
    require(digest(BASE) == BASE_SHA, "changed deferred population")
    base = json.loads(BASE.read_bytes())
    require(base["driverSha256"] == digest(Path(audit.__file__)), "changed predecessor audit driver")
    if prior:
        require(digest(prior) == base["binarySha256"], "unexpected predecessor")
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path TO public")
        require(db.execute("SELECT current_schemas(true), count(*) FROM pg_catalog.pg_proc "
                           "WHERE pronamespace='public'::regnamespace").fetchone() == (["pg_catalog", "public"], 0),
                "unexpected search path or public routines")
        stock_cases = check_stock(db, binary, path, base, prior)
        extra = controls(db, binary, path, prior)
    total = stock_cases["contexts"] + len(CONTROLS)
    require(start == digest(binary) and (not prior or digest(prior) == base["binarySha256"]), "changed binary")
    return dict(serverVersion=160015, binarySha256=start, priorBinarySha256=base["binarySha256"],
                postgresSha256=digest(bins / "postgres"), driverSha256=digest(Path(__file__)),
                baselineSha256=BASE_SHA, stock=stock_cases, controls=extra, contexts=total,
                resolvedValid=stock_cases["resolvedStates"]["00000"] + extra["resolvedStates"]["00000"],
                resolvedInvalid=stock_cases["resolvedStates"]["42809"] + extra["resolvedStates"]["42803"]
                + extra["resolvedStates"]["42883"],
                retainedValid=extra["retainedValid"], deferred=extra["deferred"],
                typedChecks=2*total, assuranceChecks=4*total, nativeChecks=2*total,
                viewChecks=stock_cases["viewChecks"] + extra["viewChecks"],
                collationChecks=stock_cases["collationChecks"], witnessChecks=extra["witnessChecks"])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--prior-binary", type=Path)
    p.add_argument("--report-json", type=Path)
    args = p.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args.binary, args.local_bin, Path(tmp) / "schema.json", args.prior_binary)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Stock calls", report["stock"]["resolvedStates"], "and", len(CONTROLS), "controls")
