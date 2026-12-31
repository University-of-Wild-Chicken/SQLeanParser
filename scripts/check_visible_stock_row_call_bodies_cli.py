#!/usr/bin/env python3
"""Check unary calls on a table row through nine SQL and PL/pgSQL forms.

Pin the source and canonical scripts before native registration. PL/pgSQL
also reaches first use on the empty table. Every installation rolls back.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_visible_stock_row_calls as audit
import generate_postgresql_row_stock as stock
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_nominal_bodies_cli import body_contract
from check_visible_row_bodies_cli import observe_program, row_field, verify, wrappers
from check_visible_stock_row_calls_cli import BASE, BASE_SHA
from check_visible_table_expressions_cli import table_snapshot

SOURCES = "2a3f1da06d39f73fb55f4ef1e21ac4d5e68e2b96b4af83a68a71ed7294184de0"
SYNTAX = "8fdab1f710061e163d35da9c5badfca6247bded74aad2b9b94ff729885b95fd7"
BEFORE = "4b0db7e4976ad9d6144acfcf965b635150d682dd9c201c9ae800614185d1d5ad"
NATIVE = "cf8ba910672e4b095fd4dbad1b0b49e7748c029ccd6aa9e176eb8fb283be0dbe"
REASONS = {"aggregate": 18, "whole_row_reference": 711, "pg_scalar_operands": 711}


def replay(binary, path, context, items):
    sources = [p[3] for p in items]
    rows = typed(binary, path, sources, context)
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "changed body syntax")
    printed = typed(binary, path, [r["canonical"] for r in rows], context)
    for sql, a, b in zip(sources, rows, printed, strict=True):
        require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                and a["ast"] == b["ast"] and a["canonical"] == b["canonical"]
                and body_contract(a["static"]) == body_contract(b["static"]), ("body round trip", sql))
    return rows, printed


def predecessor(binary, path, context, items):
    rows, printed = replay(binary, path, context, items)
    reports = [(a["static"], b["static"]) for a, b in zip(rows, printed, strict=True)]
    require(fingerprint(reports) == BEFORE, "changed predecessor decisions")
    reasons = Counter()
    for row in rows:
        body = body_contract(row["static"])
        require(body["status"] == "unsupported", (row["source"], body))
        reasons[body["diagnostic"]["code"]] += 1
    require(reasons == REASONS, reasons)


def run(binary, bins, path, prior):
    start = digest(binary)
    require(digest(BASE) == BASE_SHA, "changed stock call baseline")
    base = json.loads(BASE.read_bytes())
    context = base["context"]
    routines, _, choices = stock.inventory()
    # All result types can be consumed in text-returning functions using
    # an explicit cast. The uncast projections have their own query gate.
    items = [(expr, name, kind, sql) for expr, name, cast in audit.programs(choices) if cast
             for kind, sql in wrappers(audit.TEMPLATE.format(expr), True)]
    require(len(items) == len({p[3] for p in items}) == 1440 and fingerprint([context, items]) == SOURCES,
            "unexpected body inventory")
    if prior:
        require(digest(prior) == base["binarySha256"], "unexpected predecessor")
        predecessor(prior, path, context, items)
    rows, printed = replay(binary, path, context, items)
    states, stages, native, reports = Counter(), Counter(), [], []
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path TO public")
        require(db.info.server_version == 160015 and db.execute("""
            SELECT current_schemas(true), current_setting('check_function_bodies'), count(*)
            FROM pg_catalog.pg_proc WHERE pronamespace='public'::regnamespace
        """).fetchone() == (["pg_catalog", "public"], "on", 0), "expected fresh PostgreSQL 16.15")
        stock.validate_catalog(db, routines)
        stock.validate_row(db)
        require(context == dict(tables=[table_snapshot(db)], routineRegistry=dict(searchPath=["public"], definitions=[]))
                and db.execute("SELECT count(*) FROM public.measurements").fetchone() == (0,), context)
        for item, a, b in zip(items, rows, printed, strict=True):
            expr, name, kind, source = item
            state = base["cases"][expr]["native"]["sqlstate"]
            field = dict(row_field(name, choices[name]), argument="star" if ".*)" in expr else "row",
                         callSchema="pg_catalog" if expr.startswith("pg_catalog.") else None)
            expected = ("00000", state) if kind.startswith("plpgsql") else (state, None)
            for row, sql in ((a, source), (b, a["canonical"])):
                result = observe_program(db, kind, sql)
                require(result == expected, (kind, sql, result, expected))
                native.append(result)
                contract = direct(binary, path, sql, "contract")
                checked = direct(binary, path, sql, "checked")
                verify(kind, (state, [], [field]), row, contract, checked, registered=True)
                reports.append((row["static"], contract, checked))
            states[state] += 1
            stages[kind + "/" + state] += 1
    require(fingerprint(native) == NATIVE and states == {"00000": 1116, "42809": 324}, (states, stages))
    require(start == digest(binary) and (not prior or digest(prior) == base["binarySha256"]), "parser changed")
    total = len(items)
    return dict(serverVersion=160015, postgresSha256=digest(bins / "postgres"), driverSha256=digest(Path(__file__)),
                binarySha256=start, priorBinarySha256=base["binarySha256"], baselineSha256=BASE_SHA,
                sourcesSha256=SOURCES, syntaxSha256=SYNTAX, nativeSha256=NATIVE, priorReportsSha256=BEFORE,
                reportsSha256=fingerprint(reports), contexts=total, priorReasons=REASONS, stages=stages,
                resolvedValid=states["00000"], resolvedInvalid=states["42809"], deferred=0,
                typedChecks=2*total, nativeChecks=len(native), assuranceChecks=4*total)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args.binary, args.local_bin, Path(tmp) / "schema.json", args.prior_binary)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "stock row calls in SQL and PL/pgSQL bodies", report["stages"])
