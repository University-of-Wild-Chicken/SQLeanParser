#!/usr/bin/env python3
"""Audit calls on a table row with an empty application routine registry.

PostgreSQL 16.15 prepares and describes each statement. Temporary views
verify the selected routine and whole-row type, including the result before
an explicit text cast. The expressions are never executed. Only SQLSTATE
and the single output's label and type are compared to static decisions.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import generate_postgresql_row_stock as stock
from audit_visible_row_notation import observe
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_row_results_cli import TYPES, probe
from check_visible_table_expressions_cli import table_snapshot

TEMPLATE = "SELECT {} AS v FROM public.measurements AS m"


def programs(choices):
    for name in sorted(choices):
        for prefix in ("", "pg_catalog."):
            for arg in ("m", "m.*"):
                for cast in ("", "::text"):
                    yield f"{prefix}{name}({arg}){cast}", name, bool(cast)


def native(db, sql, name, fact, as_text, row, array):
    state, columns = observe(db, sql)
    kind = stock.KINDS[fact["kind"], fact["aggregate"]]
    if kind in ("ordered", "hypothetical", "window"):
        require(state == "42809" and not columns, (sql, state, columns))
        return dict(sqlstate=state)
    # Look up cluster-local OIDs from the table's pg_type row. Only the
    # portable schema/name/array identity goes into the saved receipt.
    concrete = {2283: row, 2277: array}.get(fact["declaredResult"], fact["declaredResult"])
    oid = 25 if as_text else concrete
    require(state == "00000" and columns == [("v", oid)], (sql, state, columns, oid))
    probe(db, sql, name, concrete, row, dict(kind=kind, stockOid=fact["oid"]))
    if oid in (row, array):
        identity = dict(schema="public", name="measurements", array=oid == array)
        label = '"public"."measurements"' + ("[]" if oid == array else "")
        return dict(sqlstate=state, type=label, typeIdentity=identity)
    return dict(sqlstate=state, type=TYPES[oid], typeOid=oid)


def compare(report, expected):
    if report["status"] == "unsupported":
        return "deferred"
    if expected["sqlstate"] != "00000":
        if report["status"] == "invalid" and report["diagnostic"]["code"] == "postgresql." + expected["sqlstate"]:
            return "rejected"
    elif report["status"] == "valid":
        columns = report["outputColumns"]
        if (len(columns) == 1 and columns[0]["name"] == "v" and columns[0]["type"] == expected["type"]
                and columns[0].get("typeIdentity") == expected.get("typeIdentity")):
            return "accepted"
    return "different"


def audit(binary, bins, path):
    start, postgres = digest(binary), digest(bins / "postgres")
    routines, _, choices = stock.inventory()
    items = list(programs(choices))
    sources = [TEMPLATE.format(expr) for expr, _, _ in items]
    require(len(choices) == 40 and len(set(sources)) == len(items) == 320, "changed stock call inputs")
    cases, differences = {}, {}
    outcomes, reasons, states = Counter(), Counter(), Counter()
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "PostgreSQL 16.15 required")
        db.execute("SET LOCAL search_path TO public")
        require(db.execute("SELECT current_schemas(true), count(*) FROM pg_catalog.pg_proc "
                           "WHERE pronamespace='public'::regnamespace").fetchone() == (["pg_catalog", "public"], 0),
                "unexpected path or public routines")
        stock.validate_catalog(db, routines)
        row, array, _ = stock.validate_row(db)
        context = dict(tables=[table_snapshot(db)], routineRegistry=dict(searchPath=["public"], definitions=[]))
        rows = typed(binary, path, sources, context)
        canonical = [r["canonical"] for r in rows]
        printed = typed(binary, path, canonical, context)
        for (expr, name, as_text), sql, a, b in zip(items, sources, rows, printed, strict=True):
            require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                    and all(a[k] == b[k] for k in ("ast", "canonical", "static")), ("round trip", sql))
            expected = native(db, sql, name, choices[name], as_text, row, array)
            require(native(db, a["canonical"], name, choices[name], as_text, row, array) == expected,
                    ("changed PostgreSQL observation", sql))
            report = a["static"]
            result = compare(report, expected)
            diagnostic = report.get("diagnostic", {}).get("code")
            cases[expr] = dict(native=expected, status=report["status"], diagnostic=diagnostic, outcome=result)
            states[expected["sqlstate"]] += 1
            outcomes[result] += 1
            if result == "deferred":
                reasons[diagnostic] += 1
            elif result == "different":
                differences[expr] = report
    require(digest(binary) == start and digest(bins / "postgres") == postgres, "executable changed")
    return dict(serverVersion=160015, postgresSha256=postgres, binarySha256=start, driverSha256=digest(Path(__file__)),
                context=context, template=TEMPLATE, names=len(choices), contexts=len(items), outcomes=outcomes,
                nativeStates=states, deferredReasons=reasons, typedChecks=2*len(items), nativeChecks=2*len(items),
                viewChecks=2*states["00000"], sourcesSha256=fingerprint(sources), inventorySha256=fingerprint(choices),
                syntaxSha256=fingerprint([(r["ast"], r["canonical"]) for r in rows]),
                reportsSha256=fingerprint([r["static"] for r in rows]),
                nativeSha256=fingerprint({expr: case["native"] for expr, case in cases.items()}),
                differences=differences, cases=cases)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--report-json", type=Path, required=True)
    args = p.parse_args()
    with TemporaryDirectory() as tmp:
        report = audit(args.binary, args.local_bin, Path(tmp) / "schema.json")
    args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "stock row calls", report["outcomes"], report["nativeStates"])
    require(not report["differences"], "stock row call disagreements")
