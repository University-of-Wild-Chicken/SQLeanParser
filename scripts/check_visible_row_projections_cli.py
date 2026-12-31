#!/usr/bin/env python3
"""Check function notation for exposed table columns against PostgreSQL 16.15.

For each stock name without a unary row binding, rename the first column
and inspect the actual Var in a view. Only pinned body examples execute,
on an empty table in transactions that roll back.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import generate_postgresql_row_stock as stock
from audit_visible_row_notation import inventory, observe
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_nominal_bodies_cli import body_contract
from check_visible_row_bodies_cli import observe_program, verify as verify_body, wrappers
from check_visible_scalar_catalog_cli import PROFILE
from check_visible_table_expressions_cli import table_snapshot

PRIOR = "90b21773db1e626f067585e4ab4a9a8f1ac37894a683076392a5e8fe20f5f199"
DDL = "CREATE FUNCTION public.abs(public.measurements) RETURNS text LANGUAGE SQL AS $$ SELECT NULL::text $$"
SAMPLE = {"abs", "avg", "lower", "max", "min", "pg_notify", "pg_advisory_xact_lock", "sum", "text"}
TABLE = "public.measurements AS m"
TYPES = {16: "bool", 20: "bigint", 21: "smallint", 23: "int32", 25: "text"}
RETAINED = {"stock", "qualified", "scalar", "application"}
# Inputs and their canonical representations are pinned before any body
# is registered. Retained controls also pin both direct assurance tiers.
PINS = {
    "plain": (
        "3eba2b1ed2bb9263c7dfe6e05309184a5741245bac0089cca704177a106fd230",
        "7dca82284a4a61a6188c6e576db9111744d48c781d61f79c6c222d52f2fc15fb",
        "3a3cf734be7cca0b0beb85ed26f49bbc17be71d5ca82c813ca2ef1d7770c9c30",
        "122d8fdbdae04c67673f1d63ba945c3feb492b66d0c9cd5e03df2fb6be253dc2"),
    "application": (
        "8f8e937e156ff9c65f86b17163f6b7271f1c0f02b45a1c3667426c304b44ae51",
        "6e5ac8299ba4a44351a19685c228150bec738c999b3380a5b035a994d8b22a6e",
        "b6578f34acac7f4a7a6fb0733db3dbef99532f564bf47b18845e7c56cf036346",
        "47229aeb4283a451af6eb9b4767e7cbc81605aec2da12388be31e465df2d89f9"),
}
NATIVE = {
    "plain": "6f3d0011a42aba5304d738d4bedb1e3f95884527df83ed1ce0de5a107dcffbfe",
    "application": "5165b9b1ddf54cfa0f95312d5cb795d57868115e6e1fffd3dcfa5c91b2f094fa",
}
REASONS = {"whole_row_reference": 2696, "pg_scalar_operands": 2698, "aggregate": 18, "backend_arguments": 4}


def programs(names):
    # kind, SQL, projected name, argument spelling, attribute number, output label
    for name in names:
        alias = name if name == "abs" else f'"{name}"'
        for arg in ("m", "m.*"):
            yield "inventory", f'SELECT "{name}"({arg}) AS v FROM {TABLE}({alias})', name, arg, 1, "v"
    for arg in ("m", "m.*"):
        for name, aliases, attnum in [("abs", "(abs)", 1), ("sum", "(sum)", 1), ("lower", "(i,flag,lower)", 3),
                                      ("text", "(text)", 1), ("x", "(i,x)", 2), ("custom_name", "(custom_name)", 1),
                                      ("n", "", 4), ("abs", "(abs,abs)", None)]:
            call = f"{name}({arg})"
            yield "projection", f"SELECT {call} FROM {TABLE}{aliases}", name, arg, attnum, name
            if name in ("abs", "lower", "x", "sum"):
                query = f"SELECT {call}::text AS v FROM {TABLE}{aliases}"
                for kind, sql in wrappers(query, True):
                    yield kind, sql, name, arg, attnum, "v"
        for kind, name, aliases in [("stock", "count", "(count)"), ("qualified", "pg_catalog.abs", "(abs)"),
                                    ("application", "abs", "(abs)")]:
            yield kind, f"SELECT {name}({arg}) FROM {TABLE}{aliases}", name, arg, 0, name
    yield "projection", "SELECT label(public.measurements.*) FROM public.measurements", "label", "public.measurements.*", 3, "label"
    yield "projection", f"SELECT abs(m.*) FROM {TABLE}(m,abs)", "abs", "m.*", 2, "abs"
    yield "scalar", f"SELECT abs(m) FROM {TABLE}(m,abs)", "abs", "m", 1, "abs"


def replay(binary, path, context, cases, syntax):
    rows = typed(binary, path, [p[1] for p in cases], context)
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == syntax, "changed projection syntax")
    printed = typed(binary, path, [r["canonical"] for r in rows], context)
    for (_, sql, *_), a, b in zip(cases, rows, printed, strict=True):
        require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                and a["ast"] == b["ast"] and a["canonical"] == b["canonical"]
                and body_contract(a["static"]) == body_contract(b["static"]), ("round trip", sql))
    return list(zip(rows, printed, strict=True))


def field(name, arg, attnum):
    evidence = dict(name=name, qualifier="m", callSchema=None, argument="row" if arg == "m" else "star")
    if arg == "public.measurements.*":
        evidence.update(qualifier="measurements", sourceSchema="public")
    evidence.update(dict(attnum=attnum) if attnum else dict(candidates=2))
    return [evidence]


def native_query(db, sql, params, state, row_oid, ids):
    kind, _, _, _, attnum, label = params
    if state != "00000":
        require(observe(db, sql) == (state, []), sql)
        return None
    result = {"stock": 20, "application": 25}.get(kind) or (0, 23, 16, 25, 21)[attnum]
    require(observe(db, sql) == (state, [(label, result)]), sql)
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW projected AS " + sql)
        tree, coll = db.execute("""
            SELECT r.ev_action::text, c.collname FROM pg_catalog.pg_rewrite r
              JOIN pg_catalog.pg_attribute a ON a.attrelid=r.ev_class AND a.attnum=1
              LEFT JOIN pg_catalog.pg_collation c ON a.attcollation=c.oid
             WHERE r.ev_class='pg_temp.projected'::regclass AND r.rulename='_RETURN'""").fetchone()
        calls = [int(i) for i in re.findall(r":(?:funcid|aggfnoid) (\d+)", tree)]
        variables = re.findall(r":varattno (\d+) :vartype (\d+) ", tree)
        require(calls == ([ids[kind]] if kind in ids else [])
                and variables == [(str(attnum), str(result if attnum else row_oid))], (sql, calls, variables))
    require(coll == ("default" if result == 25 else None), (sql, coll))
    return dict(name=label, type=TYPES[result], nullable=True), coll


def verify_query(sql, state, result, report):
    if state != "00000":
        require(report["status"] == "invalid" and report["evidence"] == "none"
                and report["diagnostic"]["code"] == "postgresql." + state
                and not {"outputColumns", "outputCollations"}.intersection(report), (sql, report))
    else:
        column, coll = result
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation"
                and report["typePrecision"] == "exact" and "diagnostic" not in report
                and report["outputColumns"] == [column] and report["outputCollations"] == [coll], (sql, report))


def run(binary, bins, path, prior):
    start = digest(binary)
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    routines, _, choices = stock.inventory()
    states, bodies, controls, receipts = Counter(), Counter(), Counter(), {}
    assurance = views = 0
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path TO public")
        require(db.info.server_version == 160015 and db.execute("""
            SELECT current_schemas(true), current_setting('check_function_bodies'), count(*)
            FROM pg_catalog.pg_proc WHERE pronamespace='public'::regnamespace
        """).fetchone() == (["pg_catalog", "public"], "on", 0), "expected fresh PostgreSQL 16.15")
        stock.validate_catalog(db, routines)
        row_oid, _, _ = stock.validate_row(db)
        names = sorted(set(inventory(db)) - set(choices))
        require(len(names) == 2654 and SAMPLE <= set(names), "stock inventory")
        ids = dict(stock=choices["count"]["oid"], scalar=db.execute("SELECT 'abs(int)'::regprocedure::oid").fetchone()[0])
        for mode, (sources, syntax, before, preserved) in PINS.items():
            application = mode == "application"
            context = dict(tables=[table_snapshot(db)],
                           routineRegistry=dict(searchPath=["public"], definitions=[DDL] if application else []))
            cases = [p for p in programs(names) if (p[0] == "application") == application]
            require(fingerprint([context, cases]) == sources, "projection inputs changed")
            if application:
                db.execute(DDL)
                ids[mode] = db.execute("SELECT 'public.abs(public.measurements)'::regprocedure::oid").fetchone()[0]
            if prior:
                old = replay(prior, path, context, cases, syntax)
                require(fingerprint([(a["static"], b["static"]) for a, b in old]) == before, "prior reports")
                pending = [body_contract(a["static"]) for (a, _), p in zip(old, cases, strict=True)
                           if p[0] not in RETAINED]
                require(all(a["status"] == "unsupported" for a in pending)
                        and Counter(a["diagnostic"]["code"] for a in pending) == ({} if application else REASONS),
                        "prior deferrals")
            rows = replay(binary, path, context, cases, syntax)
            retained, reports, native = [], [], []
            for params, (a, b) in zip(cases, rows, strict=True):
                kind, source, name, arg, attnum, _ = params
                body = kind not in RETAINED | {"inventory", "projection"}
                state = "42883" if kind == "qualified" else "42702" if attnum is None else "00000"
                (controls if kind in RETAINED else states)[state] += 1
                if body:
                    bodies[kind + "/" + state] += 1
                pair = []
                for row, sql in ((a, source), (b, a["canonical"])):
                    doc = body_contract(row["static"])
                    checked = None
                    if kind != "inventory" or name in SAMPLE:
                        require(direct(binary, path, sql, "contract") == doc, sql)
                        checked = direct(binary, path, sql, "checked")
                        assurance += 2
                    if kind in RETAINED:
                        require("visibleRowProjections" not in doc, (sql, doc))
                    else:
                        require(doc["profile"] == PROFILE and doc["externalConditions"]
                                and doc["assurance"] == "declarative" and doc["visibleRoutines"] == []
                                and doc["visibleRowProjections"] == field(name, arg, attnum)
                                and not {"visibleRowFields", "visibleMissing", "visibleAmbiguity"}.intersection(doc),
                                (sql, doc))
                    if body:
                        expected = ("00000", state) if kind.startswith("plpgsql") else (state, None)
                        actual = observe_program(db, kind, sql)
                        require(actual == expected, (sql, actual, expected))
                        native.append(actual)
                        verify_body(kind, (state, [], []), row, doc, checked, registered=True)
                    else:
                        result = native_query(db, sql, params, state, row_oid, ids)
                        native.append((state, result))
                        verify_query(sql, state, result, doc)
                        views += int(state == "00000")
                        if checked and kind not in RETAINED:
                            expected = dict(doc, assurance="executable", status="rejected")
                            if state == "00000":
                                expected.update(status="checked", evidence="checker-acceptance", typePrecision="family")
                            require(checked == expected, (sql, checked))
                    pair.append((doc, checked))
                    reports.append((row["static"], checked))
                require(pair[0] == pair[1], ("tier round trip", source))
                if kind in RETAINED:
                    retained.append(pair[0])
            require(fingerprint(native) == NATIVE[mode] and fingerprint(retained) == preserved, "control drift")
            receipts[mode] = dict(contexts=len(cases), sourcesSha256=sources, syntaxSha256=syntax,
                                  priorReportsSha256=before, reportsSha256=fingerprint(reports),
                                  nativeSha256=NATIVE[mode], retainedSha256=preserved)
    require(states == {"00000": 5396, "42702": 20} and controls == {"00000": 5, "42883": 2}, (states, controls))
    require(digest(binary) == start and (not prior or digest(prior) == PRIOR), "parser changed")
    total = sum(states.values()) + sum(controls.values())
    return dict(serverVersion=160015, postgresSha256=digest(bins / "postgres"), driverSha256=digest(Path(__file__)),
                binarySha256=start, priorBinarySha256=PRIOR, contexts=total, inventoryContexts=2*len(names),
                profiles=receipts, priorReasons=REASONS, resolvedStates=states, retainedStates=controls, deferred=0,
                stages=bodies, typedChecks=2*total, nativeChecks=2*total, viewChecks=views, assuranceChecks=assurance)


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
    print(report["contexts"], "column projection contexts", report["resolvedStates"], report["retainedStates"])
