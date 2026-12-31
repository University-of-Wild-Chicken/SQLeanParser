#!/usr/bin/env python3
"""Check PostgreSQL 16.15 whole-row calls with no stock unary candidate.

Only prepare and describe. Some tested names normally have side effects.
The stock catalog is checked in full before taking its name complement.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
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
from check_visible_scalar_catalog_cli import PROFILE
from check_visible_table_expressions_cli import table_snapshot

PRIOR = "96b513c7c9d0283684dbbccb92d5ee5f3f8b32aa4b1d035bc1ecbd2f0b8f3f10"
CONTEXT = "9cbfbf44d5073ecc8248e9b50aee9af48dbb8004037a62764a2e54e564918254"
SOURCES = "ec7e76d9662d45f0c56d8fd6c7e7a054efe510bb55375d929550465bd552dd1e"
SYNTAX = "48ffc3efe3ef4048e5c4f3f1ec1c8b2e7aad2b1fdfb5a0b99619291c6f28a7c4"
BEFORE = "f5f616e621e73db856a222d72dbe6b6718f791712cf2fd04100730c05ca45ecb"
REASONS = {"whole_row_reference": 5304, "pg_scalar_operands": 5304, "backend_arguments": 8}
SAMPLE = {"abs", "pg_notify", "pg_advisory_xact_lock", "sum", "avg", "min", "max", "lower", "text"}


def programs(names):
    for prefix in ("", "pg_catalog."):
        for arg in ("m", "m.*"):
            for name in names:
                sql = f'SELECT {prefix}"{name}"({arg}) AS v FROM public.measurements AS m'
                evidence = dict(name=name, qualifier="m", inputs=['"public"."measurements"'],
                                searchPath=["pg_catalog", "public"], variadicNotation=False,
                                callSchema="pg_catalog" if prefix else None, argument="star" if arg == "m.*" else "row")
                yield sql, evidence


def replay(binary, path, context, sources):
    rows = typed(binary, path, sources, context)
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "changed call syntax")
    printed = typed(binary, path, [r["canonical"] for r in rows], context)
    for sql, a, b in zip(sources, rows, printed, strict=True):
        require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                and all(a[k] == b[k] for k in ("ast", "canonical", "static")), ("round trip", sql))
    return rows


def check(report, evidence):
    require(report["profile"] == PROFILE and report["status"] == "invalid"
            and report["assurance"] == "declarative" and report["evidence"] == "none"
            and report["diagnostic"]["code"] == "postgresql.42883" and report["externalConditions"]
            and report["visibleMissing"] == evidence and report["visibleRoutines"] == []
            and not {"visibleRowFields", "outputColumns", "outputCollations"}.intersection(report), (evidence, report))


def tiers(binary, path, sql, report):
    require(direct(binary, path, sql, "contract") == report
            and direct(binary, path, sql, "checked") == dict(report, assurance="executable", status="rejected"),
            ("assurance mismatch", sql))


def controls(db, binary, path, context, prior):
    # Unqualified function notation can project the abs column. A schema
    # on the callee disables projection even when that column is visible.
    for sql, evidence in programs(["abs"]):
        source = sql + "(abs)"
        row, = typed(binary, path, [source], context)
        printed, = typed(binary, path, [row["canonical"]], context)
        require(all(row[k] == printed[k] for k in ("ast", "canonical", "static")), source)
        if prior:
            old = typed(prior, path, [source, row["canonical"]], context)
            reason = "pg_scalar_operands" if evidence["argument"] == "star" else "whole_row_reference"
            require(all(a["ast"] == row["ast"] and a["canonical"] == row["canonical"]
                        and a["static"]["status"] == "unsupported"
                        and a["static"]["diagnostic"]["code"] == reason for a in old), source)
        for form in (source, row["canonical"]):
            if evidence["callSchema"]:
                require(observe(db, form) == ("42883", []), form)
                check(row["static"], evidence)
                tiers(binary, path, form, row["static"])
            else:
                report = row["static"]
                field = dict(name="abs", qualifier="m", argument=evidence["argument"], callSchema=None, attnum=1)
                require(observe(db, form) == ("00000", [("v", 23)])
                        and report["status"] == "valid" and report["visibleRowProjections"] == [field]
                        and report["outputColumns"] == [dict(name="v", type="int32", nullable=True)]
                        and "visibleMissing" not in report and direct(binary, path, form, "contract") == report
                        and direct(binary, path, form, "checked") == dict(report, assurance="executable",
                            status="checked", evidence="checker-acceptance", typePrecision="family"), (form, report))


def run(binary, bins, path, prior):
    start = digest(binary)
    routines, _, choices = stock.inventory()
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path TO public")
        require(db.info.server_version == 160015 and db.execute("""
            SELECT current_schemas(true), count(*) FROM pg_catalog.pg_proc WHERE pronamespace='public'::regnamespace
        """).fetchone() == (["pg_catalog", "public"], 0), "expected fresh PostgreSQL 16.15")
        stock.validate_catalog(db, routines)
        stock.validate_row(db)
        context = dict(tables=[table_snapshot(db)], routineRegistry=dict(searchPath=["public"], definitions=[]))
        names = sorted(set(inventory(db)) - set(choices))
        items = list(programs(names))
        sources = [sql for sql, _ in items]
        require(len(names) == 2654 and fingerprint(context) == CONTEXT and fingerprint(sources) == SOURCES,
                "changed miss inventory")
        if prior:
            require(digest(prior) == PRIOR, "unexpected prior binary")
            before = replay(prior, path, context, sources)
            require(fingerprint([a["static"] for a in before]) == BEFORE
                    and all(a["static"]["status"] == "unsupported" for a in before)
                    and Counter(a["static"]["diagnostic"]["code"] for a in before) == REASONS, "prior decisions")
        rows = replay(binary, path, context, sources)
        assurance = 0
        for (sql, evidence), row in zip(items, rows, strict=True):
            check(row["static"], evidence)
            for form in (sql, row["canonical"]):
                require(observe(db, form) == ("42883", []), form)
                if evidence["name"] in SAMPLE:
                    tiers(binary, path, form, row["static"])
                    assurance += 2
        controls(db, binary, path, context, prior)
    require(digest(binary) == start and (not prior or digest(prior) == PRIOR), "binary changed")
    total = len(items)
    return dict(serverVersion=160015, driverSha256=digest(Path(__file__)), postgresSha256=digest(bins / "postgres"),
                binarySha256=start, priorBinarySha256=PRIOR, names=len(names), contexts=total,
                priorReasons=REASONS, resolvedStates={"42883": total}, context=context, sourcesSha256=SOURCES,
                syntaxSha256=SYNTAX, priorReportsSha256=BEFORE, reportsSha256=fingerprint([r["static"] for r in rows]),
                typedChecks=2*total, nativeChecks=2*total, assuranceChecks=assurance, sample=sorted(SAMPLE & set(names)),
                columnControls=dict(qualifiedInvalid=2, unqualifiedValid=2, unqualifiedDeferred=0,
                                    nativeChecks=8, typedChecks=8, assuranceChecks=16))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args.binary, args.local_bin, Path(tmp) / "context.json", args.prior_binary)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["contexts"], "missing whole-row calls and four projection controls")
