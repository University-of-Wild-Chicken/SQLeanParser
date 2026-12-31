#!/usr/bin/env python3
"""Check xmax and cmax independently of the same-typed xmin and cmin attributes."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import generate_postgresql_row_stock as stock
import generate_postgresql_system_stock as system
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_table_expressions_cli import table_snapshot

ATTRS = ("xmax", "cmax")
PRIOR = "1c5d4be585e54e21f10d66d9a1a27978ebd56623f087834743bd54e72f0fe204"
# The earlier executable could already exclude 3,310 concrete signatures.
# Pin those exact reports separately from the previous deferrals.
BASE = dict(
    sourcesSha256="afc8e5ed86c59382dddc1d4153aa000fe0f16317df2bd8864af14839efc48974",
    syntaxSha256="c739663623668bf76eb1a651011aa9b04f0464bcb0a43235a2ba4203a0cc6c83",
    nativeSha256="02129a181dadb5bd2b7fc11b548545eeb4777796c924d6c758b65c32c5789c08",
    reportsSha256="62c80345bec892a49fec67e6a9562c757b716eb17ca4197c71f7b42cba4e7709",
    pendingReportsSha256="fdecb0e86ee44ea6d4dddfae49e9753fab6d5b9a7fd37c6693283c7e9a3c1b21",
    retainedReportsSha256="867716b6276d87667f958e6e83c728cfcfb18b88d623777058279f4cd193ecce",
    resolvedStates={"42883": 3310}, priorReasons={"system_column": 9098, "backend_arguments": 8},
    deferred=9106, nativeStates={"00000": 146, "42809": 36, "42883": 12234})


def run(binary, bins, path, prior):
    start = digest(binary)
    require(not prior or digest(prior) == PRIOR, "unexpected prior binary")
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path TO public")
        system.validate_catalog(db)
        _, _, casts = stock.validate_row(db)
        context = dict(tables=[table_snapshot(db)], routineRegistry=dict(searchPath=["public"], definitions=[]))
        require(fingerprint(context) == calls.CONTEXT and db.execute("""
            SELECT current_schemas(true), count(*) FROM pg_catalog.pg_proc
            WHERE pronamespace='public'::regnamespace""").fetchone() == (["pg_catalog", "public"], 0), "unexpected context")
        actual = db.execute("""
            SELECT attname, attnum, atttypid FROM pg_catalog.pg_attribute
            WHERE attrelid='public.measurements'::regclass AND attname IN ('xmax','cmax')
            ORDER BY attnum DESC""").fetchall()
        require(actual == [("xmax", -4, 28), ("cmax", -5, 29)], actual)
        names = system.spellings(db)
        closed = calls.closed_names(db, calls.inventory(db), stock.inventory()[0], casts)
        sample = calls.SAMPLE | calls.TYPE_SAMPLE
        result = calls.sweep(db, binary, path, prior, context, system.inventory(), names, sample, BASE, closed, ATTRS)
    require(start == digest(binary) and (not prior or digest(prior) == PRIOR), "binary changed")
    return dict(result, serverVersion=160015, binarySha256=start, postgresSha256=digest(bins / "postgres"),
                priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                sharedDriverSha256=digest(Path(calls.__file__)), attributes=actual, context=context)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        result = run(args.binary, args.local_bin, Path(tmp) / "schema.json", args.prior_binary)
    if args.report_json:
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(result["contexts"], "xmax and cmax calls,", result["resolvedStates"], "new decisions")
