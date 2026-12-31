#!/usr/bin/env python3
"""Check system argument bindings inside grouped targets, predicates and sort keys."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_visible_system_row_calls_cli as calls
import generate_postgresql_oid_stock as oid
import generate_postgresql_row_stock as stock
import generate_postgresql_system_stock as system
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PROFILE
from check_visible_table_expressions_cli import replay, table_snapshot

PRIOR = "1c5d4be585e54e21f10d66d9a1a27978ebd56623f087834743bd54e72f0fe204"
SOURCES = "10efd5081901d9204e9addccfd158780a3aa9501876b6175ff2713b497833d5d"
BEFORE = "6af5b5ab4148e5dfddc9bd895e1196dd09b4bb77c3c96b96c1119af66f001640"
NATIVE = "49f65bfe5ec296d778b9a1ebaef3d4671e5cf5a02b6d1ba5043f5540c12a75bf"
SYNTAX = "030a28c36c4c8628a25de5708caf2ba72831927e3f74f6a366d46c2d168cd017"
REASONS = {"whole_row_function": 132, "aggregate": 18}
LABELS = calls.RESULTS | {16: "bool", 1028: "oid[]"}


def programs():
    for attr in ("ctid", "xmin", "cmin", "xmax", "cmax", "tableoid"):
        col = "m." + attr
        for expr, clause, names in (
            (f"count({col}),m.i", "", "count"),
            (f"pg_column_size({col}),count({col})", "", "pg_column_size count"),
            (f"count({col}),count({col})", "", "count count"),
            ("m.i", f" WHERE count({col}) > 0", "count"),
            ("m.i", f" WHERE pg_column_size({col}) > 0", "pg_column_size"),
            ("m.i", f" WHERE quote_literal({col})", "quote_literal"),
            ("m.i", f" ORDER BY pg_column_size({col})", "pg_column_size"),
            (f"count({col})", f" ORDER BY pg_column_size({col})", "count pg_column_size"),
            (f"lower(quote_literal({col}))", "", "quote_literal"),
            (f"length(name({col})::text)", "", "name"),
            (f"pg_typeof({col})::text", "", "pg_typeof"),
            (f"pg_typeof({col})", "", "pg_typeof"),
            (f"pg_catalog.count({col})", "", "count"),
            (f"pg_catalog.array_agg({col})", "", "array_agg"),
            (f"pg_column_size({col}) + 2", "", "pg_column_size"),
            (f"quote_literal({col}) IS NULL", "", "quote_literal"),
            (f"pg_column_size({col}) IS NOT NULL", "", "pg_column_size"),
            (f"row_to_json({col})", "", "row_to_json"),
            (f"missing_routine({col})", "", "missing_routine"),
            (f"pg_catalog.rank({col})", "", "rank"),
            (f"count({col})::text", "", "count"),
            (f"array_agg({col})::text", "", "array_agg"),
            (f"lower(text({col}))", "", "text"),
        ):
            yield attr, names.split(), f"SELECT {expr} FROM public.measurements AS m{clause}"
        for name in ("quote_nullable", "pg_typeof"):
            yield attr, [name], f"SELECT pg_catalog.{name}(public.measurements.{attr}) FROM public.measurements"


def verify(row, native, attr, names, sql, facts):
    _, report, checked = row
    state, fields = native
    qualified = "pg_catalog." in sql
    require(report["profile"] == PROFILE and report["visibleRoutines"] == [], (sql, report))
    if state == "42883":
        calls.check(report, calls.evidence(names[0], attr, qualified))
    else:
        bindings = report["visibleSystemCalls"]
        require([b["name"] for b in bindings] == names, (sql, bindings))
        for b in bindings:
            fact = facts[b["name"], (system.SYSTEM | {"oid": 26})[calls.TYPES[attr]]]
            require(b["systemColumn"] == attr and b["inputs"] == [calls.TYPES[attr]]
                    and b["callSchema"] == ("pg_catalog" if qualified else None)
                    and b["stockOid"] == (fact["oid"] or None) and b["resultOid"] == fact["result"], (sql, b))
    if fields:
        columns = [dict(name=n, type=LABELS[t], nullable=t != 16) for n, t in fields]
        require(state == "00000" and report["status"] == "valid" and report["outputColumns"] == columns
                and report["outputCollations"] == ["default" if t == 25 else None for _, t in fields], (sql, report))
        expected = dict(report, assurance="executable", status="checked", evidence="checker-acceptance", typePrecision="family")
    else:
        require(report["status"] == "invalid" and report["diagnostic"]["code"] == "postgresql." + state
                and "outputColumns" not in report, (sql, native, report))
        expected = dict(report, assurance="executable", status="rejected")
    require(checked == expected, (sql, checked))


def run(binary, bins, path, prior):
    start = digest(binary)
    require(not prior or digest(prior) == PRIOR, "wrong predecessor")
    items = list(programs())
    sources = [q for _, _, q in items]
    require(fingerprint(sources) == SOURCES and len(set(sources)) == len(items) == 150, "changed inventory")
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path TO public")
        oid.validate_catalog(db)
        stock.validate_row(db)
        context = dict(tables=[table_snapshot(db)], routineRegistry=dict(searchPath=["public"], definitions=[]))
        require(fingerprint(context) == calls.CONTEXT, "changed table")
        if prior:
            old = calls.replay(prior, path, context, sources)
            require(fingerprint([r["static"] for r in old]) == BEFORE
                    and fingerprint([(r["ast"], r["canonical"]) for r in old]) == SYNTAX
                    and Counter(r["static"]["diagnostic"]["code"] for r in old
                                if r["static"]["status"] == "unsupported") == REASONS, "changed prior reports")
        printed, reports = replay(binary, path, context, dict(enumerate(sources)), SYNTAX)
        facts = system.inventory() | oid.inventory()
        native = []
        for i, (attr, names, sql) in enumerate(items):
            observed = calls.observe(db, sql)
            require(calls.observe(db, printed[i]) == observed, sql)
            verify(reports[2*i], observed, attr, names, sql, facts)
            native.append(observed)
    require(fingerprint(native) == NATIVE and digest(binary) == start
            and (not prior or digest(prior) == PRIOR), "native results or binary changed")
    return dict(binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                serverVersion=160015, postgresSha256=digest(bins / "postgres"), sourcesSha256=SOURCES,
                syntaxSha256=SYNTAX, priorReportsSha256=BEFORE, nativeSha256=NATIVE, reportsSha256=fingerprint(reports),
                contexts=len(items), priorReasons=REASONS, resolvedStates=Counter(v[0] for v in native), deferred=0,
                typedChecks=2*len(items), nativeChecks=2*len(items), assuranceChecks=4*len(items))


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
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "system expression contexts", result["resolvedStates"])
