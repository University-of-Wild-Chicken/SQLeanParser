#!/usr/bin/env python3
"""Survey application calls on system columns in windows and FILTER.

Separate unsupported inputs from already decided cases, including errors
raised before the window definition is checked. Compare both source and
canonical SQL with PostgreSQL 16.15 under each supplied routine registry.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_visible_system_grouping_cli as grouped
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_application_population import key

SOURCES = "49970b5e4c7e47d605a69e67de2b7bda570ce3873d6548a8fd026bf0e1ae4b39"
NATIVE = "489dd73541b1053334974972681619cfc4e6c54f99a91f07f0fe145f44c26a07"
SYNTAX = "43091aa239eba5398bcfb77764b1442423c026b025c9bb16757b102029a512b8"


def programs(attr):
    f = f"sys_score(m.{attr})"
    for label, target, clause in (
        ("order", f"row_number() OVER (ORDER BY {f})", ""),
        ("partition", f"row_number() OVER (PARTITION BY {f} ORDER BY m.i)", ""),
        ("named", "rank() OVER w", f" WINDOW w AS (ORDER BY {f} DESC NULLS LAST)"),
        ("lag", f"lag({f}) OVER (ORDER BY m.i)", ""),
        ("lead", f"lead({f}, 1, false) OVER (ORDER BY m.i)", ""),
        ("frame", f"first_value({f}) OVER (ORDER BY m.i ROWS BETWEEN 1 PRECEDING AND CURRENT ROW)", ""),
        ("outerOrder", f, f" ORDER BY row_number() OVER (PARTITION BY {f})"),
        ("aggregate", f"count({f}) OVER ()", ""),
        ("aggregatePartition", f"sum(m.i) OVER (PARTITION BY {f})", ""),
        ("filter", f"count(*) FILTER (WHERE {f})", ""),
        ("filterOver", f"count(*) FILTER (WHERE {f}) OVER (ORDER BY m.i)", ""),
        ("nonAggregateFilter", f"lag({f}) FILTER (WHERE m.flag) OVER (ORDER BY m.i)", ""),
        ("distinctAggregate", f"count(DISTINCT {f}) OVER ()", ""),
        ("scalarOver", f"{f} OVER ()", ""),
        ("whereWindow", "m.i", f" WHERE lag({f}) OVER (ORDER BY m.i)"),
        ("grouped", f"row_number() OVER (ORDER BY {f})", " GROUP BY m.i"),
    ):
        yield label, f"SELECT {target} AS v FROM public.measurements AS m{clause}"


def batches(table):
    items = [(attr, label, sql) for attr in calls.TYPES for label, sql in programs(attr)]
    for sig, ctx, _ in grouped.batches(table):
        yield sig, ctx, items


def inventory(table):
    for _, context, items in batches(table):
        for _, _, sql in items:
            yield context, sql


def audit(binary, bins):
    start, pg = digest(binary), digest(bins / "postgres")
    records, syntax = [], []
    resolved, deferred, reasons = Counter(), Counter(), Counter()
    by_form = {}
    with TemporaryDirectory() as tmp, calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        table = calls.table_snapshot(db)
        for sig, ctx, items in batches(table):
            with db.transaction(force_rollback=True):
                registry = ctx["routineRegistry"]
                grouped.matrix.install(db, sig, registry["definitions"])
                path = registry["searchPath"]
                db.execute("SET LOCAL search_path TO " + ", ".join(path))
                effective, = db.execute("SELECT current_schemas(true)").fetchone()
                require(effective == (path if "pg_catalog" in path else ["pg_catalog"] + path), effective)
                rows = calls.replay(binary, Path(tmp) / "catalog.json", ctx, [q for _, _, q in items])
                for (attr, label, sql), row in zip(items, rows, strict=True):
                    native = calls.observe(db, sql)
                    require(native == calls.observe(db, row["canonical"]), ("native round trip", sql))
                    doc = row["static"]
                    status = doc["status"]
                    code = doc.get("diagnostic", {}).get("code")
                    if status == "unsupported":
                        require(code, ("missing deferral reason", sql, doc))
                        deferred[native[0]] += 1
                        reasons[code] += 1
                    else:
                        require((status == "valid" and native[0] == "00000")
                                or (status == "invalid" and native[0] != "00000" and code == "postgresql." + native[0]),
                                ("decision mismatch", sig, path, sql, native, doc))
                        if status == "valid":
                            types = {16: "bool", 20: "bigint"}
                            outputs = [(col["name"], col["type"]) for col in doc["outputColumns"]]
                            require(outputs == [(name, types[t]) for name, t in native[1]],
                                    ("field mismatch", sig, path, sql, native, doc))
                        resolved[native[0]] += 1
                    by_form.setdefault(label, Counter())[status] += 1
                    records.append((key(ctx, sql), sig, path, attr, label, sql, native, status, code, fingerprint(doc)))
                    syntax.append((row["ast"], row["canonical"]))
    ids = {r[0] for r in records}
    require(len(records) == len(ids) == 1920 and fingerprint([r[:6] for r in records]) == SOURCES
            and fingerprint([r[6] for r in records]) == NATIVE and fingerprint(syntax) == SYNTAX,
            "window and FILTER inventory changed")
    require(start == digest(binary) and pg == digest(bins / "postgres"), "changed executable")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, driverSha256=digest(Path(__file__)),
                groupingDriverSha256=digest(Path(grouped.__file__)), sourcesSha256=SOURCES, syntaxSha256=SYNTAX,
                nativeSha256=NATIVE, contexts=len(ids), contextsSha256=fingerprint(sorted(ids)),
                distinctSources=len({r[5] for r in records}), reportsSha256=fingerprint(records),
                typedChecks=2*len(records), nativeChecks=2*len(records), byForm=by_form, decidedStates=resolved,
                deferred=sum(deferred.values()), deferredStates=deferred, reasons=reasons)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    report = audit(args.binary, args.local_bin)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "window and FILTER contexts,", report["deferred"], "deferred")
