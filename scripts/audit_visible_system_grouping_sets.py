#!/usr/bin/env python3
"""Measure remaining GROUPING, GROUPING SETS and DISTINCT cases separately.

A failed target can be decidable even when analysis would otherwise need a
grouping set or a DISTINCT sort key. Record those early errors separately.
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

SOURCES = "d0669e4d02f7505b73ac85fc542bd01cc043245d93d2f1533953b45316fc6b03"
NATIVE = "72f9fd9437a3b4451d818303b0140cdb49582e09b297b1700f659b97a28dc8bc"
SYNTAX = "1784f44a46e8e3227deaa3e56ae3fbaa83d442a7d314cb3cc6852d42bfe91816"


def programs(attr):
    a = "m." + attr
    f = f"sys_score({a})"
    g = f"grouping({f})"
    for label, target, clause in (
        ("rollup", f, f"ROLLUP ({f})"),
        ("cube", f, f"CUBE ({f})"),
        ("sets", f, f"GROUPING SETS (({f}), ())"),
        ("empty", f, "()"),
        ("ordinary", f"{f}, {g}", f),
        ("mask", f"{f}, {g}", f"ROLLUP ({f})"),
        ("column", f"{f}, grouping({a})", f"ROLLUP ({f})"),
        ("aggregate", f"{f}, count(*)", f"CUBE ({a})"),
        ("setsHaving", f, f"GROUPING SETS (({f}), ()) HAVING {g} = 0"),
        ("setsSort", f, f"GROUPING SETS (({f}), ()) ORDER BY {g}"),
        ("distinct", f"DISTINCT {f}", "1"),
        ("distinctOrder", f"DISTINCT {f}", "1, m.i ORDER BY m.i"),
        ("distinctOn", f"DISTINCT ON ({f}) {f}", "1 ORDER BY 1"),
        ("distinctMismatch", f"DISTINCT ON ({f}) {f}", "1, m.i ORDER BY m.i"),
    ):
        yield label, f"SELECT {target} AS v FROM public.measurements AS m GROUP BY {clause}"


def audit(binary, bins):
    start, pg = digest(binary), digest(bins / "postgres")
    records, syntax = [], []
    resolved, deferred, reasons = Counter(), Counter(), Counter()
    by_form = {}
    with TemporaryDirectory() as tmp, calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        table = calls.table_snapshot(db)
        items = [(attr, label, sql) for attr in calls.TYPES for label, sql in programs(attr)]
        for sig, ctx, _ in grouped.batches(table):
            with db.transaction(force_rollback=True):
                registry = ctx["routineRegistry"]
                grouped.matrix.install(db, sig, registry["definitions"])
                path = registry["searchPath"]
                db.execute("SET LOCAL search_path TO " + ", ".join(path))
                rows = calls.replay(binary, Path(tmp) / "catalog.json", ctx, [q for _, _, q in items])
                for (attr, label, sql), row in zip(items, rows, strict=True):
                    native = calls.observe(db, sql)
                    require(native == calls.observe(db, row["canonical"]), ("native round trip", sql))
                    doc = row["static"]
                    status = doc["status"]
                    code = doc.get("diagnostic", {}).get("code")
                    if status == "unsupported":
                        deferred[native[0]] += 1
                        reasons[code] += 1
                    else:
                        require((status == "valid" and native[0] == "00000")
                                or (status == "invalid" and code == "postgresql." + native[0]), (sql, native, doc))
                        resolved[native[0]] += 1
                    by_form.setdefault(label, Counter())[status] += 1
                    records.append((key(ctx, sql), sig, path, attr, label, sql, native, status, code, fingerprint(doc)))
                    syntax.append((row["ast"], row["canonical"]))
    ids = {r[0] for r in records}
    require(len(records) == len(ids) == 1680 and fingerprint([r[:6] for r in records]) == SOURCES
            and fingerprint([r[6] for r in records]) == NATIVE and fingerprint(syntax) == SYNTAX,
            "grouping sets inventory changed")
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
    print(report["contexts"], "grouping set and DISTINCT contexts,", report["deferred"], "deferred")
