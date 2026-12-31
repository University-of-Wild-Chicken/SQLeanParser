#!/usr/bin/env python3
"""Survey explicit grouping with application calls on hidden columns.

Report unsupported queries separately by native outcome. Replay the same
queries, registries and server observations as coverage changes.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_visible_system_application_expressions_cli as expressions
import check_visible_system_applications_cli as matrix
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_application_population import key

SOURCES = "49971dd1851fe7d951faf954318efb6b1bc68c03e17a1123d3d5910f3e23d47b"
NATIVE = "48f60954112df0595fe7fd7eb03cfb88db93a6871519004d7c64bf39523a5a26"


def programs(attr):
    col = "m." + attr
    fn = f"sys_score({col})"
    qualified = "public." + fn
    count = f"count({col})"
    for label, target, clause in (
        ("expression", fn, fn),
        ("qualified", fn, qualified),
        ("qualification", qualified, fn),
        ("ordinal", fn, "1"),
        ("alias", fn, "v"),
        ("badOrdinal", fn, "2"),
        ("raw", fn, col),
        ("wrong", fn, "m.i"),
        ("missing", fn, "no_field"),
        ("other", fn, f"abs({col})"),
        ("literal", fn, "true"),
        ("aggregate", fn, count),
        ("groupCount", count, fn),
        ("first", f"{fn} AS b, {count}", fn),
        ("both", f"{fn} AS b, {count}", "1"),
        ("implicit", f"m.i, {count}", fn),
        ("repeated", fn, f"{fn},{fn}"),
        ("extra", fn, f"m.i,{fn}"),
        ("having", fn, f"{fn} HAVING {fn}"),
        ("ordered", fn, f"{fn} ORDER BY {fn}"),
        ("orderAlias", fn, f"{fn} ORDER BY v"),
        ("orderOther", fn, f"{fn} ORDER BY m.i"),
        ("not", f"NOT {fn}", fn),
        ("coalesce", f"COALESCE({fn}, false)", fn),
        ("cast", f"{fn}::text", fn),
        ("havingCount", fn, f"{fn} HAVING {count} > 0"),
        ("wrongKind", fn, f"rank({col})"),
        ("wrongCall", fn, f"missing({col})"),
        ("predicate", fn, f"{fn} HAVING quote_literal({col})"),
    ):
        yield label, f"SELECT {target} AS v FROM public.measurements AS m GROUP BY {clause}"


def audit(binary, bins):
    start, pg = digest(binary), digest(bins / "postgres")
    items = [(attr, label, sql) for attr in calls.TYPES for label, sql in programs(attr)]
    records, syntax = [], []
    decided, deferred, reasons = Counter(), Counter(), Counter()
    with TemporaryDirectory() as tmp, calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        table = calls.table_snapshot(db)
        for sig in matrix.survey.SIGNATURES:
            with db.transaction(force_rollback=True):
                definitions = matrix.definitions(sig)
                matrix.install(db, sig, definitions)
                for search in matrix.survey.PATHS:
                    db.execute("SET LOCAL search_path TO " + ", ".join(search))
                    registry = dict(searchPath=search, definitions=definitions)
                    ctx = dict(tables=[table], routineRegistry=registry)
                    rows = calls.replay(binary, Path(tmp) / "schema.json", ctx, [sql for _, _, sql in items])
                    for (attr, label, sql), row in zip(items, rows, strict=True):
                        native = calls.observe(db, sql)
                        require(native == calls.observe(db, row["canonical"]), ("native round trip", sql))
                        report = row["static"]
                        status = report["status"]
                        code = report.get("diagnostic", {}).get("code")
                        if status == "unsupported":
                            deferred[native[0]] += 1
                            reasons[code] += 1
                        else:
                            require((status == "valid" and native[0] == "00000")
                                    or (status == "invalid" and code == "postgresql." + native[0]), (sql, native, report))
                            decided[native[0]] += 1
                        records.append((key(ctx, sql), sig, search, attr, label, sql, native, status, code,
                                        fingerprint(report)))
                        syntax.append(fingerprint((row["ast"], row["canonical"])))
    identities = {r[0] for r in records}
    controls = {key(c, q) for c, queries in expressions.inventory(table, True) for _, q in queries}
    require(len(records) == len(identities) == 3480 and len(controls) == 18 and controls <= identities
            and fingerprint([r[:6] for r in records]) == SOURCES and fingerprint([r[6] for r in records]) == NATIVE,
            "grouping survey changed")
    require(digest(binary) == start and digest(bins / "postgres") == pg, "executable changed during replay")
    return dict(serverVersion=160015, binarySha256=start, postgresSha256=pg, driverSha256=digest(Path(__file__)),
                sourcesSha256=SOURCES, nativeSha256=NATIVE, syntaxSha256=fingerprint(syntax),
                reportsSha256=fingerprint(records), groupControlsSha256=fingerprint(sorted(controls)),
                contexts=len(records), distinctSources=len({q for _, _, q in items}), includedControls=len(controls),
                typedChecks=2*len(records), nativeChecks=2*len(records), decidedStates=decided,
                deferred=sum(deferred.values()), deferredStates=deferred, reasons=reasons)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    report = audit(args.binary, args.local_bin)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "explicit grouping contexts,", report["deferred"], "deferred")
