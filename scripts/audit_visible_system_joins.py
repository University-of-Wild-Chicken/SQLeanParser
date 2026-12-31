#!/usr/bin/env python3
"""Survey visible application calls on system columns in self-joins.

Check source and canonical SQL against PostgreSQL 16.15. The primary
inventory uses explicit joins and demands identical native results.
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

SOURCES = "c5465bbf125f530616473e564f426741f56ea547eb3875203440697b9d53ef45"
NATIVE = "57265f65728e0e203f4c4dfa935aa1bd15faac720f6f174830b22290993ceb5d"
SYNTAX = "42ee16dbd5987259f48e413bb52fe186681a00fc16a22a9e98c0fefe360b70d3"


def programs(attr):
    left = "public.measurements AS src"
    right = "public.measurements AS ref"
    third = "public.measurements AS sample"
    f, g = f"sys_score(src.{attr})", f"sys_score(ref.{attr})"
    bare = f"sys_score({attr})"
    inner = f"{left} JOIN {right} ON src.i = ref.i"
    pair = f"({left} JOIN {right} USING (i)) AS pair"
    for label, target, source in (
        ("inner", f, inner),
        ("cross", "public." + g, f"{left} CROSS JOIN {right}"),
        ("left", g, f"{left} LEFT JOIN {right} ON src.i = ref.i"),
        ("right", f, f"{left} RIGHT JOIN {right} ON src.i = ref.i"),
        ("full", f + " AS src_score, " + g, f"{left} FULL JOIN {right} USING (i)"),
        ("natural", g, f"{left} NATURAL JOIN {right}"),
        ("on", "src.i", f"{left} JOIN {right} ON {g}"),
        ("where", "ref.i", f"{inner} WHERE {f}"),
        ("order", "src.i", f"{inner} ORDER BY {g}"),
        ("nested", f"sys_score(sample.{attr})", f"{inner} LEFT JOIN {third} ON ref.i = sample.i"),
        ("ambiguousOn", "src.i", f"{left} JOIN {right} ON {bare}"),
        ("unqualified", bare, inner),
        ("using", g, f"{left} JOIN {right} USING (i)"),
        ("joinAlias", f"sys_score(pair.{attr})", pair),
        ("hidden", f, pair),
        ("clauses", f, f"{left} LEFT JOIN {right} ON {g} WHERE public.{f} ORDER BY {g}"),
    ):
        yield label, f"SELECT {target} AS v FROM {source}"


def batches(table):
    items = [(attr, label, sql) for attr in calls.TYPES for label, sql in programs(attr)]
    for sig, ctx, _ in grouped.batches(table):
        yield sig, ctx, items


def inventory(table):
    for _, context, items in batches(table):
        for _, _, sql in items:
            yield context, sql


def scope_programs(attr):
    left = "public.measurements AS src"
    right = "public.measurements AS ref"
    f = f"sys_score(src.{attr})"
    yield "comma", f"SELECT sys_score({attr}) AS v FROM {left}, {right}", "42702", None
    yield "systemUsing", f"SELECT {f} AS v FROM {left} JOIN {right} USING ({attr})", "42703", "join_key_binding"
    outside = f"SELECT src.i AS v FROM {left}, {right} JOIN public.measurements AS sample ON {f}"
    yield "outsideOn", outside, "42P01", "relation_reference"


def scope_controls(db, binary, catalog, ctx):
    # Comma-separated inputs each expose system attributes. A printed
    # CROSS JOIN can instead hide them on the combined row. Track this
    # distinction and generic diagnostics outside the strict inventory.
    cases = [item for attr in calls.TYPES for item in scope_programs(attr)]
    rows = calls.replay(binary, catalog, ctx, [q for _, q, _, _ in cases])
    records, forms = [], {}
    changed, generic = 0, 0
    for (label, sql, state, fallback), row in zip(cases, rows, strict=True):
        native = calls.observe(db, sql)
        printed = calls.observe(db, row["canonical"])
        require(native == (state, []) and (printed == native or (label == "comma" and printed == ("42703", []))),
                ("unexpected scope control", sql, native, printed))
        report = row["static"]
        code = report.get("diagnostic", {}).get("code")
        status = report["status"]
        require(code and report["evidence"] == "none" and "outputColumns" not in report
                and (status == "unsupported" or (status == "invalid" and native == printed
                     and code in (fallback, "postgresql." + state))), (sql, native, printed, report))
        changed += native != printed
        generic += status == "invalid" and code == fallback
        result = dict(sourceState=state, canonicalState=printed[0], status=status, code=code)
        require(forms.setdefault(label, result) == result, (sql, result))
        records.append((key(ctx, sql), sql, row["canonical"], native, printed, fingerprint(report)))
    identities = {r[0] for r in records}
    require(len(identities) == len(records) == 18, "changed scope controls")
    return identities, dict(contexts=len(records), typedChecks=2*len(records), nativeChecks=2*len(records),
                            contextsSha256=fingerprint(sorted(identities)), recordsSha256=fingerprint(records),
                            canonicalStateDifferences=changed, genericRejections=generic, byForm=forms)


def audit(binary, bins):
    start, pg = digest(binary), digest(bins / "postgres")
    records, syntax = [], []
    resolved, deferred, reasons = Counter(), Counter(), Counter()
    by_form, controls = {}, []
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
                if sig == "anyelement" and path == ["public"]:
                    controls.append(scope_controls(db, binary, Path(tmp) / "controls.json", ctx))
                rows = calls.replay(binary, Path(tmp) / "catalog.json", ctx, [q for _, _, q in items])
                for (attr, label, sql), row in zip(items, rows, strict=True):
                    native = calls.observe(db, sql)
                    require(native == calls.observe(db, row["canonical"]), ("native round trip", sql))
                    doc = row["static"]
                    status = doc["status"]
                    code = doc.get("diagnostic", {}).get("code")
                    if status == "unsupported":
                        require(code and doc["evidence"] == "none" and "outputColumns" not in doc,
                                ("unjustified deferral", sql, doc))
                        deferred[native[0]] += 1
                        reasons[code] += 1
                    else:
                        require((status == "valid" and native[0] == "00000")
                                or (status == "invalid" and native[0] != "00000" and code == "postgresql." + native[0]),
                                ("decision mismatch", sig, path, sql, native, doc))
                        if status == "valid":
                            types = {16: "bool", 23: "int32"}
                            outputs = [(col["name"], col["type"]) for col in doc["outputColumns"]]
                            require(outputs == [(name, types[t]) for name, t in native[1]],
                                    ("field mismatch", sig, path, sql, native, doc))
                        resolved[native[0]] += 1
                    by_form.setdefault(label, Counter())[status] += 1
                    records.append((key(ctx, sql), sig, path, attr, label, sql, native, status, code, fingerprint(doc)))
                    syntax.append((row["ast"], row["canonical"]))
    (outside, boundary), = controls
    ids = {r[0] for r in records}
    require(outside.isdisjoint(ids) and len(records) == len(ids) == 1920 and len({r[5] for r in records}) == 96
            and fingerprint([r[:6] for r in records]) == SOURCES
            and fingerprint([r[6] for r in records]) == NATIVE and fingerprint(syntax) == SYNTAX,
            "self-join inventory changed")
    require(start == digest(binary) and pg == digest(bins / "postgres"), "changed executable")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, driverSha256=digest(Path(__file__)),
                groupingDriverSha256=digest(Path(grouped.__file__)), sourcesSha256=SOURCES, syntaxSha256=SYNTAX,
                nativeSha256=NATIVE, contexts=len(ids), contextsSha256=fingerprint(sorted(ids)),
                distinctSources=len({r[5] for r in records}), reportsSha256=fingerprint(records),
                typedChecks=2*len(records), nativeChecks=2*len(records), byForm=by_form, decidedStates=resolved,
                deferred=sum(deferred.values()), deferredStates=deferred, reasons=reasons, separateScopeControls=boundary)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    report = audit(args.binary, args.local_bin)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "self-join contexts,", report["deferred"], "deferred")
