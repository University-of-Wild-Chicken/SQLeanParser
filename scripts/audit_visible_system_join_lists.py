#!/usr/bin/env python3
"""Check bare system-column lookup when commas are printed as CROSS JOIN.

Keep this survey separate from the explicit-join population. Pin source inputs
and PostgreSQL source results, allowing each printed query to recover the
source semantics independently as the parser gains distinct FROM lists.
"""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_visible_system_joins as joins
import check_visible_system_applications_cli as matrix
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_application_population import key

SOURCES = "63b8ba404f6ccbfe8eb2c8f9ecd7be4fd06570178dc35e49378aa4e525f0050f"
NATIVE = "1e7281dd5368f1b0290838f7e54ad5cf0246c349762e893a0dfd9a02f939886e"


def programs(attr):
    a, b, c = (f"public.measurements AS {alias}" for alias in ("src", "ref", "sample"))
    bare = f"sys_score({attr})"
    for label, source in (
        ("comma", f"{a}, {b}"),
        ("cross", f"{a} CROSS JOIN {b}"),
        ("derived", f"{a}, (SELECT 1 AS i) d"),
        ("shadow", f"{a}, (SELECT 1 AS {attr}) d"),
        ("triple", f"{a}, {b}, {c}"),
        ("crossLeft", f"{a} CROSS JOIN {b}, {c}"),
        ("crossRight", f"{a}, {b} CROSS JOIN {c}"),
        ("crossBoth", f"{a} CROSS JOIN {b} CROSS JOIN {c}"),
        ("mixed", f"{a}, {b} JOIN {c} ON ref.i = sample.i"),
    ):
        yield label, f"SELECT {bare} AS v FROM {source}"
    yield "qualified", f"SELECT sys_score(src.{attr}) AS v FROM {a}, {b}"
    yield "where", f"SELECT 1 FROM {a}, {b} WHERE {bare}"
    yield "order", f"SELECT 1 FROM {a}, {b} ORDER BY {bare}"
    yield "on", f"SELECT 1 FROM {a}, {b} JOIN {c} ON {bare}"
    yield "correlated", f"SELECT 1 FROM {a}, {b} WHERE EXISTS (SELECT 1 WHERE {bare})"


def check(sql, native, printed, doc):
    status = doc["status"]
    code = doc.get("diagnostic", {}).get("code")
    state, fields = native
    if status == "unsupported":
        require(code and doc["evidence"] == "none" and "outputColumns" not in doc, (sql, doc))
    else:
        require(native == printed and ((status == "invalid" and state != "00000" and code == "postgresql." + state)
                or (status == "valid" and state == "00000")), ("unsafe decision", sql, native, printed, doc))
        if status == "valid":
            types = {16: "bool", 23: "int32"}
            require([(c["name"], c["type"]) for c in doc["outputColumns"]] == [(n, types[t]) for n, t in fields],
                    ("output mismatch", sql, fields, doc))
    return dict(sourceState=state, canonicalState=printed[0], status=status, code=code)


def audit(binary, bins):
    start, pg = digest(binary), digest(bins / "postgres")
    items = [(attr, label, sql) for attr in calls.TYPES for label, sql in programs(attr)]
    defs = matrix.definitions("anyelement")
    records, syntax, by_path = [], [], {}
    decisions, deferred, shifts = Counter(), Counter(), Counter()
    ast_groups = defaultdict(list)
    with TemporaryDirectory() as tmp, calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        matrix.install(db, "anyelement", defs)
        for schema in ("public", "pg_catalog"):
            db.execute("SET LOCAL search_path TO " + schema)
            table = calls.table_snapshot(db)
            require(table["exposeUnqualified"] == (schema == "public"), table)
            ctx = dict(tables=[table], routineRegistry=dict(searchPath=[schema], definitions=defs))
            if schema == "public":
                controls = {key(ctx, q) for attr in calls.TYPES for label, q, _, _ in joins.scope_programs(attr)
                            if label == "comma"}
                main = {key(context, sql) for context, sql in joins.inventory(table)}
            rows = calls.replay(binary, Path(tmp) / "catalog.json", ctx, [q for _, _, q in items])
            forms = by_path[schema] = {}
            for (attr, label, sql), row in zip(items, rows, strict=True):
                native = calls.observe(db, sql)
                printed = calls.observe(db, row["canonical"])
                doc = row["static"]
                result = check(sql, native, printed, doc)
                require(forms.setdefault(label, result) == result, (sql, result))
                if native != printed:
                    # The joined row hides system attributes. A derived field
                    # with the same name then supplies the only argument.
                    if label == "shadow":
                        old = ("00000", [("v", 16)]) if schema == "public" else ("42883", [])
                    else:
                        require(label not in {"qualified", "on", "cross", "crossBoth"}, (sql, native, printed))
                        old = ("42703", [])
                    require(printed == old, ("unexpected canonical result", sql, printed))
                    shifts[native[0] + "->" + printed[0]] += 1
                target = deferred if result["status"] == "unsupported" else decisions
                target[native[0]] += 1
                ident = key(ctx, sql)
                ast_groups[schema, fingerprint(row["ast"])].append((ident, native[0], result["status"]))
                records.append((ident, schema, attr, label, sql, native, printed, fingerprint(doc)))
                syntax.append((row["ast"], row["canonical"]))
    collisions = [group for group in ast_groups.values() if len({state for _, state, _ in group}) > 1]
    require(all(status == "unsupported" for group in collisions for _, _, status in group),
            "different native outcomes for one decided AST")
    ids = {r[0] for r in records}
    require(len(ids) == len(records) == 168 and len(controls) == 6 and controls <= ids and ids.isdisjoint(main),
            "unexpected join-list inventory or overlap")
    sources, native = fingerprint([r[:5] for r in records]), fingerprint([r[5] for r in records])
    require((sources, native) == (SOURCES, NATIVE), ("source inventory changed", sources, native))
    require(start == digest(binary) and pg == digest(bins / "postgres"), "changed executable")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, driverSha256=digest(Path(__file__)),
                contexts=len(ids), contextsSha256=fingerprint(sorted(ids)), distinctSources=len({r[4] for r in records}),
                scopeControlIds=sorted(controls), additionalContexts=len(ids - controls),
                sourcesSha256=SOURCES, nativeSha256=NATIVE, syntaxSha256=fingerprint(syntax),
                reportsSha256=fingerprint(records), typedChecks=2*len(ids), nativeChecks=2*len(ids),
                conflictingAstGroups=len(collisions), conflictingContexts=sum(map(len, collisions)),
                canonicalStateDifferences=sum(shifts.values()), canonicalShifts=shifts, bySearchPath=by_path,
                decidedStates=decisions, deferred=sum(deferred.values()), deferredStates=deferred)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    report = audit(args.binary, args.local_bin)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "join-list contexts,", report["deferred"], "deferred,",
          report["canonicalStateDifferences"], "changed SQLSTATEs")
