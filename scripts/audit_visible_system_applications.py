#!/usr/bin/env python3
"""Measure system-column overloads with one application signature per name.

Compare static decisions with PostgreSQL descriptions. Track deferrals
separately so future replays can identify changes at the same inputs.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

SIGNATURES = ("tid", "xid", "cid", "oid", "regclass", "integer", "xid, integer DEFAULT 1",
              "VARIADIC tid[]", "anyelement", "anycompatible")
NAMES = ("abs", "age", "sys_score", "text", "tid", "quote_literal", "pg_typeof")
PATHS = (["public"], ["public", "pg_catalog"])
SOURCES = "2659fc6f51deed6197201f5f0d67a660832e69d4d41cf105d5b974178554c1f6"
NATIVE = "fcede34aa69368166a9fde75f12406a658988fabd963fb4f30b79ff5c8c56d8c"


def audit(binary, bins):
    exe, pg = digest(binary), digest(bins / "postgres")
    sql = [f"SELECT {prefix}{name}(m.{col}) AS v FROM public.measurements AS m"
           for name in NAMES for col in calls.TYPES for prefix in ("", "pg_catalog.", "public.")]
    records, registries = [], []
    decided, pending, reasons = Counter(), Counter(), Counter()
    with TemporaryDirectory() as tmp, local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015 and digest(calls.BASE) == calls.BASE_SHA, "unexpected baseline")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        table = calls.table_snapshot(db)
        require([table] == json.loads(calls.BASE.read_bytes())["context"]["tables"], "table changed")
        for signature in SIGNATURES:
            with db.transaction(force_rollback=True):
                defs = [f"CREATE FUNCTION public.{name}({signature}) RETURNS boolean LANGUAGE SQL AS $$ SELECT true $$"
                        for name in NAMES]
                for ddl in defs:
                    db.execute(ddl)
                for search in PATHS:
                    db.execute("SET LOCAL search_path TO " + ", ".join(search))
                    effective, = db.execute("SELECT current_schemas(true)").fetchone()
                    require(effective == (search if "pg_catalog" in search else ["pg_catalog"] + search), effective)
                    context = dict(tables=[table], routineRegistry=dict(searchPath=search, definitions=defs))
                    registries.append(context)
                    rows = calls.replay(binary, Path(tmp) / "context.json", context, sql)
                    for source, row in zip(sql, rows, strict=True):
                        native = calls.observe(db, source)
                        require(native == calls.observe(db, row["canonical"]), source)
                        state, fields = native
                        report = row["static"]
                        status = report["status"]
                        code = report.get("diagnostic", {}).get("code")
                        records.append((signature, search, source, native, status, code, fingerprint(report)))
                        if status == "unsupported":
                            pending[state] += 1
                            reasons[code] += 1
                            continue
                        if state == "00000":
                            label = ({16: "bool", 2206: "regtype"} | calls.RESULTS)[fields[0][1]]
                            require(status == "valid" and len(fields) == len(report["outputColumns"]) == 1
                                    and report["outputColumns"][0]["type"] == label
                                    and report["outputColumns"][0]["name"] == fields[0][0] == "v", (source, report))
                        else:
                            require(status == "invalid" and code == "postgresql." + state, (source, report, native))
                        decided[state] += 1
    require(len(set(sql)) == len(sql) == 126 and len(records) == 2520
            and fingerprint([r[:3] for r in records]) == SOURCES
            and fingerprint([r[3] for r in records]) == NATIVE, "system application inputs changed")
    require(digest(binary) == exe and digest(bins / "postgres") == pg, "changed executable")
    return dict(serverVersion=160015, binarySha256=exe, postgresSha256=pg, driverSha256=digest(Path(__file__)),
                sharedDriverSha256=digest(Path(calls.__file__)), sourcesSha256=SOURCES, nativeSha256=NATIVE,
                contextsSha256=fingerprint(registries), reportsSha256=fingerprint(records), contexts=len(records),
                distinctSources=len(sql), signatures=SIGNATURES, names=NAMES, searchPaths=PATHS,
                typedChecks=2 * len(records), nativeChecks=2 * len(records), decidedStates=decided,
                deferred=sum(pending.values()), deferredStates=pending, reasons=reasons)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    report = audit(args.binary, args.local_bin)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "application contexts,", report["deferred"], "deferred")
