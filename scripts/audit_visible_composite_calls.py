#!/usr/bin/env python3
"""Audit ordinary calls with a table row or expanded star in argument position.

Hold the declarations, name set and outer calls fixed from the qualified
field replay. Inspect PostgreSQL's selected row type and function OIDs in
temporary view definitions for both spellings. Report unresolved contracts
separately from incorrect decisions.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_visible_composite_names import projection_names, replay
from audit_visible_nominal_rows import inputs, native, table_snapshot
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PATHS

FORMS = {"row": ("", "m"), "publicRow": ("public.", "m"),
         "star": ("", "m.*"), "publicStar": ("public.", "m.*")}


def programs(name, form):
    schema, argument = FORMS[form]
    callee = '"' + name.replace('"', '""') + '"'
    for label, sql, ddl in inputs(name):
        require(sql.count("m." + callee) == 1, sql)
        yield label, sql.replace("m." + callee, f"{schema}{callee}({argument})"), ddl


def audit(opts, snapshot):
    binary = digest(opts.binary)
    base, _ = projection_names()
    names, table = base["names"], base["table"]
    surfaces = {form: [list(programs(n, form)) for n in names] for form in FORMS}
    profiles, outcomes = {}, Counter()
    with local_cluster(opts.local_bin) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "PostgreSQL 16.15 required")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        row, = db.execute("SELECT 'public.measurements'::regtype::oid").fetchone()
        for mode, path in PATHS.items():
            db.execute("SET LOCAL search_path = " + ", ".join(path))
            require(table_snapshot(db) == table, (mode, "table changed"))
            profiles[mode] = {}
            for form, groups in surfaces.items():
                rows, observations = [], []
                for start in range(0, len(groups), 16):
                    items = [i for g in groups[start:start+16] for i in g]
                    rows.extend(replay(opts.binary, snapshot, table, path, items))
                index = 0
                for name, group in zip(names, groups, strict=True):
                    canonical = [r["canonical"] for r in rows[index:index+len(group)]]
                    observations.extend(native(db, name, group, canonical, row, mode))
                    index += len(group)
                require(fingerprint(observations) == base["profiles"][mode]["nativeSha256"],
                        (mode, form, "binding differs from field syntax"))
                reasons, counts, examples = Counter(), Counter(), {}
                for receipt, (name, variant, outer, result, coll) in zip(rows, observations, strict=True):
                    report = receipt["static"]
                    if report["status"] == "unsupported":
                        reason = report["diagnostic"]["code"]
                        reasons[reason] += 1
                        verdict = "deferred"
                    else:
                        col = dict(name="v", type="int32" if result == 23 else "text", nullable=True)
                        ok = (report["status"] == "valid" and report.get("outputColumns") == [col]
                              and report.get("outputCollations") == [coll])
                        verdict = "matched" if ok else "different"
                    if (name == "count" and variant == "field") or verdict == "different":
                        examples[name + "/" + variant] = dict(source=receipt["source"], canonical=receipt["canonical"],
                                                               contract=report, resultOid=result, outerSchema=outer)
                    counts[variant + "/" + verdict] += 1
                    outcomes[verdict] += 1
                profiles[mode][form] = dict(outcomes=counts, reasons=reasons, examples=examples,
                                            nativeSha256=fingerprint(observations),
                                            syntaxSha256=fingerprint([(r["ast"], r["canonical"]) for r in rows]),
                                            reportsSha256=fingerprint([r["static"] for r in rows]))
    require(digest(opts.binary) == binary, "executable changed")
    count = sum(len(group) for groups in surfaces.values() for group in groups)
    checks = 2 * count * len(PATHS)
    return dict(programs=count, contexts=count*len(PATHS), names=names, paths=PATHS, table=table,
                profiles=profiles, outcomes=outcomes, sourcesSha256=fingerprint(surfaces), typedChecks=checks,
                nativeChecks=checks, viewChecks=checks, binarySha256=binary, serverVersion=160015,
                postgresSha256=digest(opts.local_bin / "postgres"), driverSha256=digest(Path(__file__)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = audit(args, Path(tmp) / "schema.json")
    args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "contexts", report["outcomes"])
    require(not report["outcomes"]["different"], "composite call disagrees with PostgreSQL")
