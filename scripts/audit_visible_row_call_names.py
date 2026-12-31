#!/usr/bin/env python3
"""Verify explicit calls with a named composite argument across stock routine names.

Each spelling has its own typed parse. The native observations include
the selected function OIDs, argument row identity, type and collation in
temporary views. The prior and current modes run independently so the
historical executable is needed only to regenerate the prior receipt.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_visible_composite_calls import FORMS, programs
from audit_visible_composite_names import projection_names, replay
from audit_visible_nominal_rows import KINDS, declarations, inventory, native, table_snapshot
from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PATHS, PROFILE

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-29-composite-lookup/composite-calls.json"
BASE_SHA = "e40f64fc16f483c6e4a2f50e3f9e9f92a38786ba0759c2119bd16196f0ba39ef"


def checked(report, observation, effective, form):
    name, variant, outer, oid, coll = observation
    schema, argument = FORMS[form]
    field = dict(name=name, qualifier="m", schema="public", searchPath=effective, kind="function",
                 stockOid=None, inputs=['"public"."measurements"'], result="integer", variadic=False,
                 callSchema="public" if schema else None, argument="star" if argument == "m.*" else "row")
    calls = []
    if variant == "competingLower":
        calls.append(dict(schema=outer, name="lower", kind="function", searchPath=effective,
                          variadicNotation=False, inputs=["text"], stockOid=870 if outer == "pg_catalog" else None,
                          result="text"))
    column = dict(name="v", type={23: "int32", 25: "text"}[oid], nullable=True)
    require(report["status"] == "valid" and report["profile"] == PROFILE
            and report["evidence"] == "declarative-derivation" and report["typePrecision"] == "exact"
            and report["outputColumns"] == [column] and report["outputCollations"] == [coll]
            and report["visibleRowFields"] == [field] and report["visibleRoutines"] == calls,
            (form, observation, report))


def batch(opts, db, snapshot, table, row, names, mode, form):
    path = PATHS[mode]
    effective = path if "pg_catalog" in path else ["pg_catalog", *path]
    db.execute("SET LOCAL search_path = " + ", ".join(path))
    require(table_snapshot(db) == table, (mode, "table changed"))
    groups = [list(programs(name, form)) for name in names]
    items = [i for group in groups for i in group]
    rows = replay(opts.binary, snapshot, table, path, items)
    reports = [r["static"] for r in rows]
    evidence, outcomes = [], Counter()
    for i, (name, group) in enumerate(zip(names, groups, strict=True)):
        part = rows[i*len(KINDS):(i+1)*len(KINDS)]
        evidence.extend(native(db, name, group, [r["canonical"] for r in part], row, mode))
    for obs, report in zip(evidence, reports, strict=True):
        if opts.prior:
            require(report["status"] == "unsupported", ("earlier decision", obs, report))
            outcomes[report["diagnostic"]["code"]] += 1
        else:
            checked(report, obs, effective, form)
            outcomes[obs[1]] += 1
    return dict(outcomes=outcomes, reportsSha256=fingerprint(reports), sourcesSha256=fingerprint(items),
                syntaxSha256=fingerprint([(r["ast"], r["canonical"]) for r in rows]),
                nativeSha256=fingerprint(evidence))


def audit(opts):
    require(digest(BASE) == BASE_SHA, "changed explicit row call sample")
    base = json.loads(BASE.read_bytes())
    original, names = projection_names()
    sample = base["names"]
    exe = digest(opts.binary)
    pg = digest(opts.local_bin / "postgres")
    require(base["paths"] == PATHS and base["serverVersion"] == 160015 and base["postgresSha256"] == pg
            and base["table"] == original["table"] and sample == names[:len(sample)]
            and len(set(names)) == len(names), "wrong sample or PostgreSQL build")
    if opts.prior:
        require(exe == base["binarySha256"], "wrong predecessor")
    batches = [sample] + [names[i:i+48] for i in range(len(sample), len(names), 48)]
    tasks = [(mode, form) for mode in PATHS for form in FORMS]

    def worker(indices):
        results = {}
        with TemporaryDirectory() as tmp, local_cluster(opts.local_bin) as db, db.transaction(force_rollback=True):
            require(db.info.server_version == 160015 and inventory(db) == declarations()[1], "wrong stock inventory")
            db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
            row, = db.execute("SELECT 'public.measurements'::regtype::oid").fetchone()
            for idx in indices:
                mode, form = tasks[idx]
                parts = [batch(opts, db, Path(tmp)/"schema.json", base["table"], row, group, mode, form)
                         for group in batches]
                old = base["profiles"][mode][form]
                keys = ["syntaxSha256", "nativeSha256"]
                require(all(parts[0][k] == old[k] for k in keys), (mode, form, "sample changed"))
                if opts.prior:
                    require(parts[0]["reportsSha256"] == old["reportsSha256"]
                            and parts[0]["outcomes"] == old["reasons"], (mode, form, "predecessor mismatch"))
                total = sum((Counter(p["outcomes"]) for p in parts), Counter())
                require(sum(total.values()) == len(names)*len(KINDS), (mode, form, total))
                if not opts.prior:
                    require(total == dict.fromkeys(KINDS, len(names)), (mode, form, total))
                results[mode, form] = dict(outcomes=total, sample=parts[0],
                    **{k: fingerprint([p[k] for p in parts]) for k in keys + ["sourcesSha256", "reportsSha256"]})
                print(mode, form, dict(total), flush=True)
        return results

    workers = min(len(tasks), opts.jobs)
    require(workers > 0, "positive number of workers required")
    with ThreadPoolExecutor(workers) as pool:
        results = {key: val for r in pool.map(worker, [range(i, len(tasks), workers) for i in range(workers)])
                   for key, val in r.items()}
    profiles = {mode: {form: results[mode, form] for form in FORMS} for mode in PATHS}
    require(digest(opts.binary) == exe and digest(opts.local_bin / "postgres") == pg, "binary changed")
    count = len(names) * len(KINDS) * len(tasks)
    return dict(binarySha256=exe, postgresSha256=pg, serverVersion=160015, driverSha256=digest(Path(__file__)),
                baselineSha256=BASE_SHA, prior=opts.prior, names=len(names), namesSha256=fingerprint(names),
                programs=count//len(PATHS), contexts=count, sampleContexts=base["contexts"], paths=PATHS,
                typedChecks=2*count, nativeChecks=2*count, viewChecks=2*count, profiles=profiles)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--prior", action="store_true", help="verify the pinned pre-change executable")
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--report-json", type=Path, required=True)
    args = p.parse_args()
    result = audit(args)
    args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "explicit row call contexts")
