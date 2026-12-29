#!/usr/bin/env python3
"""Replay exact application row overloads for every stock routine name.

The first 44 names reproduce the preceding checkpoint. Test one declaration
at a time in a rollback-only transaction and verify pg_rewrite identities.
Compare both parser versions on original and rendered SQL.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_visible_nominal_rows import KINDS, inputs, native, inventory, declarations, table_snapshot
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_nominal_bodies_cli import BASELINE, BASELINE_SHA, PRIOR
from check_visible_scalar_catalog_cli import PATHS, PROFILE


def projection_names():
    require(digest(BASELINE) == BASELINE_SHA, "row lookup audit changed")
    before = json.loads(BASELINE.read_bytes())
    _, names, choices = declarations()
    sample = before["names"]
    require(sorted(set(choices) | {"abs", "length", "lower", "app_name"}) == sample
            and set(sample) - set(names) == {"app_name"} and before["paths"] == PATHS
            and before["binarySha256"] == PRIOR, "nominal fixture changed")
    return before, sample + sorted(set(names) - set(sample))


def replay(binary, schema, table, path, items):
    contexts = [dict(tables=[table], routineRegistry=dict(searchPath=path, definitions=ddl))
                for _, sql, ddl in items]
    doc = dict(statementContexts=contexts)
    rows = typed(binary, schema, [q for _, q, _ in items], doc)
    printed = typed(binary, schema, [r["canonical"] for r in rows], doc)
    for (_, sql, _), a, b in zip(items, rows, printed, strict=True):
        require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                and all(a[k] == b[k] for k in ("canonical", "ast", "static")), (sql, a, b))
    return rows


def verify(obs, path, prior, current):
    name, kind, outer, result, coll = obs
    column = dict(name="v", type="int32" if result == 23 else "text", nullable=True)
    require(current["status"] == "valid" and current["evidence"] == "declarative-derivation"
            and current["typePrecision"] == "exact" and current["outputColumns"] == [column]
            and current["outputCollations"] == [coll] and current["externalConditions"], (obs, current))
    if prior["status"] == "valid":
        require(prior == current and kind == "field" and prior["qualifiedBinding"] == "table-row-function",
                (obs, prior, current))
        return "retained"
    require(prior["status"] == "unsupported" and current["profile"] == PROFILE, (obs, prior, current))
    field = dict(name=name, qualifier="m", schema="public", searchPath=path, kind="function", stockOid=None,
                 inputs=['"public"."measurements"'], result="integer", variadic=False)
    calls = []
    if kind == "competingLower":
        calls.append(dict(schema=outer, name="lower", kind="function", searchPath=path, variadicNotation=False,
                          inputs=["text"], stockOid=870 if outer == "pg_catalog" else None, result="text"))
    require(current.get("visibleRowFields") == [field] and current.get("visibleRoutines") == calls,
            (obs, field, calls, current))
    return prior["diagnostic"]["code"]


def chunk(opts, db, schema, mode, path, table, names):
    db.execute("SET LOCAL search_path = " + ", ".join(path))
    row, = db.execute("SELECT 'public.measurements'::regtype::oid").fetchone()
    effective = ["pg_catalog", "public"] if mode == "implicit" else path
    groups = [list(inputs(n)) for n in names]
    items = [item for group in groups for item in group]
    before = replay(opts.prior_binary, schema, table, path, items)
    after = replay(opts.binary, schema, table, path, items)
    syntax = [(r["ast"], r["canonical"]) for r in before]
    require(syntax == [(r["ast"], r["canonical"]) for r in after], "typed shapes changed")
    evidence = []
    for i, (name, group) in enumerate(zip(names, groups, strict=True)):
        rows = after[i*len(KINDS):(i+1)*len(KINDS)]
        evidence.extend(native(db, name, group, [r["canonical"] for r in rows], row, mode))
    prior, new = [[r["static"] for r in rows] for rows in (before, after)]
    counts = Counter()
    for obs, a, b in zip(evidence, prior, new, strict=True):
        counts[obs[1] + "/" + verify(obs, effective, a, b)] += 1
    return dict(namesSha256=fingerprint(names), transitions=counts, syntaxSha256=fingerprint(syntax),
                priorReportsSha256=fingerprint(prior), reportsSha256=fingerprint(new),
                nativeSha256=fingerprint(evidence))


def audit(opts):
    baseline, names = projection_names()
    table, subset = baseline["table"], baseline["names"]
    if opts.sample:
        names = subset
    exe, previous = digest(opts.binary), digest(opts.prior_binary)
    require(previous == PRIOR and baseline["postgresSha256"] == digest(opts.local_bin / "postgres"),
            "prior parser or server mismatch")
    batches = [subset] + [names[i:i+48] for i in range(len(subset), len(names), 48)]

    def worker(parts):
        results = []
        with TemporaryDirectory() as folder, local_cluster(opts.local_bin) as db, db.transaction(force_rollback=True):
            require(db.info.server_version == 160015 and inventory(db) == declarations()[1], "wrong stock catalog")
            db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
            for i in parts:
                for mode, path in PATHS.items():
                    require(table_snapshot(db) == table, "table changed")
                    r = chunk(opts, db, Path(folder) / "schema.json", mode, path, table, batches[i])
                    results.append((mode, i, r))
                print("Compared batch", i+1, "of", len(batches), flush=True)
        return results

    profiles = {}
    with ThreadPoolExecutor(opts.jobs) as pool:
        groups = list(pool.map(worker, [range(i, len(batches), opts.jobs)
                                        for i in range(min(len(batches), opts.jobs))]))
    for mode, path in PATHS.items():
        parts = [r for m, _, r in sorted(item for g in groups for item in g) if m == mode]
        old = baseline["profiles"][mode]
        require(parts[0]["priorReportsSha256"] == old["reportsSha256"]
                and all(parts[0][k] == old[k] for k in ("syntaxSha256", "nativeSha256")),
                (mode, "original sample changed"))
        counts = sum((Counter(r["transitions"]) for r in parts), Counter())
        require(sum(counts.values()) == len(names)*len(KINDS), "lost a comparison")
        profiles[mode] = dict(transitions=counts, preserved=counts["field/retained"],
                              priorDeferred=sum(counts.values()) - counts["field/retained"],
                              batchReceiptsSha256=fingerprint(parts), sample=parts[0])
    require(digest(opts.binary) == exe and digest(opts.prior_binary) == previous, "parser changed")
    contexts = len(PATHS) * len(names) * len(KINDS)
    return dict(binarySha256=exe, priorBinarySha256=previous, postgresSha256=baseline["postgresSha256"],
                serverVersion=160015, driverSha256=digest(Path(__file__)), baselineSha256=BASELINE_SHA,
                paths=PATHS, profiles=profiles, programs=contexts//len(PATHS), contexts=contexts,
                names=len(names), namesSha256=fingerprint(names), sampleOnly=opts.sample,
                priorDeferred=sum(p["priorDeferred"] for p in profiles.values()), differences=0, deferred=0,
                preserved=sum(p["preserved"] for p in profiles.values()), typedChecks=contexts*2,
                priorTypedChecks=contexts*2, viewChecks=contexts*2, nativeChecks=contexts*2,
                sourcesSha256=fingerprint([list(inputs(n)) for n in names]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path, required=True)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--jobs", type=int, choices=range(1, 9), default=1)
    parser.add_argument("--sample", action="store_true")
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    report = audit(args)
    args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "matched,", report["priorDeferred"], "new verdicts")
