#!/usr/bin/env python3
"""Compare every generated unmarked implicit-cast vector on both paths.

The smaller CI test also checks marked notation and distinct application
signatures. This replay exhausts its cast-substitution population with
the fixed public mirrors. Each worker owns its cluster and schema file.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_visible_implicit_cli as cases
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

BATCH = 256
SIZE = 31928


def finalists(call, stock, edges, categories, preferred):
    """Break equal exact scores using the live pg_type flags.

    The generated inputs have at most one unknown position. A category
    conflict there retains all tied candidates for the common-type test.
    """
    matches = cases.possible(call, stock, edges)
    if len(matches) <= 1:
        return matches

    def score(vector):
        return sum(a == t or (categories[a] == categories[t] and t in preferred)
                   for a, t in zip(call.actual, vector, strict=True) if a != cases.UNKNOWN)

    maximum = max(map(score, matches))
    best = {ts for ts in matches if score(ts) == maximum}
    if cases.UNKNOWN not in call.actual or len(best) == 1:
        return best
    i = call.actual.index(cases.UNKNOWN)
    groups = {categories[ts[i]] for ts in best}
    if "S" in groups or len(groups) == 1:
        category = "S" if "S" in groups else next(iter(groups))
        best = {ts for ts in best if categories[ts[i]] == category}
        best = {ts for ts in best if ts[i] in preferred} or best
    known = set(call.actual) - {cases.UNKNOWN}
    if len(known) == 1 and len(best) > 1:
        source, = known
        inferred = {ts for ts in best if ts[i] == source or (source, ts[i]) in edges}
        if len(inferred) == 1:
            return inferred
    return best


def compare(binary, previous, db, snapshot, items, definitions, types, stock, edges):
    names = {oid: name for oid, name, *_ in types}
    categories = {t: cat for _, t, _, cat, _, _ in types}
    preferred = {t for _, t, _, _, pref, _ in types if pref}
    paths, current, prior = {}, {}, {}
    syntax = None
    for mode, path in cases.PATHS.items():
        tree, rendered, current[mode] = cases.replay(binary, snapshot, items, definitions, path)
        if syntax is not None:
            require((tree, rendered) == (syntax, canonical), "search path changed syntax")
        syntax, canonical = tree, rendered
        contexts = [dict(tables=[], routineRegistry=dict(searchPath=path, definitions=definitions[c.name, ()]))
                    for c in items]
        old = typed(previous, snapshot, [c.sql for c in items], dict(statementContexts=contexts))
        require(fingerprint([(r["ast"], r["canonical"]) for r in old]) == syntax, "prior syntax differs")
        prior[mode] = [r["static"] for r in old]
    observed = cases.observations(db, items, definitions, canonical)
    differences = []
    for mode in cases.PATHS:
        states, winners, changes = Counter(), Counter(), Counter()
        for c, before, r, native in zip(items, prior[mode], current[mode], observed[mode], strict=True):
            states[native[0]] += 1
            if native[0] == "00000":
                winners[native[4]] += 1
            changes[before["status"] + "/" + r["status"]] += 1
            try:
                vectors = finalists(c, stock, edges, categories, preferred)
                require((len(vectors) == 1 and native[0] == "00000") or
                        (len(vectors) > 1 and native[0] == "42725"), (c, native, vectors))
                cases.verify(c, mode, r, native, names, {(c.name, len(c.actual)): vectors}, edges)
            except AssertionError as error:
                differences.append(dict(path=mode, sql=c.sql, native=native, report=r, error=str(error)))
        paths[mode] = dict(states=states, winners=winners, transitions=changes)
    return dict(paths=paths, differences=differences, digest=fingerprint([
        [(c.sql, definitions[c.name, ()]) for c in items], syntax, prior, observed, current]))


def worker(task):
    i, opts = task
    parts = {}
    with TemporaryDirectory() as folder, local_cluster(opts.local_bin) as db:
        snapshot = Path(folder) / "schema.json"
        _, definitions, vectors, types, stock, edges = cases.setup(db)
        require(len(vectors) == SIZE and fingerprint(sorted(vectors.items())) == cases.VECTORS,
                "cast population changed")
        items = [cases.call(name, args, "population") for name, args in sorted(vectors)]
        require(len({c.sql for c in items}) == SIZE, "duplicate SQL")
        for start in range(i * BATCH, SIZE, opts.jobs * BATCH):
            parts[start] = compare(opts.binary, opts.prior_binary, db, snapshot,
                                   items[start:start+BATCH], definitions, types, stock, edges)
            print(start, len(parts[start]["differences"]), flush=True)
    return parts


def audit(opts):
    require(opts.jobs > 0, "jobs must be positive")
    require(digest(opts.prior_binary) == cases.PRIOR, "unexpected comparison binary")
    binary = digest(opts.binary)
    with ProcessPoolExecutor(max_workers=opts.jobs) as pool:
        parts = {i: v for chunk in pool.map(worker, [(j, opts) for j in range(opts.jobs)]) for i, v in chunk.items()}
    require(sorted(parts) == list(range(0, SIZE, BATCH)), "missing batches")
    ordered = [parts[i] for i in sorted(parts)]
    profiles = {}
    for mode in cases.PATHS:
        profile = {key: sum((x["paths"][mode][key] for x in ordered), Counter())
                   for key in ("states", "winners", "transitions")}
        require(sum(profile["states"].values()) == sum(profile["transitions"].values()) == SIZE, mode)
        profiles[mode] = profile
    require(digest(opts.binary) == binary and digest(opts.prior_binary) == cases.PRIOR, "parser changed")
    return dict(binarySha256=binary, priorBinarySha256=cases.PRIOR, serverVersion=160015,
                postgresSha256=digest(opts.local_bin / "postgres"), driverSha256=digest(Path(__file__)),
                witnessesSha256=digest(Path(cases.__file__)), vectorsSha256=cases.VECTORS,
                programs=SIZE, contexts=SIZE * len(profiles), paths=cases.PATHS, profiles=profiles,
                batchSize=BATCH, batchesSha256=fingerprint([x["digest"] for x in ordered]),
                differences=[e for x in ordered for e in x["differences"]])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    report = audit(args)
    args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    require(not report["differences"], ("PostgreSQL comparison", len(report["differences"])))
    print(f'PASS: {report["contexts"]} implicit-cast contexts across both paths')
