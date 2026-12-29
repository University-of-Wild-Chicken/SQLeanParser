#!/usr/bin/env python3
"""Check bare NULLs mixed with implicit casts on closed fixed PostgreSQL 16.15 arities.

Remove vectors already covered by erasing declared inputs in the NULL survey.
A supplemental declaration may win even if its input type is outside the
generated source types. PostgreSQL analyzes each call without executing it.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_scalar_catalog_casts as casts
import check_catalog_coercions_cli as concrete
import generate_postgresql_scalar_catalog as catalog
from check_assurance_cli import EXE
from check_catalog_nulls_cli import PRIOR
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import ROOT, require
from check_postgresql_raw_actions_cli import digest

FIXTURE = ROOT / "fixtures/functions/catalog_mixed_nulls.tsv"
SELECTIONS = "12a62d2b7542c67aa75a39867269c7527734b67c136899ba3558961884e56ddb"
SOURCES = "2e0611bd34e171fae50e23679ea5dcb00c3d68d9a5c0f5e4b3d05274fd343404"
SYNTAX = "2dcf2a89c0bda436471e1596b17d99017192e0d4aa21e3fc2c494e5917d93918"
DESCRIPTORS = "26291bd0695572667cbe5bc62c8341ca10c6f60bf4183bd66d69eb82597b103f"
BEFORE = {
    "fresh": "177764933e3f5a22f948622dac3e94ff36e9c73ded09a714f0391132e39e723a",
    "explicit": "362d90ecd6ef4676aed82e3bb102e494435b1de9950223bd0df9ae943ee3c101",
}


def inventory(db):
    facts, _, inventory_sha = concrete.inventory(db)
    extras = catalog.nullable_competitors()
    require(inventory_sha == concrete.INVENTORY and len(extras) == 73, "closed arities changed")
    facts.update((f.oid, f) for group in extras.values() for f in group)
    eligible = [f for f in facts.values() if (f.name, len(f.inputs)) in extras]

    # None of these closed declarations have an array target. OID and XID
    # can occur as formal parameters but are never actual source types.
    targets = {t for f in eligible for t in f.inputs}
    require(targets <= catalog.LEAN_TYPE.keys() | {"oid", "xid"}, targets)
    domains = {t: {"", t} if t in catalog.LEAN_TYPE else {""} for t in targets}
    edges = db.execute("""
        SELECT a.typname, b.typname FROM pg_cast c
        JOIN pg_type a ON a.oid=c.castsource JOIN pg_type b ON b.oid=c.casttarget
        WHERE c.castcontext='i' AND a.typname=ANY(%s) AND b.typname=ANY(%s)
        """, (sorted(catalog.LEAN_TYPE), sorted(targets))).fetchall()
    for source, target in edges:
        domains[target].add(source)
    require(domains["oid"] == {"", "int2", "int4", "int8"} and domains["xid"] == {""}, domains)

    prior = {(name, len(args), args) for name, args, _, _ in casts.null_inputs()}
    vectors = {(f.name, len(f.inputs), args) for f in eligible
               for args in product(*(domains[t] for t in f.inputs)) if "" in args}
    mixed = vectors - prior
    require(len(vectors) == 6424 and len(mixed) == 5536, "mixed NULL population changed")
    items = []
    for name, _, args in sorted(mixed):
        actual = tuple(t or "?" for t in args)
        inputs = [f"CAST(NULL AS {concrete.type_sql(t)})" if t else "NULL" for t in args]
        for marked in (False, True):
            if marked:
                inputs[-1] = "VARIADIC " + inputs[-1]
            items.append((name, actual, f"SELECT pg_catalog.{name}({', '.join(inputs)}) AS v"))
    return facts, items, inventory_sha


def run(options, directory):
    binary, prior = options.binary, options.prior_binary
    h = digest(binary)
    if prior:
        require(digest(prior) == PRIOR, "wrong baseline")
    with local_cluster(options.local_bin) as db:
        facts, items, inventory_sha = inventory(db)
        sources = [sql for _, _, sql in items]
        require(len(sources) == len(set(sources)) == 11072 and fingerprint(sources) == SOURCES,
                "mixed NULL sources changed")
        observations = [casts.observe(db, sql) for sql in sources]
        winners = {oid for _, oid, *_ in observations if oid}
        require(fingerprint(observations) == DESCRIPTORS and winners <= facts.keys(),
                "native mixed NULL observations changed")
        fixture = concrete.fixture({oid: facts[oid] for oid in winners}, items, observations)
        require(digest(FIXTURE) == SELECTIONS and fixture == FIXTURE.read_text(),
                "mixed NULL pg_proc selection drift")
        supplemental = winners - {f.oid for f in catalog.selected()}
        extra_count = sum(oid in supplemental for _, oid, *_ in observations)
        require((len(winners), len(supplemental), extra_count) == (153, 58, 2726), "different winning overloads")
        with ThreadPoolExecutor(max_workers=2) as pool:
            runs = {mode: pool.submit(concrete.profile, mode, options, directory, sources, observations, SYNTAX, BEFORE)
                    for mode in ("fresh", "explicit")}
            profiles = {mode: task.result()[0] for mode, task in runs.items()}
        canonical = runs["fresh"].result()[1]
        require(canonical == runs["explicit"].result()[1], "different canonical spellings")
        for sql, view in zip(canonical, observations, strict=True):
            require(casts.observe(db, sql) == view, ("native spelling drift", sql, view))
    require(digest(binary) == h and (not prior or digest(prior) == PRIOR), "changed parser")
    return dict(binarySha256=h, priorBinarySha256=PRIOR if prior else None, driverSha256=digest(Path(__file__)),
                serverVersion=160015, postgresSha256=digest(options.local_bin / "postgres"),
                names=len({n for n, _, _ in items}), arities=len({(n, len(a)) for n, a, _ in items}),
                argumentVectors=len(items) // 2, programs=len(items), winners=len(winners),
                supplementalOids=len(supplemental), supplementalPrograms=extra_count,
                inventorySha256=inventory_sha, fixtureSha256=SELECTIONS, sourcesSha256=SOURCES, syntaxSha256=SYNTAX,
                nativeSha256=DESCRIPTORS, native=Counter(o[0] for o in observations), profiles=profiles)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as temp:
        result = run(args, Path(temp))
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    for mode, data in result["profiles"].items():
        print(result["programs"], mode, data["source"]["counts"], data["source"].get("transitions", {}))
