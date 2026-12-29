#!/usr/bin/env python3
"""Check every nonempty subset of bare NULL inputs in the fixed PostgreSQL 16.15 catalog."""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_scalar_catalog_casts as casts
import check_catalog_coercions_cli as concrete
import generate_postgresql_scalar_catalog as catalog
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import ROOT, require
from check_postgresql_raw_actions_cli import digest

FIXTURE = ROOT / "fixtures/functions/catalog_nulls.tsv"
SELECTIONS = "ab73a71a531f0361299a8ce4dd24fb1254c479ed2d5d86c1d8a83ba52910e16b"
PRIOR = "afed2aa65c859a10800398f63ad485ac87929d4074a33885a7819c975520cd5d"
OLD_INDEX = "316304fc8f88a6b5c83f8cde5b4a772e95cced6fabf0f3431bd1a21e15ff175c"


def read_index(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def check_selections(facts, rows):
    # The inventory checks every live competitor, including OID and XID
    # signatures. Only the 851 actual winners need entries in this fixture.
    items, observations = [], []
    for (name, args, _, sql), row in zip(casts.null_inputs(), rows, strict=True):
        require(row["sql"] == sql, sql)
        items.append((name, tuple(t or "?" for t in args), sql))
        observations.append((row["state"], int(row["functionOid"]) if row["functionOid"] else None,
                             row["result"] or None, int(row["typmod"]) if row["typmod"] else None,
                             row["collation"] or None))
    winners = {oid for _, oid, *_ in observations if oid}
    require(len(winners) == 851 and winners <= facts.keys(), "unexpected NULL winners")
    fixture = concrete.fixture({oid: facts[oid] for oid in winners}, items, observations)
    require(digest(FIXTURE) == SELECTIONS and fixture == FIXTURE.read_text(), "NULL overload fixture changed")


def transition(row, before, mode):
    old = before[mode]
    if old == "disagreement/collation":
        require(row["sql"].startswith("SELECT pg_catalog.convert_from(") and row["collation"] == "C", row)
        return "correctedCollation"
    if old in ("deferred/function_signature", "deferred/pg_scalar_operands"):
        return "deferredToValid" if row["state"] == "00000" else "deferredToInvalid"
    require(old == row[mode], ("prior NULL decision changed", mode, before, row))
    return "retainedValid" if row["state"] == "00000" else "retainedInvalid"


def check(opts, folder):
    schema = folder / "schema.json"
    with local_cluster(opts.local_bin) as db:
        facts, _, inventory = concrete.inventory(db)
        require(inventory == concrete.INVENTORY, "different pg_proc or cast inventory")
    prior = None
    if opts.prior_binary:
        require(digest(opts.prior_binary) == PRIOR, "wrong baseline")
        path = folder / "before.tsv"
        casts.audit(opts.prior_binary, opts.local_bin, schema, path, nulls=True)
        require(digest(path) == OLD_INDEX, "prior NULL decisions changed")
        prior = read_index(path)
    index = opts.index or folder / "after.tsv"
    result = casts.audit(opts.binary, opts.local_bin, schema, index, nulls=True)
    rows = read_index(index)
    check_selections(facts, rows)
    require(result["native"] == {"00000": 6688, "42725": 190}, "different NULL decisions")
    sole = {(f.name, len(f.inputs)): f.oid for f in facts.values() if f.sole_at_arity}
    competitors = catalog.nullable_competitors()
    groups, other = Counter(), []
    counts = {mode: Counter() for mode in result["profiles"]}
    changes = {mode: Counter() for mode in counts}
    for i, (case, row) in enumerate(zip(casts.null_inputs(), rows, strict=True)):
        name, args, _, sql = case
        key = name, len(args)
        if key in sole:
            require(row["state"] == "00000" and row["functionOid"] == str(sole[key]), (sql, row))
            groups["sole"] += 1
        else:
            other.append(row)
            if key in competitors:
                groups["fixed"] += 1
            else:
                # The preferred-text rule covers these two polymorphic names.
                require(key in (("quote_literal", 1), ("quote_nullable", 1)), ("missing overload set", key))
                groups["polymorphic"] += 1
        if prior:
            require(all(prior[i][k] == row[k] for k in row if k not in counts), ("different native record", sql))
        for mode in counts:
            expected = "matched/valid" if row["state"] == "00000" else "matched/invalid"
            require(row[mode] == expected, (mode, row))
            if prior:
                changes[mode][transition(row, prior[i], mode)] += 1
                if key in sole:
                    counts[mode][prior[i][mode]] += 1
    require(groups == {"sole": 5098, "fixed": 1776, "polymorphic": 4}, groups)
    for mode, profile in result["profiles"].items():
        require(profile["counts"] == {"matched": 6878} and
                profile["sourceSha256"] == profile["canonicalSha256"], (mode, profile))
        if prior:
            require(counts[mode] == {"matched/valid": 2867, "deferred/function_signature": 30,
                                     "deferred/pg_scalar_operands": 2199, "disagreement/collation": 2}, mode)
            require(changes[mode] == dict(retainedValid=3341 if mode == "fresh" else 3369, retainedInvalid=8,
                                          deferredToValid=3345 if mode == "fresh" else 3317,
                                          deferredToInvalid=182, correctedCollation=2), (mode, changes[mode]))
    return dict(result, solePrograms=groups["sole"], groups=groups, priorIndexSha256=OLD_INDEX,
                priorBinarySha256=PRIOR if prior else None, solePriorOutcomes=counts, priorOutcomes=changes,
                outsideSha256=fingerprint(other), inventorySha256=inventory, fixtureSha256=SELECTIONS,
                auditSha256=result["driverSha256"], driverSha256=digest(Path(__file__)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--index", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        report = check(args, Path(directory))
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["programs"], "NULL cases matched in both catalog profiles", report["native"])
