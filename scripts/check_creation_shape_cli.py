#!/usr/bin/env python3
"""Compare partial CREATE TABLE decisions on private PostgreSQL 16.15."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_creation_lookup_cli import compare, snapshot
from check_definition_prerequisites_cli import code, digest, direct, paired
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_table_creation_prerequisites_cli import SETUP, START, observe

# These generated statements were deferred even with the real temporary
# identity. The tests below omit that unrelated information entirely.
OCCUPIED = [313, 1259, 1260, 1262, 1268, 1295, 1329, 1332, 1334, 1336, 1340,
            1362, 1366, 1367, *range(1594, 1618)]
REPEATED = [1362, 1366, 1367]
COMMIT = [1301, 1302, 1303, 1319, 1320, 1321]
CREATES = [
    "CREATE UNLOGGED TABLE fresh (dt date, n bigint)",
    "CREATE TABLE fresh (i int) WITHOUT OIDS",
    "CREATE UNLOGGED TABLE fresh ()",
]
GUARDED = [
    "CREATE TABLE IF NOT EXISTS witness_1 () WITH (fakeoption)",
    "CREATE TABLE IF NOT EXISTS witness_1 () INHERITS (witness_1, witness_1)",
    "CREATE TABLE IF NOT EXISTS witness_1 (CHECK (DEFAULT))",
    "CREATE TABLE IF NOT EXISTS witness_1 PARTITION OF witness_1 FOR VALUES IN (DEFAULT)",
]
CONTROLS = [
    "CREATE TEMP TABLE fresh ()",
    "CREATE TABLE fresh (LIKE witness_1 INCLUDING ALL)",
    "CREATE TABLE fresh () USING missing",
    "CREATE TABLE fresh () TABLESPACE missing",
]
REVIEWED = "7b953424c4ad24cb3f153bb3e4a594b078ef64ceb225c614029609f8ca639823"


def groups():
    raw = probes()
    for name, indexes, result in [("pub", OCCUPIED, "ddl.occupied"),
                                  ("simple", REPEATED, "ddl.repeated_column"),
                                  ("type", COMMIT, "ddl.permanent_commit"),
                                  ("zero", REPEATED, "deferred")]:
        calls = [(i, raw[i]["sql"], result) for i in indexes]
        if name == "simple":
            calls += [(q, q, "created") for q in CREATES]
            calls += [(q, q, "ddl.declaration") for q in GUARDED]
            calls += [(q, q, "deferred") for q in CONTROLS]
        yield name, calls


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    records, counts = [], Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        path = Path(tmp) / "namespace.json"
        for name, calls in groups():
            with db.transaction(force_rollback=True):
                for sql in START + SETUP[name]:
                    db.execute(sql)
                before = snapshot(db, "namespace-only")
                forms, reports = paired(args.binary, path, before, [sql for _, sql, _ in calls])
                for (i, sql, expected), form, row in zip(calls, forms, reports, strict=True):
                    actual = observe(db, sql)
                    require(actual == observe(db, form), ("canonical execution", name, i))
                    outcome = compare(row, before, actual, (name, i))
                    require(outcome == ("deferred" if args.baseline else expected),
                            (name, i, outcome, expected, code(row)))
                    records.append([name, i, sql, form, actual[0], expected])
                    counts[expected] += 1
                # Exercise both assurance levels and both spellings for each outcome.
                sample = {}
                for (i, sql, expected), form, row in zip(calls, forms, reports, strict=True):
                    sample.setdefault(expected, ((i, sql, form), row))
                pairs, selected = zip(*sample.values(), strict=True)
                direct(args.binary, path, pairs, selected)
                require(snapshot(db, "namespace-only") == before, (name, "rollback"))
    require(digest(records) == REVIEWED, (digest(records), counts))
    print("CREATE TABLE registration", len(records), dict(sorted(counts.items())), digest(records))


if __name__ == "__main__":
    main()
