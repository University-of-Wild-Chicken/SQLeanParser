#!/usr/bin/env python3
"""Verify temporary source and destination resolution against PostgreSQL 16.15."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_object_dependencies_cli import paired
from check_partial_moves_cli import base, fixture, lookup, native
from check_postgresql_grammar_cli import require


SOURCES = [
    "TYPE pg_temp.witness_1", "DOMAIN pg_temp.witness_1", "COLLATION pg_temp.witness_1",
    "CONVERSION pg_temp.witness_1", "STATISTICS pg_temp.witness_1",
    "TEXT SEARCH TEMPLATE pg_temp.witness_1", "TEXT SEARCH CONFIGURATION pg_temp.witness_1",
    "TEXT SEARCH PARSER pg_temp.witness_1", "TEXT SEARCH DICTIONARY pg_temp.witness_1",
    "FUNCTION pg_temp.witness_1()", "ROUTINE pg_temp.witness_1", "PROCEDURE pg_temp.witness_1()",
    "AGGREGATE pg_temp.witness_1(*)", "OPERATOR pg_temp.+ (int, int)",
    "OPERATOR CLASS pg_temp.witness_1 USING btree", "OPERATOR FAMILY pg_temp.witness_1 USING btree",
    "FUNCTION witness_1(pg_temp.witness_1)", "FUNCTION pg_temp.witness_1(pg_temp.witness_1)",
    "TYPE postgres.pg_temp.witness_1",
]
DESTINATIONS = {
    "core": [
        "COLLATION witness_1", "CONVERSION witness_1", "STATISTICS witness_1",
        "TEXT SEARCH DICTIONARY witness_1", "TEXT SEARCH TEMPLATE witness_1",
        "TEXT SEARCH CONFIGURATION witness_1", "TEXT SEARCH PARSER witness_1",
        "OPERATOR CLASS witness_1 USING witness_1", "OPERATOR FAMILY witness_1 USING witness_1",
        "FUNCTION witness_1()", "ROUTINE witness_1", "TYPE _int4",
    ],
    "qualified": ["COLLATION witness_1.witness_1", "CONVERSION witness_1.witness_1",
                  "TYPE witness_1.witness_1", "TEXT SEARCH DICTIONARY witness_1.witness_1"],
    "domain": ["DOMAIN witness_1", "DOMAIN witness_1.witness_1", "TYPE witness_1.witness_1",
               "AGGREGATE witness_1(*)"],
    "procedures": ["PROCEDURE witness_1()", "ROUTINE witness_1()"],
}


def compare(db, args, path, context, queries, tag, results):
    for i, (q, c, row) in enumerate(paired(args, path, context, queries)):
        code = native(db, q)
        case = (tag, q, c, code)
        require(code == native(db, c) and code != "00000", case)
        if args.baseline:
            require(row["status"] == "unsupported", (case, row))
        else:
            require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql." + code
                    and not any(k.startswith("output") for k in row), (case, row))
            if "schemaMoveState" not in context:
                reason = "schema-move-destination" if q.endswith(" pg_temp") else "schema-move-lookup"
                require(row["refutation"] == reason and row["externalConditions"], case)
            if i == 0:
                for text in (q, c):
                    base.checked_report(args.binary, path, text, row)
        results.append(case)


def replay(db, args, path, label, reader, results):
    schemas, _ = fixture.catalog(db)
    if label == "absent":
        targets = [f"ALTER {x} SET SCHEMA {dst}" for x in SOURCES for dst in ("public", "missing")]
    else:
        refs = ["TYPE witness_1", "DOMAIN witness_1"] if reader else DESTINATIONS[label]
        targets = [f"ALTER {x} SET SCHEMA pg_temp" for x in refs]
    for key, state, _ in lookup.inputs(schemas):
        compare(db, args, path, {"tables": [], key: state}, targets, (label, reader, key), results)
    if label == "absent" and not reader:
        full, _ = base.moves(db, schemas["catalogObjects"])
        compare(db, args, path, full, targets + ["ALTER TYPE _int4 SET SCHEMA pg_temp"],
                (label, reader, "full"), results)
    require(db.execute("SELECT pg_my_temp_schema()").fetchone() == (0,), "temporary namespace leaked")


def controls(db, args, path):
    # With TEMP granted or revoked, the role projection for the ordinary
    # function is the same. The actual errors differ, so both stay open.
    for grant in (True, False):
        with db.transaction(force_rollback=True):
            db.execute(fixture.SETUP["core"])
            if not grant:
                db.execute("REVOKE TEMPORARY ON DATABASE postgres FROM PUBLIC")
            db.execute("CREATE ROLE temp_reader; SET LOCAL ROLE temp_reader")
            schemas, _ = fixture.catalog(db)
            text = "ALTER FUNCTION witness_1() SET SCHEMA pg_temp"
            for key, state, _ in lookup.inputs(schemas):
                ctx = {"tables": [], key: state}
                (q, c, row), = paired(args, path, ctx, [text])
                require(row["status"] == "unsupported"
                        and native(db, q) == native(db, c) == ("0A000" if grant else "42501"), (grant, key, row))

    with db.transaction(force_rollback=True):
        schemas, _ = fixture.catalog(db)
        owners = schemas["objectOwners"]
        db.execute("CREATE TEMP TABLE session_probe(x int)")
        active, = db.execute("SELECT current_schemas(true)").fetchone()
        temp = next(n for n in active if n.startswith("pg_temp_"))
        ctx = dict(tables=[], objectOwners=dict(owners, searchPath=active,
                                                usableSchemas=[*owners["usableSchemas"], temp]))
        text = "ALTER TYPE pg_temp.missing SET SCHEMA public"
        (q, c, row), = paired(args, path, ctx, [text])
        require(row["status"] == "unsupported" and native(db, q) == native(db, c) == "42704", row)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    results = []
    with TemporaryDirectory() as tmp, fixture.local(args.local_bin) as db:
        path = Path(tmp) / "catalog.json"
        for label in ["absent", *DESTINATIONS]:
            with db.transaction(force_rollback=True):
                if fixture.SETUP[label]:
                    db.execute(fixture.SETUP[label])
                replay(db, args, path, label, False, results)
                if label in ("domain", "absent"):
                    db.execute("CREATE ROLE reader; SET LOCAL ROLE reader")
                    replay(db, args, path, label, True, results)
        controls(db, args, path)
    counts = dict(sorted(Counter(r[-1] for r in results).items()))
    require(len(results) == 339 and counts == {'0A000': 63, '3F000': 252, '42501': 6, '42809': 4, '42883': 14}
            and base.digest(results) == "703e50389d835b8408228777785764a4a6ff42d0d391074ef3993116537c16c4",
            ("PostgreSQL replay drift", counts, base.digest(results)))
    print("Temporary schema moves", len(results), counts, base.digest(results))


if __name__ == "__main__":
    main()
