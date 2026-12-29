#!/usr/bin/env python3
"""Compare closed-target ALTER and fresh-table prerequisites with PostgreSQL 16.15."""
import argparse
from collections import Counter
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_closed_alter_cli import lookup
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import EMPTY
from check_table_declaration_defects_cli import execute
from check_vendored_postgresql_cli import collect

REVIEWED = "aa1c2a8f9f1490aaf852566b8e54049b238e65bc90b4fe7add7ea38f797a8cae"
ALTER = {
    "dblink": [525],
    "alter_table": [894, 896, 902, 1391, 2288, 2292, 2296, 2642],
    "event_trigger": [430],
    "fast_default": [78, 84, 89, 94, 100, 107, 114, 120, 125, 130, 135, 140, 145, 188, 193, 198, 204, 211, 219, 226, 391],
    "foreign_key": [1182, 1186, 1190, 1195, 1655, 2146],
    "generated": [480],
    "indexing": [414, 415, 457, 458, 472, 474, 764],
    "inherit": [380], "insert": [478, 500], "insert_conflict": [396, 494], "publication": [428],
    "triggers": [1666, 1670], "update": [195, 196],
}
# Server diagnostics here are observations for a fresh database. The
# compact declaration proof permits a different error to precede a defect.
CREATE = [
    ("alter_table", [1545], "0A000", "storage_shape"),
    ("collate.icu.utf8", [36], "42804", "storage_shape"),
    ("collate.linux.utf8", [38], "42804", "storage_shape"),
    ("collate", [23], "42804", "storage_shape"),
    ("compression", [40], "0A000", "storage_shape"),
    ("compression", [148], "22023", "storage_shape"),
    ("constraints", [150], "42P10", "field_binding"),
    ("create_table", [134], "42P20", "field_binding"),
    ("create_table", [143, 164], "42P17", "field_binding"),
    ("create_table", [159], "42703", "field_binding"),
    ("create_table", [169, 173], "42P16", "field_binding"),
    ("create_table", [664], "42809", "storage_shape"),
    ("generated", [18, 19, 21, 438, 439, 440, 441, 442], "42P17", "field_binding"),
    ("generated", [25], "42703", "field_binding"),
    ("generated", [39], "42P10", "field_binding"),
    ("indexing", [549, 550], "0A000", "field_binding"),
    ("create_table", [384, 385, 388, 408, 508, 510], "42P01", "bound_shape"),
    ("insert", [540, 541, 542], "42P01", "bound_shape"),
]
PARENTS = [
    "CREATE TABLE range_parted (a text) PARTITION BY RANGE (a)",
    "CREATE TABLE hash_parted (a text) PARTITION BY HASH (a)",
    "CREATE TABLE hash_parted2 (a int) PARTITION BY HASH (a)",
    "CREATE TABLE mcrparted (a int,b int,c int) PARTITION BY RANGE (a,b,c)",
]
CONTROL = [
    "CREATE TABLE t (a int, b int GENERATED ALWAYS AS (a * 2) STORED) PARTITION BY RANGE (a)",
    "CREATE TABLE t (t int, b int GENERATED ALWAYS AS (t * 2) STORED) PARTITION BY RANGE ((t))",
    "CREATE TABLE t (a int, b int GENERATED ALWAYS AS (a(t)) STORED) PARTITION BY RANGE ((a(t)))",
    "CREATE TABLE t (a int, b int) PARTITION BY LIST ((t))",
    "CREATE TABLE t (a int PRIMARY KEY) PARTITION BY RANGE ((a))",
    "CREATE TABLE t (a int CHECK (tableoid IS NOT NULL))",
    "CREATE TABLE t (a int, b int GENERATED ALWAYS AS (tableoid) STORED)",
    'CREATE TABLE t (a text COMPRESSION "default")',
    "CREATE TABLE t (a int STORAGE PLAIN, b text STORAGE EXTENDED)",
    "CREATE TABLE t (a text COLLATE \"C\")",
    "CREATE TABLE t PARTITION OF hash_parted2 FOR VALUES WITH (MODULUS 4, REMAINDER 3)",
    "CREATE TABLE t PARTITION OF mcrparted FOR VALUES FROM (1, MINVALUE, MINVALUE) TO (1, MAXVALUE, MAXVALUE)",
    "CREATE TABLE t PARTITION OF range_parted FOR VALUES FROM (MINVALUE) TO (MAXVALUE)",
]


def cases():
    _, _, queries, _ = collect()
    sources = {(file, line): text for text, locations in queries.items() for file, line, _, _ in locations}

    def source(stem, line):
        path = "contrib/dblink/sql" if stem == "dblink" else "src/test/regress/sql"
        return sources[f"{path}/{stem}.sql", line]

    for stem, lines in ALTER.items():
        for no in lines:
            yield source(stem, no), "42P01", "postgresql.42P01"
    for stem, lines, state, reason in CREATE:
        for no in lines:
            yield source(stem, no), state, "ddl." + reason


def controls(db, binary, path):
    # Match the control database, where partition parents already exist.
    tables = [dict(name=name, columns=[dict(name=n, type=typ) for n in fields])
              for name, typ, fields in (("range_parted", "text", "a"), ("hash_parted", "text", "a"),
                                        ("hash_parted2", "integer", "a"), ("mcrparted", "integer", "abc"))]
    for snapshot, queries in [({"tables": []}, CONTROL[:-3]), ({"tables": tables}, CONTROL[-3:])]:
        forms, reports = paired(binary, path, snapshot, queries)
        for a, b, result in zip(queries, forms, reports, strict=True):
            require(result["status"] in ("valid", "unsupported") and "refutation" not in result, (a, result))
            require(execute(db, a, "t") == execute(db, b, "t") == "00000", (a, b))
    text = "ALTER TABLE obj ADD COLUMN n int, DROP COLUMN old"
    before = dict(name="obj", columns=[dict(name="old", type="integer")])
    owner = dict(before, name="base", primaryKey=["old"])
    for snapshot in (dict(tables=[before]), dict(tables=[owner]),
                     dict(tables=[dict(owner, namedKeys={"obj": ["old"]})]),
                     dict(tables=[], other=True)):
        _, (report,) = paired(binary, path, snapshot, [text])
        require(code(report) == "ddl_shape", (snapshot, report))
    guarded = text.replace("TABLE obj", "TABLE IF EXISTS obj")
    forms, (system, skipped) = paired(binary, path, EMPTY, [text.replace("obj", "pg_class"), guarded])
    require(system["status"] == "unsupported" and "skipped" not in system, system)
    lookup(skipped, True)
    require(skipped["staticContract"]["missingTable"] == "obj", skipped)
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE obj(old integer)")
        require(execute(db, text, "obj") == "00000", text)
    require(execute(db, guarded, "obj") == execute(db, forms[1], "obj") == "00000", guarded)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    rows = list(cases())
    counts = Counter(reason for _, _, reason in rows)
    require(counts == {"postgresql.42P01": 55, "ddl.field_binding": 19, "ddl.storage_shape": 7,
                       "ddl.bound_shape": 9}, counts)
    original = [q for q, _, _ in rows]
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        path = Path(folder) / "state.json"
        forms, reports = paired(args.binary, path, {"tables": []}, original)
        require(digest(sorted(zip(original, forms, strict=True))) == REVIEWED, "unreviewed DDL")
        require((forms, reports) == paired(args.binary, path, EMPTY, original), "empty-variable drift")
        sample = [next(i for i, r in enumerate(rows) if r[2] == reason) for reason in counts
                  if reason.startswith("ddl.")]
        direct(args.binary, path, [(i, original[i], forms[i]) for i in sample],
               [reports[i] for i in sample])
        bounds = []
        guarded = []
        missing_parents = set()
        for (q, state, reason), rendered, report in zip(rows, forms, reports, strict=True):
            for text in [q, rendered]:
                observed = execute(db, text, "unused")
                require(state == observed, (text, state, observed))
            if args.baseline:
                require(report["status"] == "unsupported" and code(report) == "ddl_shape", (q, report))
            else:
                require(report["status"] == "invalid" and code(report) == reason, (q, report))
                if reason.startswith("ddl."):
                    require(report["refutation"] == "table-declaration"
                            and report["staticContract"]["resolution"] == "declaration-refutation", report)
            if reason == "ddl.bound_shape":
                bounds.extend([q, rendered])
            if reason.startswith("ddl."):
                if reason == "ddl.bound_shape":
                    missing_parents.add(len(guarded))
                guarded.append(re.sub(r"^create table ", "CREATE TABLE IF NOT EXISTS ", q, flags=re.I))
        forms, reports = paired(args.binary, path, EMPTY, guarded)
        from check_isolated_registrations_cli import initial_table_history
        fresh = {3: "42804", 6: "42P10", 10: "42703", 23: "42P10", 24: "0A000", 25: "0A000"}
        for i, (q, form, report) in enumerate(zip(guarded, forms, reports, strict=True)):
            if i in fresh and not args.baseline:
                # With no relation, verify the actual definition error. An
                # occupied target must still skip the same invalid definition.
                report = initial_table_history(report, fresh[i], "partition-column" if i == 10 else "heap")
                require(execute(db, q, "unused") == execute(db, form, "unused") == fresh[i], q)
            if i in missing_parents and not args.baseline:
                from check_definition_lookup_cli import refusal
                report = refusal(report, "table", "42P01")
                require(execute(db, q, "unused") == execute(db, form, "unused") == "42P01", q)
            info = report["staticContract"]
            require(code(report) == "ddl_shape" and info["guarded"], (q, report))
            for text in [q, form]:
                require(execute(db, text, info["target"][0], occupied=True) == "00000", text)
        for ddl in PARENTS:
            db.execute(ddl)
        states = Counter(execute(db, text, "unused") for text in bounds)
        require(states == {"42P16": 10, "42P17": 2, "42804": 6}, states)
        controls(db, args.binary, path)
    print(f"Checked {len(rows)} upstream DDL pairs, {len(guarded)} guarded pairs and "
          f"{len(CONTROL)} valid CREATE controls. Bound errors with parents present {dict(states)}.")


if __name__ == "__main__":
    main()
