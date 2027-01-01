#!/usr/bin/env python3
"""Compare CREATE TABLE declaration failures and guarded skips with PostgreSQL 16.15."""
import argparse
from collections import Counter
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg
from psycopg import sql

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import EMPTY
from check_vendored_postgresql_cli import collect

# File and line in src/test/regress/sql, observed error on a fresh database,
# and the declaration reason, which is independent of the diagnostic order.
CASES = [
    ("create_am", [128], "0A000", "partition_rules"),
    ("create_table", [58, 59], "0A000", "heap_setting"),
    ("create_table", [75, 76, 77, 79, 83], "0A000", "column_rules"),
    ("create_table", [107, 112], "42P17", "partition_rules"),
    ("create_table", [118, 139], "0A000", "partition_rules"),
    ("create_table", [200], "42P16", "partition_rules"),
    ("generated", [15, 34, 35], "42601", "column_rules"),
    ("generated", [43], "42P20", "column_rules"),
    ("generated", [44, 412], "0A000", "column_rules"),
    ("identity", [34, 37, 40, 370, 371], "42601", "column_rules"),
    ("identity", [355], "0A000", "column_rules"),
    ("indexing", [536, 537, 538, 539, 546], "0A000", "partition_rules"),
    ("reloptions", [8, 9, 10, 11, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 28, 31, 95],
     "22023", "heap_setting"),
]
REVIEWED = "f13d21b3494c0ff050c42c607e7787f384e866fbbed2f219aae1fe6273de5faa"
# Guarded declarations resolved by the initial heap rules on a vacant target.
GUARDED_HEAP = {10, 11, 12, 16, *range(25, 44), 46}
CONTROLS = [
    "(a int) WITH (fillfactor=10)", "(a int) WITH (fillfactor=100)",
    "(a int) WITH (fillfactor=10.1)", "(a int) WITH (fillfactor=1e2)",
    "(a text) WITH (toast.autovacuum_enabled=false)",
    "(a int) WITH (autovacuum_enabled=-0)", "(a int) WITH (autovacuum_enabled=0x1)",
    "(a int) WITH (autovacuum_analyze_scale_factor=100.000000000000001)",
    "(a int) WITH (autovacuum_enabled=f)", "(a int) WITH (oids=false)",
    "(a int NOT NULL GENERATED ALWAYS AS IDENTITY)",
    "(a int DEFAULT 2, b int GENERATED ALWAYS AS (a + 1) STORED)",
    "(a int, b int, UNIQUE (b, a)) PARTITION BY RANGE (a, b)",
    "(a int UNIQUE) PARTITION BY RANGE ((a))",
    "(a int CHECK (a>0)) PARTITION BY LIST (a)",
    "(a int, b int) PARTITION BY HASH (a,b)",
]


def reviewed():
    _, _, sources, _ = collect()
    by_location = {(path, line): source for source, places in sources.items()
                   for path, line, _, _ in places}
    cases = [(by_location[f"src/test/regress/sql/{file}.sql", line], state, "ddl." + reason)
             for file, lines, state, reason in CASES for line in lines]
    require(len(cases) == len(set(cases)) == 47, "incomplete CREATE TABLE inputs")
    return cases


def execute(db, text, target, occupied=False, hidden=False):
    with db.transaction(force_rollback=True):
        if occupied:
            db.execute(sql.SQL("CREATE TABLE {} (marker int)").format(sql.Identifier(target)))
            original = db.execute("SELECT %s::regclass::oid", (target,)).fetchone()
        if hidden:
            db.execute("SET LOCAL search_path TO ''")
        try:
            db.execute(text, prepare=True)
        except psycopg.Error as exc:
            return exc.sqlstate
        if occupied:
            require(original == db.execute("SELECT %s::regclass::oid", (target,)).fetchone() and
                    db.execute("SELECT attname FROM pg_attribute WHERE attrelid=%s AND attnum>0",
                               original).fetchall() == [("marker",)], ("changed relation", text))
        return "00000"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    cases = reviewed()
    names = [q for q, _, _ in cases]
    guarded = [re.sub(r"^create table ", "CREATE TABLE IF NOT EXISTS ", q, flags=re.I) for q in names]
    controls = ["CREATE TABLE probe " + tail for tail in CONTROLS]
    with TemporaryDirectory() as folder:
        path = Path(folder) / "state.json"
        texts = names + guarded + controls
        forms, reports = paired(args.binary, path, {"tables": []}, texts)
        require((forms, reports) == paired(args.binary, path, EMPTY, texts), "empty variable drift")
        n = len(names)
        require(digest(sorted(zip(names, forms[:n], strict=True))) == REVIEWED, "unreviewed table pairs")
        for i, (_, state, expected) in enumerate(cases):
            before, after = reports[i], reports[n+i]
            contract = before["staticContract"]
            require(code(before) == expected and before["status"] == contract["status"] == "invalid"
                    and before["refutation"] == "table-declaration" and not contract["guarded"]
                    and contract["resolution"] == "declaration-refutation", (i, before))
            require("refutation" not in after and after["staticContract"]["target"] == contract["target"]
                    and after["staticContract"]["guarded"] and after["staticContract"]["status"] == "unsupported",
                    (i, after))
            if i in GUARDED_HEAP:
                from check_isolated_registrations_cli import initial_table_history
                after = initial_table_history(after, state, "heap-fillfactor" if i == 30 else "heap")
            elif i in (18, 24):  # Guarded partition identity overrides.
                from check_definition_lookup_cli import refusal
                after = refusal(after, "table", state)
            require(code(after) == "ddl_shape" and after["status"] == "unsupported", (i, after))
        for i in range(2*n, len(reports)):
            require(reports[i]["status"] in ("valid", "unsupported") and "refutation" not in reports[i],
                    (texts[i], reports[i]))
        indices = [0, 1, 3, n, n+1, n+3, n+10, n+30]
        direct(args.binary, path, [(i, texts[i], forms[i]) for i in indices], [reports[i] for i in indices])
        hidden = Counter()
        with local_cluster(args.local_bin) as db:
            for i, (source, state, _) in enumerate(cases):
                target, = reports[i]["staticContract"]["target"]
                for original, skip in [(source, guarded[i]), (forms[i], forms[i+n])]:
                    require(execute(db, original, target) == execute(db, skip, target) == state,
                            ("fresh table", original, state))
                    require(execute(db, skip, target, occupied=True) == "00000", ("skip", skip))
                    failure = execute(db, original, target, hidden=True)
                    require(failure not in ("00000", "57014", None), ("no creation schema", original))
                    hidden[failure] += 1
            for text in controls + forms[2*n:]:
                require(execute(db, text, "probe") == "00000", ("valid declaration", text))
        require(hidden["3F000"] > 0, hidden)
    print(f"{n} upstream CREATE TABLE refusals, {n} guarded variants and {len(controls)} controls passed "
          f"on PostgreSQL 16.15. No creation schema: {dict(hidden)}")


if __name__ == "__main__":
    main()
