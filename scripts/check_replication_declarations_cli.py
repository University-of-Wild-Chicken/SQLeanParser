#!/usr/bin/env python3
"""Check publication and subscription requirements on a private PostgreSQL 16.15 instance."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_initial_replication_cli import check_malformed, disconnected, local_mode
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import EMPTY
from check_replication_transitions_cli import check_decision
from check_vendored_postgresql_cli import collect

# File, lines, local obstruction, initial SQLSTATE, SQLSTATE with matching
# local objects. Neither SQLSTATE is hard-coded into the compact judgment.
CASES = [
    ("publication", [25, 26], "publish", "42601", "42601"),
    ("publication", [203, 204, 399, 400], "objects", "42P01", "42710"),
    ("publication", [254], "objects", "42704", "42601"),
    ("publication", [419], "objects", "42704", "42P10"),
    ("publication", [547], "objects", "42P01", "22023"),
    ("publication", [559, 563], "objects", "42704", "22023"),
    ("publication", [891], "objects", "22023", "22023"),
    ("publication", [207], "row_filter", "42704", "42804"),
    ("publication", [209], "row_filter", "42704", "42803"),
    ("publication", [213, 240, 242], "row_filter", "42P01", "0A000"),
    ("publication", [216, 218], "row_filter", "42704", "0A000"),
    ("subscription", [19], "connection", "42601", "42710"),
    ("subscription", [82], "connection", "42601", "42601"),
    ("subscription", [26], "publications", "42710", "42710"),
    ("subscription", [202, 213], "publications", "42704", "42710"),
    ("subscription", [54, 55, 56, 57, 58, 59, 60, 61], "startup", "42601", "42601"),
    ("subscription", [70], "settings", "22023", "22023"),
    ("subscription", [104], "settings", "42704", "42602"),
    ("subscription", [108, 260], "settings", "42704", "42601"),
    ("subscription", [141], "settings", "42704", "22023"),
    ("subscription", [167, 182, 253, 279], "settings", "42601", "42601"),
    ("subscription", [119], "skip", "42704", "22023"),
]
PIN = "480c1101f566e4befb157a96b9d94ac68bcc3773badeddcdf5cb98d73e1283a9"
SETUP = [
    "CREATE TABLE testpub_rf_tbl1(a int,b text)", "CREATE TABLE testpub_rf_tbl3(e int)",
    "CREATE TABLE testpub_tbl1(a int)", "CREATE TABLE testpub_tbl5(a int)", "CREATE TABLE testpub_tbl7(a int)",
    "CREATE PUBLICATION testpub5", "CREATE PUBLICATION testpub_fortable",
    "CREATE FUNCTION testpub_rf_func2() RETURNS int AS $$ SELECT 42 $$ LANGUAGE sql IMMUTABLE",
    "CREATE FUNCTION testpub_rf_func1(integer,integer) RETURNS boolean AS $$ SELECT $1 > $2 $$ LANGUAGE sql",
    "CREATE OPERATOR =#> (PROCEDURE = testpub_rf_func1, LEFTARG = integer, RIGHTARG = integer)",
]
CONTROLS = [
    "CREATE PUBLICATION fresh WITH (publish='insert,update')",
    "CREATE PUBLICATION fresh WITH (publish_via_partition_root=1)",
    "CREATE PUBLICATION fresh WITH (publish='insert\f, update')",
    "CREATE PUBLICATION fresh FOR TABLE testpub_tbl1, testpub_tbl1",
    "CREATE PUBLICATION fresh FOR TABLE testpub_tbl1(a)",
    "ALTER PUBLICATION testpub5 DROP TABLE testpub_rf_tbl1",
    "ALTER PUBLICATION testpub5 SET TABLES IN SCHEMA public, TABLE testpub_rf_tbl1 WHERE (a > 0)",
    "ALTER PUBLICATION testpub5 SET TABLE testpub_rf_tbl1 WHERE (length(b) < 4)",
    "ALTER PUBLICATION testpub5 SET TABLE testpub_rf_tbl1 WHERE (a IN (1,2))",
    "ALTER SUBSCRIPTION regress_testsub SKIP (lsn=NONE)",
    "ALTER SUBSCRIPTION regress_testsub SET (binary=1)",
    "ALTER SUBSCRIPTION regress_testsub SET (binary=0x1)",
    "ALTER SUBSCRIPTION regress_testsub SET (binary=0o0)",
    "ALTER SUBSCRIPTION regress_testsub SET (binary=0b0_1)",
    "ALTER SUBSCRIPTION regress_testsub SET (synchronous_commit=local)",
    "ALTER SUBSCRIPTION regress_testsub SET (streaming=parallel)",
    "CREATE SUBSCRIPTION fresh CONNECTION 'dbname=offline' PUBLICATION remote "
    "WITH (connect=false,slot_name=NONE,enabled=false,copy_data=false,create_slot=false)",
]
# These ICONST spellings are valid options. With a fresh replication
# catalog the subscription lookup fails before any local option change.
RADIX = range(11, 14)


def missing_subscription(row):
    plan = row["staticContract"]
    require(row["status"] == "invalid" and code(row) == "postgresql.42704" and row["externalConditions"]
            and row["contextSession"] == dict(rule="subscription-lookup", sqlstate="42704")
            and row["priorDiagnostic"]["code"] == "replication.catalog"
            and plan["operation"] == "subscriptionOptions" and plan["options"] == ["binary"]
            and plan["obligations"] == ["replicationState", "subscription-owner", "local-options", "slot-policy"]
            and "outputReplicationState" not in row, row)


def cases():
    _, _, queries, _ = collect()
    sources = {(file, line): text for text, locations in queries.items() for file, line, _, _ in locations}
    for file, lines, why, initial, seeded in CASES:
        for line in lines:
            source = sources[f"src/test/regress/sql/{file}.sql", line]
            yield source, why, initial, seeded


def offline(db):
    require(not db.execute("""SELECT EXISTS(SELECT FROM pg_subscription WHERE subenabled OR
        subslotname IS NOT NULL OR subconninfo <> 'dbname=offline') OR EXISTS
        (SELECT FROM pg_stat_subscription WHERE pid IS NOT NULL) OR EXISTS
        (SELECT FROM pg_replication_slots)""").fetchone()[0], "expected only inactive local subscriptions")


def observe(db, sql, seeded):
    # The digest below identifies both spellings before any execution.
    # CREATE SUBSCRIPTION may only reach PostgreSQL after these additional
    # offline checks. A malformed connection is independently parsed by libpq.
    mode = local_mode(sql)
    if sql.upper().startswith("CREATE SUBSCRIPTION"):
        require(disconnected(sql) or mode in ("slot-conflict", "malformed"), "publisher connection excluded")
    if mode == "malformed":
        check_malformed(db, sql)
        try:
            db.execute(sql, prepare=True)
        except psycopg.Error as exc:
            return exc.sqlstate
        raise AssertionError("malformed connection was accepted")
    with db.transaction(force_rollback=True):
        if seeded and sql.upper().startswith("ALTER PUBLICATION"):
            db.execute("CREATE PUBLICATION testpub_tbl9")
            if "DROP TABLE" in sql.upper():
                db.execute("ALTER PUBLICATION testpub5 ADD TABLE testpub_rf_tbl1")
        try:
            db.execute(sql, prepare=True)
        except psycopg.Error as exc:
            return exc.sqlstate
        offline(db)
        return "00000"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    cases_ = list(cases())
    n = len(cases_)
    require(n == 42 and len(set(q for q, *_ in cases_)) == n, "replication corpus totals")
    texts = [q for q, *_ in cases_] + CONTROLS
    with TemporaryDirectory() as folder:
        path = Path(folder) / "state.json"
        forms, reports = paired(args.binary, path, {"tables": []}, texts)
        pairs = list(zip(texts, forms, strict=True))
        require(digest(pairs) == PIN, "unreviewed replication inputs")
        require((forms, reports) == paired(args.binary, path, EMPTY, texts), "empty-variable drift")
        counts = Counter(reason for _, reason, *_ in cases_)
        chosen = [next(i for i, row in enumerate(cases_) if row[1] == reason) for reason in counts]
        if not args.baseline:
            chosen.extend(n + i for i in RADIX)
        direct(args.binary, path, [(i, *pairs[i]) for i in chosen], [reports[i] for i in chosen])
        for i, row in enumerate(reports):
            why = None if args.baseline or i >= n else cases_[i][1]
            info = row["staticContract"]
            if not args.baseline and i - n in range(3, 9):
                name = "testpub_tbl1" if i - n < 5 else "testpub_rf_tbl1"
                require(info["kind"] == "replication-prerequisites" and row["status"] == "invalid"
                        and info["obstruction"] == code(row) == "replication.missing_relation"
                        and row["refutation"] == "closed-publication-table" and info["missingRelation"] == [name]
                        and "outputReplicationState" not in row, (i, row))
                continue
            require(info["kind"] == "replication-prerequisites" and info["obstruction"] == why
                    and "outputReplicationState" not in row, (i, row))
            if why:
                require(row["status"] == "invalid" and code(row) == "replication." + why
                        and row["refutation"] == "all-local-replication-catalogs", (i, row))
            elif not args.baseline and i - n in (0, 1, 2, 9, 10, 14, 15, 16):
                check_decision(row, "00000")
            elif not args.baseline and i - n in RADIX:
                missing_subscription(row)
            else:
                require(row["status"] == "unsupported" and code(row) == "replication.catalog", (i, row))
        # The publication controls have no intrinsic conflict. Supplying
        # the tables removes the lookup exclusion without creating a publication.
        tables = [{"name": name, "columns": [{"name": "a", "type": "int"}, {"name": "b", "type": "text"}]}
                  for name in ("testpub_tbl1", "testpub_rf_tbl1")]
        _, matched = paired(args.binary, path, {"tables": tables}, CONTROLS[3:9])
        require(all(r["status"] == "unsupported" and code(r) == "replication.catalog" and
                    r["staticContract"]["obstruction"] is None for r in matched), matched)
        if not args.baseline:
            _, richer = paired(args.binary, path, {"tables": tables}, [CONTROLS[i] for i in RADIX])
            for i, row in zip(RADIX, richer, strict=True):
                require(row["status"] == "unsupported" and "contextSession" not in row
                        and row["diagnostic"] == reports[n + i]["priorDiagnostic"]
                        and row["staticContract"] == reports[n + i]["staticContract"], row)
        _, extra = paired(args.binary, path, dict(EMPTY, other=True), texts[:n])
        require(all(row["status"] == "unsupported" and "refutation" not in row for row in extra), extra)
    with local_cluster(args.local_bin) as db:
        for seeded in (False, True):
            if seeded:
                for sql in SETUP:
                    db.execute(sql)
                for name in ("regress_testsub", "regress_testsub_foo"):
                    db.execute(f"CREATE SUBSCRIPTION {name} CONNECTION 'dbname=offline' PUBLICATION "
                               "testpub,testpub1,remote WITH (connect=false,slot_name=NONE)")
            offline(db)
            if not seeded and not args.baseline:
                for i in RADIX:
                    for sql in pairs[n + i]:
                        require(observe(db, sql, False) == reports[n + i]["contextSession"]["sqlstate"], i)
            for i, pair in enumerate(pairs if seeded else pairs[:n]):
                expected = cases_[i][3 if seeded else 2] if i < n else "00000"
                for sql in pair:
                    actual = observe(db, sql, seeded)
                    require(actual == expected, (seeded, i, expected, actual))
            offline(db)
    print(f"Checked {n} upstream replication pairs in two local inventories, {len(CONTROLS)} valid controls. "
          f"Local exclusions {dict(counts)}")


if __name__ == "__main__":
    main()
