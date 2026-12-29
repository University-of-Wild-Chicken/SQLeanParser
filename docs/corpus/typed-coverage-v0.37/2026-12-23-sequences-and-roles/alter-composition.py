#!/usr/bin/env python3
"""Probe PostgreSQL 16.15 ALTER TABLE action composition in an isolated database."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, require


SETUP = "CREATE TABLE t (x int, y text);"
BASE = "ALTER x SET NOT NULL"
PRINTED = 'ALTER COLUMN "x" SET NOT NULL'
# Only these literals go to the disposable server. Each observation after
# x.attnotnull records y storage, compression, statistics, RLS and replica identity.
SETTINGS = [
    ("ALTER y SET STORAGE MAIN", 'ALTER COLUMN "y" SET STORAGE "main"', ("m", "", -1, False, "d")),
    ("ALTER y SET COMPRESSION pglz", 'ALTER COLUMN "y" SET COMPRESSION "pglz"', ("x", "p", -1, False, "d")),
    ("ENABLE ROW LEVEL SECURITY", "ENABLE ROW LEVEL SECURITY", ("x", "", -1, True, "d")),
    ("REPLICA IDENTITY FULL", "REPLICA IDENTITY FULL", ("x", "", -1, False, "f")),
    ("ALTER y SET STATISTICS 5", 'ALTER COLUMN "y" SET STATISTICS 5', ("x", "", 5, False, "d")),
]
FIELDS = ("xNotNull", "yStorage", "yCompression", "yStatistics", "rowSecurity", "replicaIdentity")


def cases():
    yield BASE, PRINTED, (True, "x", "", -1, False, "d")
    for clause, rendered, effect in SETTINGS:
        yield clause, rendered, (False, *effect)
        form = PRINTED + ", " + rendered if "STATISTICS" in clause else None
        yield BASE + ", " + clause, form, (True, *effect)
    yield SETTINGS[0][0] + ", " + BASE, None, (True, *SETTINGS[0][2])


def inspect(binary, mode, sql, status):
    p = subprocess.run([binary, mode], input=sql, text=True, capture_output=True, timeout=30)
    doc = json.loads(p.stdout)
    require(p.returncode == (3 if status == "typed-unavailable" else 0) and
            not p.stderr and doc["status"] == status, (sql, mode, p.returncode, doc))
    return doc


def observe(db, sql, expected):
    from psycopg import pq
    with db.transaction(force_rollback=True):
        db.execute(SETUP)
        parsed = db.pgconn.prepare(b"", sql.encode("utf8"))
        require(parsed.status == pq.ExecStatus.COMMAND_OK, (sql, parsed.error_message))
        require(db.execute(sql, prepare=True).statusmessage == "ALTER TABLE", sql)
        row = db.execute("""SELECT x.attnotnull, y.attstorage, y.attcompression,
                   y.attstattarget, c.relrowsecurity, c.relreplident
            FROM pg_class c JOIN pg_attribute x ON c.oid=x.attrelid AND x.attname='x'
            JOIN pg_attribute y ON c.oid=y.attrelid AND y.attname='y'
            WHERE c.oid='public.t'::regclass""").fetchone()
        require(row == expected, (sql, row, expected))
    require(db.execute("SELECT to_regclass('public.t')").fetchone() == (None,), "failed rollback")
    return dict(prepare="COMMAND_OK", sqlstate="00000", **dict(zip(FIELDS, row, strict=True)))


def check(binary, db, clause, form, expected):
    sql = "ALTER TABLE t " + clause + ";"
    raw = inspect(binary, "--postgres-grammar", sql, "grammar-accepted")
    require(raw["postgresqlCommit"] == COMMIT and raw["sql"] == sql and
            raw["sourcePreservation"] == "exact" and raw["statementFamilies"] == ["AlterTableStmt"], sql)
    doc = inspect(binary, "--postgres-typed", sql, "typed" if form else "typed-unavailable")
    row = dict(sql=sql, grammar=raw["status"], status=doc["status"], native=observe(db, sql, expected))
    if form is None:
        require("SQLean.PostgresScript.Error.typed" in doc["diagnostic"] and "statements" not in doc, doc)
        return dict(row, diagnostic=doc["diagnostic"])
    rendered = 'ALTER TABLE "t" ' + form + ";"
    item, = doc["statements"]
    again, = inspect(binary, "--postgres-typed", rendered, "typed")["statements"]
    require(item["canonical"] == rendered == again["canonical"] and item["ast"] == again["ast"] and
            item["static"] == again["static"] and item["static"]["diagnostic"]["code"] == "postgresql.42P01", sql)
    require(row["native"] == observe(db, rendered, expected), sql)
    return dict(row, canonical=rendered, freshDatabaseDiagnostic="postgresql.42P01")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, required=True)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--report-json", type=Path, required=True)
    args = p.parse_args()
    before = sha256(args.binary.read_bytes()).hexdigest()
    with local_cluster(args.local_bin) as db:
        db.execute("CREATE ROLE syntax_probe NOLOGIN")
        db.execute("GRANT USAGE, CREATE ON SCHEMA public TO syntax_probe")
        db.execute("SET ROLE syntax_probe")
        meta = db.execute("""SELECT current_setting('server_version_num')::int,
            current_setting('standard_conforming_strings'), current_setting('server_encoding'),
            current_user, rolsuper FROM pg_roles WHERE rolname=current_user""").fetchone()
        require(meta == (160015, "on", "UTF8", "syntax_probe", False), meta)
        rows = [check(args.binary, db, *case) for case in cases()]
    counts = Counter(r["status"] for r in rows)
    require(counts == {"typed": 7, "typed-unavailable": 5}, counts)
    require(sha256(args.binary.read_bytes()).hexdigest() == before, "parser changed")
    report = dict(parserSha256=before, postgres=meta[0], standardConformingStrings=meta[1],
                  serverEncoding=meta[2], actor=meta[3], superuser=meta[4], setup=SETUP, counts=counts,
                  staticContext="CLI fresh database without t. Native observations use setup before ALTER.",
                  records=rows)
    args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(counts)


if __name__ == "__main__":
    main()
