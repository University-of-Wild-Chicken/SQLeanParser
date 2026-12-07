#!/usr/bin/env python3
"""Check prepared and directly written query destinations against a stock PG16 catalog."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT, EXIT_CODES
from check_postgresql_cli import connection
from check_prepared_materialization_cli import EXPLAIN, SETUP, canon, invoke, metadata, native, post

PROFILE = "sqlean-pg16-query-materialization-v0.1"
CASES = [
    ("CREATE TEMP TABLE dst AS SELECT", None),
    ("CREATE LOCAL TEMP TABLE dst ON COMMIT DELETE ROWS AS SELECT * FROM app.seed", None),
    ("CREATE GLOBAL TEMPORARY TABLE dst(a) ON COMMIT DROP AS SELECT 3 WITH NO DATA", None),
    ("CREATE UNLOGGED TABLE dst (a,b) USING heap WITH (fillfactor=76) AS SELECT * FROM app.seed", None),
    ("CREATE TABLE dst WITHOUT OIDS TABLESPACE pg_default AS VALUES (2),(4)", None),
    ("CREATE TABLE dst WITH (autovacuum_enabled) AS SELECT 1", None),
    ("CREATE TABLE dst WITH (oids=false) AS SELECT 1", None),
    ("CREATE TABLE dst USING heap TABLESPACE regress_tblspace AS SELECT 1", None),
    ("CREATE MATERIALIZED VIEW dst(a,b) USING heap WITH (fillfactor=72) AS SELECT id,note FROM app.seed", None),
    ("CREATE MATERIALIZED VIEW dst USING heap AS SELECT 1 AS a WITH NO DATA", None),
    ("CREATE TABLE IF NOT EXISTS app.as_select1 USING bad AS SELECT 1", None),
    ("CREATE TABLE app.as_select1 USING bad AS SELECT 1", "42P07"),
    ("CREATE TABLE dst(x,y) USING bad AS SELECT 1", "42601"),
    ("CREATE TABLE dst (x,x) USING heap AS SELECT 1,2", "42701"),
    ("CREATE TABLE dst USING no_such_am AS SELECT 1", "42704"),
    ("CREATE TABLE dst USING btree AS SELECT 1", "55000"),
    ("CREATE TABLE dst TABLESPACE missing_space AS SELECT 1", "42704"),
    ("CREATE TEMP TABLE app.dst AS SELECT 1", "42P16"),
    ("CREATE TABLE dst ON COMMIT PRESERVE ROWS AS SELECT 1", "42P16"),
    ("CREATE TABLE dst WITH (witness) AS SELECT", "22023"),
    ('CREATE TABLE dst WITH ("Fillfactor"=10) AS SELECT 1', "22023"),
    ("CREATE TABLE dst WITH (fillfactor=2) AS SELECT 1", "22023"),
    ("CREATE TABLE dst WITH (fillfactor=20,fillfactor=80) AS SELECT 1", "22023"),
    ("CREATE TABLE dst WITH (oids) AS SELECT 1", "0A000"),
    ("CREATE UNLOGGED MATERIALIZED VIEW dst AS SELECT 1", "0A000"),
    ("CREATE MATERIALIZED VIEW pg_temp.dst USING heap AS SELECT 1", "42501"),
    ("CREATE TABLE dst AS SELECT 1 INTO sub", "42601"),
    ("CREATE MATERIALIZED VIEW dst AS SELECT 1 INTO sub", "42601"),
    ("EXPLAIN CREATE TEMP TABLE app.dst USING bad AS SELECT 1", None),
    ("EXPLAIN CREATE MATERIALIZED VIEW dst USING bad AS SELECT 1", None),
    ("EXPLAIN CREATE UNLOGGED MATERIALIZED VIEW dst AS SELECT 1", "0A000"),
    ("EXPLAIN CREATE TABLE IF NOT EXISTS app.as_select1 USING bad AS SELECT 1", None),
    ("EXPLAIN (ANALYZE,COSTS OFF) CREATE TEMP TABLE dst ON COMMIT DROP AS SELECT * FROM app.seed", None),
    ("EXPLAIN (ANALYZE,COSTS OFF) CREATE MATERIALIZED VIEW dst USING heap AS SELECT 1 AS val", None),
    ("EXPLAIN SELECT 1 INTO TEMP dst", None),
    ("EXPLAIN ANALYZE SELECT id,note INTO TEMP dst FROM app.seed", None),
]
PRIVILEGES = [
    ("CREATE TABLE dst USING heap AS SELECT * FROM app.seed WITH NO DATA", None),
    ("CREATE TABLE dst USING heap AS SELECT * FROM app.seed", "42501"),
    ("EXPLAIN CREATE TABLE dst USING heap AS SELECT * FROM app.seed", "42501"),
    ("EXPLAIN ANALYZE CREATE TABLE dst USING heap AS SELECT * FROM app.seed WITH NO DATA", "42501"),
]

def verify(pg, exe, path, head, rows):
    for sql, error in rows:
        canonical = canon(exe, sql)
        assert canon(exe, canonical) == canonical, sql
        for text in (sql, canonical):
            for tier in ("contract", "checked"):
                p = invoke(exe, ["--schema", str(path), "--assurance", tier], text)
                doc = json.loads(p.stdout)
                status = (("invalid" if error else "valid") if tier == "contract" else
                          ("rejected" if error else "checked"))
                assert (doc["profile"], doc["status"], p.returncode) == (
                    EXPLAIN if sql.startswith("EXPLAIN") else PROFILE, status, EXIT_CODES[status]), (text, doc)
                if error:
                    assert doc["diagnostic"]["code"] == "postgresql." + error, (sql, doc)
            if error:
                native(pg, head + text, error)
            else:
                action = "drop" if "ON COMMIT DROP" in text else "delete" if "ON COMMIT DELETE" in text else None
                post(pg, head, text, doc, action)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sqlean", type=Path, default=ROOT/".lake/build/bin/sqlean")
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as directory:
        base = Path(directory)
        native(pg, SETUP)
        space = base/"tablespace"
        space.mkdir()
        native(pg, f"CREATE TABLESPACE regress_tblspace LOCATION '{space}'")
        schema = base/"schema.json"
        for actor, rows in [("sqlean_test", CASES), ("stopped", PRIVILEGES)]:
            if actor == "stopped":
                native(pg, "GRANT CREATE ON SCHEMA app TO stopped")
            head, env = metadata(pg, actor)
            if actor == "stopped":
                native(pg, "REVOKE SELECT ON app.seed FROM stopped")
                env["materializationState"]["stores"][0]["readers"] = []
            schema.write_text(json.dumps(env))
            verify(pg, args.sqlean.resolve(), schema, head, rows)
    print(f"PASS: {2*(len(CASES)+len(PRIVILEGES))} native source and canonical query destinations, both assurance tiers")

if __name__ == "__main__":
    main()
