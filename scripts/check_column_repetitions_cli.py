#!/usr/bin/env python3
"""Check repeated CREATE TABLE clauses, first errors and successor catalogs in PostgreSQL 16.15."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_create_population_cli import PHYSICAL, compare, relation_sql
from check_create_table_vendored_contract_cli import report
from check_fixture_table_defaults_cli import observe, reviewed, trees
from check_initial_database_transitions_cli import local_cluster
from table_creation_catalog import NAMESPACE_SQL

PAIR_DIGEST = "9ec39f7574535c6e348332f0322bdeb020cb38a7de435eb997aa4467de514c06"
# All statements are run in individual rollbacks. Later catalog references
# check precedence only, with no such objects in the fresh database.
CASES = [
    ("CREATE TABLE repeated (k int DEFAULT NULL DEFAULT 8)", "42601"),
    ("CREATE TABLE d1 (k text DEFAULT 'a' DEFAULT 'a')", "42601"),
    ("CREATE TABLE d2 (k text DEFAULT NULL DEFAULT NULL)", "42601"),
    ("CREATE TABLE d3 (x int, k int DEFAULT 4 NOT NULL DEFAULT 5)", "42601"),
    ("CREATE TABLE d4 (k text NOT NULL DEFAULT NULL DEFAULT 'x')", "42601"),
    ("CREATE TABLE d5 (k boolean NULL DEFAULT TRUE DEFAULT FALSE DEFAULT NULL)", "42601"),
    ("CREATE TABLE d6 (k real DEFAULT 1.25 DEFAULT 5)", "42601"),
    ("CREATE TABLE d7 (k date DEFAULT CURRENT_DATE DEFAULT '2000-01-01')", "42601"),
    ("CREATE TABLE d8 (k int CONSTRAINT first_value DEFAULT 1 CONSTRAINT next_value DEFAULT 2)", "42601"),
    ("CREATE TABLE d9 (k int PRIMARY KEY DEFAULT NULL DEFAULT 8)", "42601"),
    ("CREATE TABLE d10 (k int DEFAULT 'bad' DEFAULT 1)", "42601"),
    ("CREATE TABLE d11 (k int DEFAULT NULL DEFAULT absent)", "42601"),
    ("CREATE TABLE d12 (k int DEFAULT NULL DEFAULT 8, x int)", "42601"),
    ("CREATE UNLOGGED TABLE d13 (k numeric DEFAULT 1.5 DEFAULT 2.9)", "42601"),
    ("CREATE TABLE d14 (k int DEFAULT NULL NULL DEFAULT 8)", "42601"),
    ("CREATE TABLE d15 (k int UNIQUE DEFAULT NULL DEFAULT 8)", "42601"),
    ("CREATE TABLE public.d16 (k int DEFAULT NULL DEFAULT 8)", "42601"),
    ("CREATE TABLE d17 (k int NULL NULL)", "00000"),
    ("CREATE TABLE d18 (k int NULL NOT NULL)", "42601"),
    ("CREATE TABLE d19 (k int NOT NULL NULL)", "42601"),
    ("CREATE TABLE d20 (k int NOT NULL NOT NULL)", "00000"),
    ("CREATE TABLE d21 (k int PRIMARY KEY PRIMARY KEY)", "42P16"),
    ("CREATE TABLE d22 (k int UNIQUE UNIQUE)", "00000"),
    ("CREATE TABLE d23 (k int DEFAULT NULL)", "00000"),
    ("CREATE TABLE d24 (k int DEFAULT 5 NOT NULL)", "00000"),
    ("CREATE TABLE d25 (k int DEFAULT 5, n int DEFAULT 2)", "00000"),
    ("CREATE TABLE d26 (k int GENERATED ALWAYS AS IDENTITY DEFAULT 3)", "42601"),
    ("CREATE TABLE d27 (k int DEFAULT NULL GENERATED ALWAYS AS IDENTITY)", "42601"),
    ("CREATE TABLE d28 (k integer NOT NULL DEFAULT 1 PRIMARY KEY)", "00000"),
    ("CREATE TABLE d29 (k text DEFAULT NULL DEFAULT 'non-null' CHECK (k <> 'x'))", "42601"),
    ("CREATE TABLE d30 (k int DEFAULT NULL DEFAULT 8 UNIQUE)", "42601"),
    ("CREATE TABLE d31 (k int NOT NULL NULL PRIMARY KEY)", "42601"),
    ("CREATE TABLE d32 (k int NULL NULL PRIMARY KEY)", "00000"),
    ("CREATE TABLE d33 (k int PRIMARY KEY NULL)", "00000"),
    ("CREATE TABLE d34 (k int NULL PRIMARY KEY)", "00000"),
    ("CREATE TABLE d35 (k int PRIMARY KEY UNIQUE UNIQUE)", "00000"),
    ("CREATE TABLE d36 (k varchar(10) DEFAULT NULL DEFAULT 'x')", "42601"),
    ("CREATE TABLE d37 (k int CHECK (k>0) DEFAULT 1 DEFAULT 2)", "42601"),
    ("CREATE TABLE d38 (k int DEFAULT NULL CONSTRAINT later DEFAULT 2)", "42601"),
    ("CREATE TABLE d39 (k int DEFAULT NULL DEFAULT 2, x integer NOT NULL)", "42601"),
    ("CREATE TABLE d40 (k int DEFAULT NULL DEFAULT 2, y integer DEFAULT 3)", "42601"),
    ("CREATE TABLE d41 (x missing_type, k int DEFAULT NULL DEFAULT 8)", "42704"),
    ("CREATE TABLE d42 (k int DEFAULT y DEFAULT 8)", "42601"),
    ("CREATE TABLE d43 (k int DEFAULT NULL DEFAULT 8, x missing_type)", "42601"),
    ("CREATE TABLE d44 (k int UNIQUE UNIQUE DEFAULT NULL)", "00000"),
    ("CREATE TABLE d45 (k int PRIMARY KEY PRIMARY KEY, v int DEFAULT NULL DEFAULT 9)", "42601"),
    ("CREATE TABLE d46 (k bigint DEFAULT 1 DEFAULT NULL)", "42601"),
    ("CREATE TABLE d47 (k numeric(6,2) DEFAULT 1.50 DEFAULT 2.00)", "42601"),
    ("CREATE TABLE d48 (k int DEFAULT NULL DEFAULT 8) USING missing_am", "42601"),
    ("CREATE TABLE d49 (k int DEFAULT NULL DEFAULT 8) TABLESPACE missing_space", "42601"),
    ("CREATE TABLE d50 (k int DEFAULT NULL DEFAULT 8) INHERITS(missing_parent)", "42601"),
    ("CREATE TABLE missing_schema.d51 (k int DEFAULT NULL DEFAULT 8)", "3F000"),
    ("CREATE TABLE IF NOT EXISTS d52 (k int DEFAULT NULL DEFAULT 8)", "42601"),
    ("CREATE TABLE d53 (k int UNIQUE UNIQUE UNIQUE)", "00000"),
    ("CREATE TABLE d54 (k int NOT NULL NOT NULL DEFAULT 21)", "00000"),
    ("CREATE TABLE d55 (k boolean DEFAULT FALSE DEFAULT TRUE)", "42601"),
    ("CREATE TABLE d56 (k integer NOT NULL DEFAULT NULL DEFAULT 3 PRIMARY KEY)", "42601"),
    ("CREATE TABLE d57 (k integer PRIMARY KEY PRIMARY KEY, x integer NULL NOT NULL)", "42601"),
    ("CREATE TABLE d58 (k integer GENERATED BY DEFAULT AS IDENTITY DEFAULT 1)", "42601"),
    ("CREATE TABLE d59 (k date DEFAULT NULL DEFAULT NULL)", "42601"),
    ("CREATE TABLE d60 (k integer DEFAULT NULL DEFAULT 1 CHECK (k>0))", "42601"),
    ("CREATE TABLE d61 (k integer DEFAULT 1 DEFAULT 2, PRIMARY KEY(k))", "42601"),
    ("CREATE TABLE d62 (k integer DEFAULT 1 DEFAULT 2, CHECK (k>0))", "42601"),
    ("CREATE TABLE d63 (k integer DEFAULT NULL DEFAULT 2) PARTITION BY HASH(k)", "42601"),
    ("CREATE TABLE d64 (k integer DEFAULT NULL DEFAULT 2) ON COMMIT DROP", "42601"),
    ("CREATE TABLE d65 (k integer NOT NULL NULL NOT NULL)", "42601"),
    ("CREATE TABLE d66 (k integer DEFAULT NULL DEFAULT 2, missing_type missing_type)", "42601"),
    ("CREATE TABLE d67 (k integer DEFAULT NULL DEFAULT 2) WITH (fillfactor=5)", "42601"),
    ("CREATE TABLE d68 (k int DEFAULT NULL DEFAULT 2, k int)", "42601"),
    ("CREATE TABLE d69 (k int DEFAULT 1 DEFAULT 2 PRIMARY KEY)", "42601"),
    ("CREATE TABLE d70 (k integer DEFAULT 1 DEFAULT 2 REFERENCES missing_parent)", "42601"),
]


def command(binary, text):
    p = subprocess.run([binary, "--postgres-typed"], input=text, text=True, check=True,
                       capture_output=True, timeout=30)
    item, = json.loads(p.stdout)["statements"]
    return item


def reference(conn):
    with conn.transaction(force_rollback=True):
        conn.execute("""CREATE TABLE reference_defaults
          (v1 int DEFAULT 1, v2 int DEFAULT 2, v5 int DEFAULT 5, v21 int DEFAULT 21)""")
        return {k[1:]: tree for k, tree in trees(conn).items()}


def judgment(result, actual, defaults):
    code, relations, names, native_trees = actual
    if code != "00000":
        assert result["status"] == "invalid" and "outputCatalog" not in result
        assert result["diagnostic"]["code"] == "postgresql." + code
        return
    assert result["status"] == "valid" and result["profile"] == "sqlean-pg16-table-storage-v0.1"
    assert not result["catalogUnchanged"]
    catalog = result["outputCatalog"]
    compare(catalog, relations, names)
    table, = catalog["tables"]
    assert {c["name"]: defaults[c["default"]] for c in table["columns"] if "default" in c} == native_trees


def occupied(conn, binary, snapshot, pairs):
    # Namespace membership is sufficient for this branch. The written
    # default must never replace the pre-existing relation's columns.
    for index, setup, expected in (
        (52, "CREATE TABLE d52(prior text)", "00000"),
        (0, "CREATE TABLE repeated(prior text)", "42601"),
    ):
        with conn.transaction(force_rollback=True):
            conn.execute(setup)
            existing = conn.execute(relation_sql(include_public=True)).fetchone()[0]
            state = {"tables": [], "tableStorage": conn.execute(PHYSICAL).fetchone()[0],
                     "tableNamespace": conn.execute(NAMESPACE_SQL).fetchone()[0]}
            snapshot.write_text(json.dumps(state))
            for sql in pairs[index]:
                native = observe(conn, sql)
                assert native[0] == expected, (sql, native[0])
                result = report(binary, sql, snapshot)
                if expected == "00000":
                    assert native[1] == existing
                    assert result["status"] == "valid" and result["catalogUnchanged"]
                    assert result["outputCatalog"] == state
                else:
                    judgment(result, native, {})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    pairs = reviewed(args.binary, (q for q, _ in CASES), PAIR_DIGEST)
    with TemporaryDirectory() as directory, local_cluster(args.local_bin) as conn:
        snapshot = Path(directory) / "schema.json"
        assert conn.execute(relation_sql(include_public=True)).fetchone()[0] == []
        snapshot.write_text(json.dumps({"tables": [], "tableStorage": conn.execute(PHYSICAL).fetchone()[0],
                                        "tableNamespace": conn.execute(NAMESPACE_SQL).fetchone()[0]}))
        defaults = reference(conn)
        for pair, (_, expected) in zip(pairs, CASES, strict=True):
            left, right = [command(args.binary, q) for q in pair]
            assert left["ast"] == right["ast"] and right["canonical"] == left["canonical"] == pair[1]
            # NULL is a first-class expression even though this column's
            # catalog representation could omit a single NULL default.
            if pair == pairs[0]:
                col, = left["ast"]["createTable"]["create"]["options"]["declarations"]
                assert col["column"]["definition"]["defaultValue"] == {"constructor": "null"}
                rule, = col["column"]["rules"]
                assert rule["clause"]["defaultValue"]["value"] == {"constructor": "literal", "value": {"int": {"value": 8}}}
            for sql, item in zip(pair, (left, right), strict=True):
                native = observe(conn, sql)
                assert native[0] == expected, (sql, native[0], expected)
                judgment(item["static"], native, defaults)
                judgment(report(args.binary, sql, snapshot), native, defaults)
        occupied(conn, args.binary, snapshot, pairs)
        assert conn.execute(relation_sql(include_public=True)).fetchone()[0] == []
    print(f"Checked {len(pairs)} repeated-clause and precedence cases in both spellings and snapshot modes")


if __name__ == "__main__":
    main()
