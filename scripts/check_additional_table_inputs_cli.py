#!/usr/bin/env python3
"""Replay additional PG16.15 table, written domain and PREPARE contracts."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_catalog_inputs_cli import check as check_domain, observe as domain
from check_initial_database_transitions_cli import local_cluster
from check_initial_definitions_cli import typed
from check_initial_routine_options_cli import assurance, fingerprint
from check_initial_session_cli import previous_prepared
from check_initial_table_inputs_cli import assumptions, observe as table
from check_postgresql_bootstrap_cli import fingerprint as report_fingerprint
from check_postgresql_grammar_cli import require
from check_initial_standalone_ddl_cli import previous as before_ddl


CASES = [
    ('CREATE DOMAIN d AS integer DEFAULT 1.25e-3', '00000'),
    ('CREATE DOMAIN d AS integer CHECK (absent_column AT TIME ZONE absent_zone)', '42703'),
    ('CREATE DOMAIN public.line AS box CHECK (area(VALUE)>0)', '00000'),
    ("CREATE TABLE flags(v int DEFAULT ('(x)'::flags).v)", '22P02'),
    ("CREATE TABLE flags(v int DEFAULT ('(1)'::flags).other)", '42703'),
    ("CREATE TABLE flags(v int DEFAULT ('(1)'::flags).v, w int)", '22P02'),
    ("CREATE TABLE flags(k int, g bool GENERATED ALWAYS AS (tableoid = '123'::regclass) STORED)", '00000'),
    ('CREATE TABLE flags(k int, CHECK ((k::flags) IS NULL))', '42846'),
    ("CREATE TABLE flags(a int, b int DEFAULT 'abc', c int DEFAULT now())", '22P02'),
    ('CREATE TABLE flags(a text COMPRESSION "default", b text COMPRESSION "default")', '00000'),
    ('CREATE TABLE flags(g int DEFAULT length(12))', '42883'),
    ('PREPARE hole AS SELECT $2::int', '42P18'),
    ('PREPARE repeat_arg AS SELECT $1::int, $1::text', '00000'),
    ('CREATE DOMAIN pg_catalog.box AS text CHECK (VALUE IS NOT NULL)', '42710'),
]
PAIRS = "19e5c23134716ae0067f47143df7567479a34aa5d61c293b9cb6a835a7f4e5f3"


def prepared(conn, sql):
    import psycopg
    with conn.transaction(force_rollback=True):
        try:
            conn.execute(sql,prepare=False)
        except psycopg.Error as error:
            require("$1" in error.diag.message_primary, (sql,error.diag.message_primary))
            return error.sqlstate, error.diag.source_function, None
        (types,), = conn.execute("SELECT parameter_types::text FROM pg_prepared_statements").fetchall()
        cur = conn.execute("EXECUTE repeat_arg(7)")
        metadata = [(c.name,c.type_code) for c in cur.description]
        values = cur.fetchall()
        conn.execute("DEALLOCATE repeat_arg")
        return "00000", None, (types,metadata,values)


def replay(binaries, pairs):
    require(fingerprint(pairs) == PAIRS, "unreviewed table, domain or prepared statement")
    observations = []
    with local_cluster(binaries) as conn:
        assumptions(conn)
        for (source,expected), pair in zip(CASES,pairs,strict=True):
            observe = prepared if source.startswith("PREPARE ") else (
                domain if source.startswith("CREATE DOMAIN ") else table)
            a, b = (observe(conn,sql) for sql in pair)
            require(a == b and a[0] == expected, (source,expected,a,b))
            observations.append(a)
        assumptions(conn)
    return observations


def compare(result, sql, observation, checked=False):
    if sql.startswith("CREATE DOMAIN "):
        check_domain(result, observation, sql, checked)
        return
    code, _, effect = observation
    valid = code == "00000"
    expected = ("checked" if checked else "valid") if valid else ("rejected" if checked else "invalid")
    require(result["status"] == expected, (sql, result))
    if not valid:
        require(result["diagnostic"]["code"] == "postgresql."+code and
                "outputCatalog" not in result and "outputPreparedState" not in result, (sql, result))
        return
    require(result["evidence"] == ("checker-acceptance" if checked else "declarative-derivation"),
            (sql, result))
    if sql.startswith("PREPARE "):
        types, metadata, rows = effect
        entry, = result["outputPreparedState"]["statements"]
        require(result["inferredPosition"] == 1 and types == "{integer}" and rows == [(7,"7")] and
                entry["parameterTypes"] == ["INTEGER"] and entry["outputCollations"] == [None,"default"]
                and [(c["name"],{"int32":23,"text":25}[c["type"]]) for c in entry["outputColumns"]] == metadata,
                (sql, effect, entry))
        return
    columns, indexes = effect
    catalog = result["outputCatalog"]
    item, = catalog["tables"]
    stored, = catalog["tableStorage"]["stored"]
    actual = [(rel, col, typ, compression) for rel, col, typ, compression, _ in columns]
    expected = [(item["name"], c["name"], {"INTEGER":"int4","BOOLEAN":"bool","TEXT":"text"}[c["type"]], "")
                for c in item["columns"]]
    require(not indexes and stored["id"] == ["public",item["name"]] and actual == expected, (actual, expected))
    attributes = stored["properties"]["attributes"]
    if "GENERATED" in sql:
        attr, = attributes
        require(attr["column"] == "g" and attr["generated"] == ["tableoid-oid","123"] and
                columns[-1][-1] == "(tableoid = ('123'::regclass)::oid)", (sql, effect, attr))
    else:
        require(not attributes and all(c[-1] is None for c in columns), (sql,effect,attributes))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    pairs = [(sql,typed(args.binary,sql)[1]) for sql,_ in CASES]
    observations = replay(args.local_bin, pairs)
    with TemporaryDirectory() as directory:
        empty = Path(directory)/"empty.json"
        empty.write_text('{"tables":[]}')
        prior = []
        for pair,observation in zip(pairs,observations,strict=True):
            prior.append([])
            for sql in pair:
                result, stable = typed(args.binary,sql)
                require(stable == pair[1], ("render",sql,stable))
                compare(result,sql,observation)
                for tier in ("contract","checked"):
                    compare(assurance(args.binary,sql,tier),sql,observation,tier == "checked")
                supplied = typed(args.binary, sql, empty)[0]
                if sql.startswith("PREPARE "):
                    prior[-1].append(previous_prepared(supplied, result))
                    compare(supplied, sql, observation)
                    checked = assurance(args.binary, sql, "checked", empty)
                    compare(checked, sql, observation, checked=True)
                    continue
                prior[-1].append(before_ddl(supplied, result, sql))
                require(supplied["status"] == result["status"] and supplied["staticContract"], (sql, supplied))
                if pair[0].startswith("CREATE DOMAIN ") and "absent_column AT TIME ZONE" in pair[0]:
                    require(supplied["status"] == "invalid" and
                            supplied["diagnostic"]["code"] == "domain.check_column" and
                            supplied["refutation"] == "all-domain-catalogs" and
                            supplied["staticContract"]["clauseSqlstate"] == "42703", (sql, supplied))
                elif observation[0] != "00000":
                    require(supplied["diagnostic"]["code"] == "postgresql." + observation[0], (sql, supplied))
                elif sql.startswith("CREATE DOMAIN "):
                    require(supplied["domainTransition"]["after"]["domains"], (sql, supplied))
                else:
                    require(supplied["tableDeclarationAction"]["registration"]["name"] == "flags", supplied)
        require(report_fingerprint(prior) == "193c0100efa796b290b5c16eb17c9276847cd1a80f92a74cc574833a8bbe082a",
                "previous explicit table and domain reports changed")
    print("Checked 14 additional pairs against PostgreSQL 16.15, including first errors and catalog effects.")


if __name__ == "__main__":
    main()
