#!/usr/bin/env python3
"""Check closed utility queries against PostgreSQL 16.15.

The COPY bridge inspects the raw options and analyzes the SELECT. It never
starts COPY or plans the child query. Reviewed CREATE statements run in an
isolated database and each transaction rolls back.
"""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from audit_application_contracts import observe
import check_materialization_transitions_cli as transitions
from check_assurance_cli import EXE
from check_initial_expressions_cli import typed
from check_initial_relation_audit_cli import check_tiers, public, state
from check_postgresql_cli import connection, sql_literal
from check_postgresql_grammar_cli import require
from check_typed_production_incidence_cli import server_headers


BRIDGE = Path(__file__).resolve().parents[1] / "fixtures/postgresql_grammar/oracle/copy_analysis.c"
PAIRS = "7a3ac90c2efe36535b0e33491f416b5402b29ee5bf7ebefd413ec5a89d0fbbfd"


def raw_cases():
    # None denotes a syntax refutation. Zero is a successful empty bag.
    queries = [
        ("SELECT ORDER BY DEFAULT", None), ("SELECT FOR UPDATE", 1), ("SELECT LIMIT ALL", 1),
        ("WITH witness_1 AS ( SELECT ) SELECT", 1),
        ("WITH witness_1 AS ( SELECT ) SELECT ORDER BY DEFAULT", None),
        ("WITH witness_1 AS ( SELECT ) SELECT FOR UPDATE", 1),
        ("WITH witness_1 AS ( SELECT ) SELECT LIMIT ALL", 1),
        ("SELECT DISTINCT *", None), ("VALUES ( DEFAULT )", None),
        ("SELECT UNION SELECT", 1), ("SELECT INTERSECT SELECT", 1), ("SELECT EXCEPT SELECT", 0),
        ("SELECT *", None), ("SELECT WHERE DEFAULT", None), ("SELECT GROUP BY DEFAULT", None),
        ("SELECT HAVING DEFAULT", None), ("SELECT WINDOW witness_1 AS ( )", 1),
    ]
    for i, (query, rows) in enumerate(queries):
        yield f"COPY ( {query} ) TO STDIN;", "42601" if rows is None else "text"
        yield f"CREATE TABLE witness_1 AS {query};", "42601" if rows is None else rows
        yield f"CREATE MATERIALIZED VIEW witness_1 AS {query};", "42601" if rows is None else rows
        if i < 7:
            yield f"CREATE MATERIALIZED VIEW IF NOT EXISTS witness_1 AS {query};", "42601" if rows is None else rows
        if rows is None:
            yield f"DECLARE witness_1 CURSOR FOR {query};", "42601"
    yield "COPY ( SELECT INTO witness_1 ) TO STDIN;", "0A000"
    yield "COPY ( SELECT ) TO STDIN BINARY;", "binary"
    yield "EXPLAIN SELECT INTO witness_1;", "text"
    for clause in ["GROUP BY", "HAVING"]:
        query = f"SELECT {clause} DEFAULT"
        yield f"WITH witness_1 AS ( {query} ) DELETE FROM witness_1;", "42601"
        yield f"EXPLAIN {query};", "42601"
        yield f"PREPARE witness_1 AS {query};", "42601"
        yield f"CREATE VIEW witness_1 AS {query};", "42601"


EXTRA = [
    ("CREATE TABLE public.zero_grid AS SELECT UNION ALL SELECT;", 2),
    ("CREATE MATERIALIZED VIEW public.zero_grid AS (SELECT UNION ALL SELECT) EXCEPT ALL SELECT;", 1),
    ("CREATE TABLE public.zero_grid AS SELECT INTERSECT ALL (SELECT EXCEPT SELECT);", 0),
    ("CREATE TABLE public.zero_grid AS SELECT UNION ALL SELECT LIMIT 1 OFFSET 1;", 1),
    ("CREATE TABLE public.zero_grid AS SELECT OFFSET 1;", 0),
    ("CREATE MATERIALIZED VIEW public.zero_grid AS WITH c AS (SELECT 1 AS x) SELECT FOR SHARE;", 1),
    ("CREATE TABLE public.zero_grid AS SELECT WHERE FALSE;", 0),
    ("CREATE TABLE public.zero_grid AS SELECT LIMIT 0;", 0),
    ("CREATE MATERIALIZED VIEW public.zero_grid AS SELECT UNION SELECT WITH NO DATA;", 0),
    ("EXPLAIN (FORMAT JSON) SELECT 7 AS n INTO public.zero_grid;", "json"),
    ("COPY (SELECT UNION ALL SELECT) TO STDIN WITH (FORMAT CSV);", "csv"),
    ("COPY (SELECT 42 AS x) TO STDIN WITH (FORMAT BINARY);", "binary"),
    ("COPY (SELECT ORDER BY DEFAULT) TO STDIN WITH (FORMAT TEXT);", "42601"),
    ("PREPARE p AS SELECT 1 GROUP BY DEFAULT;", "42601"),
    ("CREATE VIEW public.zero_grid AS SELECT 1 HAVING DEFAULT;", "42601"),
    ("DECLARE c CURSOR FOR SELECT 1 ORDER BY DEFAULT;", "42601"),
    ("WITH bad AS (SELECT 1 HAVING DEFAULT) DELETE FROM missing;", "42601"),
]

# Never pass these boundary probes to the PostgreSQL server.
EXTERNAL = [
    "COPY (SELECT FOR UPDATE) TO PROGRAM 'unknown';",
    "COPY (SELECT FOR UPDATE) TO '/not_a_destination';",
    "COPY (SELECT ORDER BY DEFAULT) TO STDIN (bad_option);",
]
# Keep these spellings CLI-only. Independently reviewed sibling statements
# in check_initial_destinations_cli.py test both spellings on PostgreSQL.
RESOLVED = [
    ("DECLARE c SCROLL CURSOR FOR SELECT GROUP BY DEFAULT;", "42601"),
    ("EXPLAIN ANALYZE SELECT INTO zero_grid;", "00000"),
    ("CREATE TABLE zero_grid AS SELECT FOR UPDATE OF missing;", "42P01"),
    ("CREATE TABLE zero_grid AS WITH x AS (SELECT), x AS (SELECT) SELECT;", "42712"),
    ("CREATE TABLE zero_grid AS WITH x(a) AS (SELECT) SELECT;", "42P10"),
    ("CREATE TABLE zero_grid AS SELECT LIMIT -1;", "2201W"),
    ("CREATE TABLE zero_grid AS SELECT UNION ALL SELECT FOR UPDATE;", "0A000"),
]


def observed(conn, sql, cache):
    import psycopg
    try:
        with conn.transaction(force_rollback=True):
            if sql.startswith("COPY"):
                # Parse of the utility defers its query. Inspect the native
                # child and format through the no-transfer C bridge.
                require(state(observe(conn, sql, cache)) == "00000", sql)
                result, = conn.execute("SELECT pg_temp.copy_source(%s)", (sql,)).fetchone()
                if result == "select_into":
                    # PostgreSQL 16.15 copyto.c rejects a CreateTableAsStmt
                    # after analysis and before plans or destinations.
                    return "0A000"
                fmt, width = result.split(":")
                require(int(width) == int("SELECT 42" in sql), (sql, width))
                return fmt
            if sql.startswith(("CREATE ", "PREPARE ")):
                # PREPARE and CREATE VIEW defer analysis of their queries
                # until utility processing. None of the statements is run
                # through EXECUTE.
                conn.execute(sql)
                key = "zero_grid" if "zero_grid" in sql else "witness_1"
                kind = "m" if "MATERIALIZED VIEW" in sql else "r"
                populated = "WITH NO DATA" not in sql
                stores = conn.execute("""SELECT relkind, relnatts, relispopulated FROM pg_class
                    WHERE relnamespace='public'::regnamespace AND relname=%s""", (key,)).fetchall()
                require(stores == [(kind, 0, populated)], (sql, stores))
                return conn.execute("SELECT count(*) FROM public." + key).fetchone()[0] if populated else 0
            native = observe(conn, sql, cache)
            if state(native) != "00000":
                return state(native)
            require(sql.startswith("EXPLAIN") and native["columns"][0][0] == "QUERY PLAN", (sql, native))
            return native["columns"][0][1]
    except psycopg.Error as exc:
        return exc.sqlstate


def details(query, answer, result):
    if isinstance(answer, int):
        store, = result["outputMaterializationState"]["stores"]
        place = result["outputTablePlacement"]
        require(place["schema"] == "public" and place["name"] == store["id"]["name"] and
                place["accessMethod"] == "heap" and place["persistence"] == "p", (query, place))
        require(store["columns"] == [] and store["rows"] == [[]] * answer and
                store["populated"] == ("WITH NO DATA" not in query) and
                (store["definition"] is not None) == ("MATERIALIZED VIEW" in query), (query, store))
    elif answer == "42601":
        require(("SELECT * with no tables" in result["diagnostic"]["message"]) == ("*" in query),
                (query, result))
    elif answer == "0A000":
        require("copyColumns" not in result, (query, result))
    elif query.startswith("COPY"):
        require(result["copyOptions"]["format"] == answer and
                len(result["copyColumns"]) == int("SELECT 42" in query), (query, result))
    else:
        require(result["catalogUnchanged"] and "outputMaterializationState" not in result, (query, result))


def controls(binary, conn, explicit):
    raw = list(raw_cases())
    require(len(raw) == len(set(raw)) == 77, "incomplete raw utility coverage")
    pairs = []
    for sql, answer in raw + EXTRA:
        result, canonical = typed(binary, sql)
        pairs.append((sql, canonical, answer, result))
    payload = json.dumps([(a, b) for a, b, _, _ in pairs], separators=(",", ":")).encode()
    require(hashlib.sha256(payload).hexdigest() == PAIRS, "unreviewed query or rendering")
    explicit.write_text('{"tables":[]}')
    cache = {}
    for source, canonical, answer, result in pairs:
        other, rendered = typed(binary, canonical)
        require(rendered == canonical and other == result, (source, result, other))
        expected = {"status": "valid", "profile": "sqlean-pg16-initial-transfer-v0.1"}
        if answer in ("42601", "0A000"):
            expected.update(status="invalid", code="postgresql." + answer)
            if answer == "42601":
                expected["profile"] = "sqlean-pg16-initial-catalog-v0.1"
        elif source.startswith("EXPLAIN"):
            expected["profile"] = "sqlean-pg16-explain-v0.1"
        columns = [["QUERY PLAN", answer]] if source.startswith("EXPLAIN") and expected["status"] == "valid" else []
        for query in source, canonical:
            actual = observed(conn, query, cache)
            require(actual == answer, (query, actual, answer))
            check_tiers(public(binary, query, canonical, True), expected, {"columns": columns}, True, query)
            details(query, answer, result)
        if (source, answer) in raw:
            scoped, _ = typed(binary, source, explicit)
            if isinstance(answer, int):
                action = scoped["materializationAction"]
                require(action["rowCount"] == answer and not action["registration"]["columns"], (source, action))
                prior = transitions.confirm(scoped, "00000")
                require(prior["status"] == "unsupported", (source, prior))
            elif source.startswith("COPY") and answer in ("text", "binary"):
                require(scoped["status"] == "valid" and scoped["copyColumns"] == [] and
                        scoped["copyOptions"]["format"] == answer, (source, scoped))
            elif source.startswith("COPY") and answer == "0A000":
                require(scoped["status"] == "invalid" and scoped["diagnostic"]["code"] == "copy.impossible"
                        and scoped["staticContract"]["resolution"] == "subject", (source, scoped))
            elif answer == "42601":
                require(scoped["status"] == "invalid" and scoped["diagnostic"]["code"] == "postgresql.42601"
                        and scoped["externalConditions"] and typed(binary, canonical, explicit)[0] == scoped,
                        (source, scoped))
                if source == "DECLARE witness_1 CURSOR FOR SELECT GROUP BY DEFAULT;":
                    require(not scoped["cursorDeclaration"]["opened"] and "sourceLookup" not in scoped, scoped)
                else:
                    proof = scoped["sourceLookup"]
                    require(proof["stage"] == "analysis" and proof["sqlstate"] == answer and
                            proof["detail"] == result["diagnostic"]["message"], (source, proof))
            else:
                require(source == "EXPLAIN SELECT INTO witness_1;" and scoped["status"] == "valid" and
                        scoped["catalogUnchanged"] and scoped["outputColumns"] == result["outputColumns"] and
                        scoped["destinationCreation"]["state"] is None, (source, scoped))
    for sql, code in RESOLVED:
        result, canonical = typed(binary, sql)
        require(result == typed(binary, canonical)[0], (sql, canonical))
        if sql.startswith("CREATE TABLE zero_grid AS "):
            from check_initial_standalone_destinations_cli import confirm
            supplied, printed = typed(binary, sql, explicit)
            require(printed == canonical and typed(binary, canonical, explicit)[0] == supplied, sql)
            confirm(supplied, result)
        if code == "00000":
            store, = result["outputMaterializationState"]["stores"]
            require(result["status"] == "valid" and not result["catalogUnchanged"] and
                    store["rows"] == [[]] and not store["columns"], result)
        else:
            require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + code,
                    (sql, result))
    for sql in EXTERNAL:
        result, canonical = typed(binary, sql)
        again, _ = typed(binary, canonical)
        require(result == again, (sql, result, again))
        if "bad_option" in sql:
            require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql.42601", result)
        else:
            require(result["status"] == "valid" and not result["copyColumns"] and
                    result["catalogUnchanged"], result)


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="sqlean-query-") as tmp:
        library = Path(tmp) / "copy_analysis.so"
        subprocess.run(["cc", "-shared", "-fPIC", "-I", server_headers(args.local_bin), BRIDGE, "-o", library],
                       check=True)
        with connection(args) as pg, psycopg.connect(
                host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True) as conn:
            require(conn.info.server_version == 160015, "PostgreSQL 16.15 required")
            conn.execute("SET statement_timeout='3s'")
            conn.execute("CREATE FUNCTION pg_temp.copy_source(text) RETURNS text AS " + sql_literal(str(library)) +
                         ", 'sqlean_analyze_copy' LANGUAGE C STRICT")
            controls(args.binary, conn, Path(tmp) / "explicit.json")
    print(f"PASS 77 paired raw utilities, {len(EXTRA)} controls, "
          f"{len(RESOLVED)} destination decisions and {len(EXTERNAL)} external endpoint and option checks")


if __name__ == "__main__":
    main()
