#!/usr/bin/env python3
"""Compare FROM argument binding and result fields with PostgreSQL 16.15.

Only pg_catalog inventory queries are executed. Parse and Describe suffice
to check the remaining SQL, including calls with effects at execution.
"""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE, EXIT_CODES
from check_initial_expressions_cli import typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_table_functions_cli import entry


CANDIDATES = {
    "pg_control_checkpoint": {3442}, "pg_control_recovery": {3443}, "pg_get_keywords": {1686},
    "unnest": {1293, 2331, 3322},
    "json_to_record": {3204}, "json_to_recordset": {3205},
    "jsonb_to_record": {3490}, "jsonb_to_recordset": {3491},
    "ts_debug": {6183, 6184}, "to_tsquery": {3746, 3750},
    "pg_logical_emit_message": {3577, 3578}, "pg_last_committed_xact": {3583},
    "pg_partition_tree": {3423}, "pg_partition_ancestors": {3425},
}


def inventory(conn):
    rows = conn.execute("""
        SELECT proname, oid, prokind, provariadic, pronargdefaults
        FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname=ANY(%s)
    """, (sorted(CANDIDATES),)).fetchall()
    require({(name, oid) for name, ids in CANDIDATES.items() for oid in ids}
            == {row[:2] for row in rows} and all(row[2:] == ("f", 0, 0) for row in rows), rows)
    replication = conn.execute("""
        SELECT proname, oid, prokind, provariadic, pronargdefaults, proretset, proargtypes::text
        FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname=ANY(%s)
    """, (sorted(SLOT_FUNCTIONS),)).fetchall()
    require(set(replication) == {(name, oid, "f", 25, 1, True, "19 3220 23 1009")
                                 for name, oid in SLOT_FUNCTIONS.items()}, replication)
    require(conn.execute("""SELECT oid, typelem FROM pg_type
        WHERE typnamespace='pg_catalog'::regnamespace AND typname='_int4'""").fetchall() == [(1007, 23)],
        "unexpected int4 array identity")
    return len(rows) + len(replication)


SLOT_FUNCTIONS = {
    "pg_logical_slot_get_changes": 3782, "pg_logical_slot_get_binary_changes": 3783,
    "pg_logical_slot_peek_changes": 3784, "pg_logical_slot_peek_binary_changes": 3785,
}

POSITIVE = [
    "SELECT * FROM pg_control_checkpoint()",
    "SELECT * FROM pg_control_recovery()",
    "SELECT * FROM pg_get_keywords()",
    "SELECT * FROM unnest('1 2'::int2vector)",
    "SELECT * FROM unnest('1 2'::oidvector, ARRAY['1 2'::oidvector]) WITH ORDINALITY",
    *(f"SELECT * FROM pg_catalog.{fn}('absent', NULL, NULL{opts})"
      for fn in SLOT_FUNCTIONS for opts in ["", ", 'include-xids', '0'"]),
    """SELECT * FROM json_to_record('{"a":1,"b":"two"}') AS x(a int, b text, d text)""",
    """SELECT * FROM pg_catalog.json_to_recordset('[{"a":2}]') AS x(a int, b json, c boolean)""",
    """SELECT * FROM json_to_record('{"ia":[[1],2]}') AS x(ia _int4)""",
    """SELECT * FROM json_to_record('{"out":[{"key":1}]}') AS x(out jsonb)""",
    """SELECT * FROM jsonb_to_record('{"ia":[1,2,3]}') AS x(ia int[][])""",
    """SELECT * FROM jsonb_to_recordset('[]') AS x(a pg_catalog._int4)""",
    "SELECT * FROM json_to_record(NULL) AS x(a int)",
    "SELECT * FROM json_to_record('{}' COLLATE \"C\") AS x(a int)",
    "SELECT * FROM ROWS FROM(json_to_recordset('[]') AS (a int),generate_series(1,2)) WITH ORDINALITY AS z",
    "SELECT * FROM unnest(ARRAY[1,2,3])",
    "SELECT * FROM unnest(ARRAY[NULL::varchar(3)]) WITH ORDINALITY AS z",
    "SELECT * FROM pg_catalog.unnest(ARRAY['a' COLLATE \"C\"]) WITH ORDINALITY AS z(v,n)",
    "SELECT * FROM unnest(ARRAY['a' COLLATE \"C\"],ARRAY['b' COLLATE \"POSIX\"]) AS u(x,y)",
    "SELECT * FROM unnest(ARRAY[10,20],ARRAY['foo','bar'],ARRAY[1.0])",
    "SELECT * FROM unnest(ARRAY[1],ARRAY['x']) AS z(a)",
    "SELECT * FROM ROWS FROM(unnest(ARRAY[10,20],ARRAY['foo','bar']),generate_series(101,102)) "
        "WITH ORDINALITY AS z(a,b,c,ord)",
    "SELECT * FROM (VALUES (1),(2)) v(r), unnest(ARRAY[r*10,r*20]) WITH ORDINALITY AS f(i,o)",
    "SELECT * FROM (VALUES (1),(2)) v(r) LEFT JOIN unnest(ARRAY[10,20]) f(i) ON (r+i)<100",
    "SELECT * FROM unnest(NULL::int4multirange) AS m",
    "SELECT * FROM unnest(NULL::tsvector) AS t",
    "SELECT * FROM unnest(ARRAY[1], NULL::tsvector) AS t",
    "SELECT * FROM ts_debug('english', 'cat')",
    "SELECT * FROM ts_debug('dog')",
    "SELECT query FROM to_tsquery('english', 'cat') AS query",
    "SELECT * FROM pg_logical_emit_message(true, 'key', 'message')",
    "SELECT * FROM pg_logical_emit_message(true,'key' COLLATE \"C\",'message' COLLATE \"C\")",
    "SELECT * FROM pg_logical_emit_message(false, 'key', NULL::bytea)",
    "SELECT * FROM pg_partition_tree(0)",
    "SELECT * FROM pg_partition_ancestors(0) AS p",
    "SELECT * FROM pg_last_committed_xact() AS x",
    "SELECT roident <> 0, 0::bigint < roident, roident >= 0::smallint FROM pg_last_committed_xact()",
]
NEGATIVE = [
    ("SELECT * FROM pg_get_keywords() AS t(f1 int8, f2 int8)", "42601"),
    ("SELECT * FROM pg_control_checkpoint() AS t(f int)", "42601"),
    ("SELECT * FROM json_to_record('{') AS x(a int)", "22P02"),
    ("SELECT * FROM jsonb_to_record('oops') AS x(a int)", "22P02"),
    ("SELECT * FROM json_to_record('{}'::text) AS x(a int)", "42883"),
    ("SELECT * FROM json_to_record('{}')", "42601"),
    ("SELECT * FROM json_to_record('{}') AS x(a int, a int)", "42701"),
    ("SELECT * FROM json_to_record('{}') AS x(a int COLLATE \"C\")", "42804"),
    ("SELECT * FROM unnest(NULL)", "42725"),
    ("SELECT * FROM unnest(ARRAY[1],NULL)", "42725"),
    ("SELECT * FROM unnest(1)", "42883"),
    ("SELECT * FROM pg_catalog.unnest(ARRAY[1],ARRAY[2])", "42883"),
    ("SELECT * FROM unnest(ARRAY[1]) t(a int)", "42601"),
    ("SELECT * FROM unnest(ARRAY[1],ARRAY[2]) t(a,b,c)", "42P10"),
    ("SELECT * FROM pg_logical_emit_message(true,'key' COLLATE \"C\",'message' COLLATE \"POSIX\")", "42P21"),
    ("SELECT * FROM ts_debug('not_registered','cat')", "42704"),
    ("SELECT q FROM pg_catalog.to_tsquery('absent_config','cat') AS q", "42704"),
]


def controls(conn, binary):
    cache = {}
    for sql, state in [(q, "00000") for q in POSITIVE] + NEGATIVE:
        static, canonical = typed(binary, sql)
        rendered, again = typed(binary, canonical)
        require(rendered == static and canonical == again, (sql, canonical, static, rendered))
        for spelling in {sql, canonical}:
            native = observe(conn, spelling, cache)
            if state == "00000":
                require(native["status"] == "described" and not native["parameters"], (spelling, native))
                require(static["status"] == "valid" and static["evidence"] == "declarative-derivation",
                        (spelling, static))
                fields = static["outputColumns"]
                require(len(fields) == len(native["columns"]) and all(
                    col["name"] == name and same_type(col["type"], typ)
                    for col, (name, typ) in zip(fields, native["columns"])), (spelling, static, native))
                if "COLLATE" in sql and "unnest" in sql:
                    ordinal = "ORDINALITY" in sql
                    require(static["outputCollations"] == ["C", None if ordinal else "POSIX"] and
                            [col["nullable"] for col in fields] == [True, not ordinal], static)
            else:
                require(native == {"status": "prepare_error", "sqlstate": state}, (spelling, native))
                require(static["status"] == "invalid" and static["diagnostic"]["code"] == "postgresql." + state,
                        (spelling, static))
            for tier, status in (("contract", static["status"]),
                                 ("checked", "checked" if state == "00000" else "rejected")):
                result = subprocess.run([binary, "--assurance", tier], input=spelling, text=True,
                                        capture_output=True, timeout=30)
                doc = json.loads(result.stdout)
                require(not result.stderr and result.returncode == EXIT_CODES[status] and doc["status"] == status
                        and doc["profile"] == static["profile"]
                        and doc.get("outputColumns") == static.get("outputColumns")
                        and doc.get("diagnostic", {}).get("code") == static.get("diagnostic", {}).get("code"),
                        (spelling, tier, doc, static))

    # Effective profile entries override the unqualified stock fallback only.
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        path.write_text('{"tables":[]}')
        rich = Path(tmp) / "nonempty.json"
        rich.write_text('{"tables":[{"name":"t","columns":[{"name":"id","type":"int"}]}]}')
        for sql, code in NEGATIVE[-2:]:
            for text in (sql, typed(binary, sql)[1]):
                result, _ = typed(binary, text, path)
                require(result["status"] == "invalid" and result["externalConditions"] and
                        result["diagnostic"]["code"] == "postgresql." + code and
                        result["contextQuery"] == dict(rule="search-object", sqlstate=code) and
                        result["priorDiagnostic"]["code"] == "table_function_descriptor", (text, result))
                pending, _ = typed(binary, text, rich)
                require(pending["status"] == "unsupported" and "contextQuery" not in pending and
                        pending["diagnostic"] == result["priorDiagnostic"], (text, pending))
        path.write_text(json.dumps({"tables": [], "tableFunctions": [
            entry("json_to_record", ["text"], "scalar", type="integer")]}))
        for source, label in [("json_to_record('text')", "json_to_record"),
                              ("pg_catalog.json_to_record('{}') x(n int)", "n")]:
            doc, _ = typed(binary, "SELECT * FROM " + source, path)
            require(doc["status"] == "valid" and
                    [(c["name"], c["type"]) for c in doc["outputColumns"]] == [(label, "int32")], doc)


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    with connection(args) as pg, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True,
            options="-c default_transaction_read_only=on") as conn:
        require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
        count = inventory(conn)
        controls(conn, args.binary)
    print(f"PASS: {count} pg_proc candidates and {len(POSITIVE) + len(NEGATIVE)} table controls")


if __name__ == "__main__":
    main()
