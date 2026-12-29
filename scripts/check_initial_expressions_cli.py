#!/usr/bin/env python3
"""Verify initial SELECT decisions using PostgreSQL 16.15 Parse and Describe.

Only catalog inventory queries are executed. In particular, the application
calls (including file, large object, XML and session functions) never receive
Bind or Execute, and all sessions use read-only transactions.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE, ROOT
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require


SOURCE = ROOT / "SQLean/InitialCatalog/CheckedCalls.lean"
PROFILE = "sqlean-pg16-initial-catalog-v0.1"
OID = {
    ".text": 25, ".int32": 23, ".int64": 20, ".bool": 16, ".doublePrecision": 701,
    ".bytea": 17, ".array .text": 1009, ".json": 114, ".jsonb": 3802,
    ".catalogAtom .anonymousRecord": 2249, ".catalogAtom .tsvector": 3614,
    ".catalogAtom .regconfig": 3734, ".catalogAtom .tid": 27, "queryType": 3615,
    "oid": 26, ".catalogAtom .xml": 142, ".array (.catalogAtom .xml)": 143,
    ".numeric []": 1700, ".time []": 1083, ".timestamp []": 1114,
}
PRIVILEGES = {
    "has_function_privilege", "has_parameter_privilege", "has_table_privilege",
    "has_schema_privilege", "has_sequence_privilege", "has_foreign_data_wrapper_privilege",
    "has_server_privilege", "has_type_privilege",
}
# The remaining families use polymorphic inputs, or select between several
# overloads of identical arity. These are the complete pg_proc candidate sets.
OTHER = {
    "array_dims": [("2277", 25)], "cardinality": [("2277", 23)], "array_ndims": [("2277", 23)],
    "array_to_json": [("2277", 114), ("2277 16", 114)],
    "array_sample": [("2277 23", 2277)], "trim_array": [("2277 23", 2277)],
    "array_position": [("5078 5077", 23), ("5078 5077 23", 23)],
    "array_positions": [("5078 5077", 1007)], "array_remove": [("5078 5077", 5078)],
    "array_replace": [("5078 5077 5077", 5078)], "array_cat": [("5078 5078", 5078)],
    "to_json": [("2283", 114)], "to_jsonb": [("2283", 3802)],
    "width_bucket": [("701 701 701 23", 23), ("1700 1700 1700 23", 23), ("5077 5078", 23)],
}


def inventory(conn):
    """Compare every Lean fixed signature and the complete overloaded families."""
    require(conn.info.server_version == 160015 and conn.info.transaction_status == 0, "expected PG 16.15")
    require(conn.execute("SHOW transaction_read_only").fetchone() == ("on",), "read-only session required")
    source = SOURCE.read_text()
    fixed = source.split("def fixed :", 1)[1].split("  | _, _ => none", 1)[0]
    expected, controls = [], []
    for line in fixed.splitlines()[1:]:
        if not line.strip():
            continue
        left, right = line.split(" => ")
        match = re.fullmatch(r"some \(\[(.*?)\], (.*)\)", right)
        require(match, line)
        inputs = [OID[name.strip()] for name in match[1].split(",")]
        result = OID[match[2]]
        for name, arity in re.findall(r'"(\w+)", (\d+)', left):
            require(int(arity) == len(inputs), line)
            controls.append("SELECT pg_catalog." + name + "(" + ",".join(["NULL"] * len(inputs)) + ") AS v")
            if (name, arity) == ("parse_ident", "1"):
                continue  # the default must be present on the two-argument signature
            expected.append((name, " ".join(map(str, inputs)), result, name in ("regexp_matches", "pg_ls_dir"),
                             int(name == "parse_ident"), 0, "f"))
    for name in PRIVILEGES:
        for user in ("", "19 ", "26 "):
            for obj in (["25"] if name == "has_parameter_privilege" else ["25", "26"]):
                expected.append((name, user + obj + " 25", 16, False, 0, 0, "f"))
    for name, candidates in OTHER.items():
        expected.extend((name, inputs, result, False, 0, 0, "f") for inputs, result in candidates)
    names = {r[0] for r in expected}
    require(names == set(re.findall(r'"(\w+)"', source)), "unaudited call name in CheckedCalls")
    actual = conn.execute("""SELECT proname, proargtypes::text, prorettype, proretset,
        pronargdefaults, provariadic, prokind FROM pg_proc
        WHERE pronamespace='pg_catalog'::regnamespace AND proname=ANY(%s)""", (sorted(names),)).fetchall()
    require(sorted(actual) == sorted(expected), (set(actual) - set(expected), set(expected) - set(actual)))
    casts = conn.execute("""SELECT castsource, casttarget FROM pg_cast WHERE castcontext='i'
        AND castsource IN (20,21,23,700,1700) AND casttarget IN (20,23,26,701,1700)
        AND castsource<>casttarget""").fetchall()
    required = {(21, 23), (21, 20), (23, 20), (700, 701), (1700, 701)}
    required.update((i, j) for i in (20, 21, 23) for j in (26, 701, 1700))
    require(set(casts) == required, casts)
    preferences = conn.execute("""SELECT oid, typcategory, typispreferred FROM pg_type
        WHERE oid IN (19,25,26,701,1700) ORDER BY oid""").fetchall()
    require(preferences == [(19, "S", False), (25, "S", True), (26, "N", True),
                            (701, "N", True), (1700, "N", False)], preferences)
    return controls, len(actual)


POSITIVE = [
    "SELECT parse_ident('Public.test') AS ids",
    "SELECT parse_ident('a')",
    "SELECT parse_ident('foo.boo[]', strict => false)",
    "SELECT regexp_matches('abc', '(b)', 'g')",
    "SELECT pg_get_object_address('table', '{t}', '{}')",
    "SELECT has_schema_privilege('u', 's', 'usage')",
    "SELECT has_function_privilege(1, 2, 'execute')",
    "SELECT has_parameter_privilege(NULL, 'enable_sort', 'set')",
    "SELECT has_table_privilege(3, 'select')",
    "SELECT json_object(ARRAY['k','v'])",
    "SELECT json_strip_nulls('{}')",
    """SELECT json_to_tsvector('english', '{"a":true}', '["all"]')""",
    "SELECT ts_rewrite('a', 'b', 'c')",
    "SELECT pg_catalog.lo_create(42)",
    "SELECT pg_read_file('unused', 1, 2, true)",
    "SELECT factorial(5)",
    "SELECT xpath('//x', '<r><x/></r>')",
    "SELECT to_json(42)",
    "SELECT to_jsonb('typed'::text)",
    "SELECT width_bucket(5, ARRAY[3, 4])",
    "SELECT width_bucket(5, '{}')",
    "SELECT width_bucket(1::numeric, 0, 10, 3)",
    "SELECT width_bucket(1::float8, 0, 10, 3)",
    "SELECT array_dims(ARRAY[1,2])",
    "SELECT array_ndims(ARRAY[[1,2],[3,4]])",
    "SELECT cardinality(ARRAY[1,2])",
    "SELECT trim_array(ARRAY[1,2], 1)",
    "SELECT array_cat(ARRAY[1,2], ARRAY[3,4])",
    "SELECT array_sample(ARRAY[1,2], 1)",
    "SELECT array_position(ARRAY[1,2], '2', 1)",
    "SELECT array_positions(ARRAY['a','b'], 'b')",
    "SELECT array_remove(ARRAY[1,NULL], NULL)",
    "SELECT array_replace(ARRAY[1,2], 2, 3)",
    "SELECT array_to_json(ARRAY[1,2])",
]
NEGATIVE = [
    ("SELECT missing_function(lower('hello'))", "42883"),
    ("SELECT * FROM missing_function(1 + 2)", "42883"),
    ("SELECT absent_schema.foo(1 + 2)", "3F000"),
    ("SELECT missing_function(VARIADIC ARRAY[1,2])", "42883"),
    ("SELECT ('(1,2)'::point <@> '(3,4)'::point)::numeric(8,2)", "42883"),
    ("SELECT pg_get_functiondef('absent_fn'::regproc)", "42883"),
    ("SELECT 'public.absent_fn()'::regprocedure", "42883"),
    ("SELECT 'ABSENT_ROLE'::regrole", "42704"),
    ("SELECT * FROM pg_partition_ancestors('missing_relation')", "42P01"),
]


def typed(binary, sql, schema=None):
    args = [binary, "--postgres-typed"]
    if schema is not None:
        args.extend(["--schema", schema])
    result = subprocess.run(args, input=sql, text=True, capture_output=True, timeout=30, check=True)
    item, = json.loads(result.stdout)["statements"]
    return item["static"], item["canonical"]


def controls(conn, binary, path):
    fixed, count = inventory(conn)
    cache = {}
    cases = [(sql, "00000") for sql in fixed + POSITIVE] + NEGATIVE
    for sql, state in cases:
        original, canonical = typed(binary, sql)
        rendered, again = typed(binary, canonical)
        require(rendered == original and canonical == again, ("unstable rendering", sql))
        for spelling, static in [(sql, original), (canonical, rendered)]:
            native = observe(conn, spelling, cache)
            if state == "00000":
                require(static["status"] == "valid" and static["evidence"] == "declarative-derivation",
                        (sql, static))
                require(native["status"] == "described" and native["parameters"] == [], (sql, native))
                col, = static["outputColumns"]
                (label, typ), = native["columns"]
                require(label == col["name"] and same_type(col["type"], typ), (sql, native, static))
            else:
                require(native == {"status": "prepare_error", "sqlstate": state}, (sql, native))
                require(static["status"] == "invalid" and static["diagnostic"]["code"] == "postgresql." + state,
                        (sql, static))
    path.write_text('{"tables":[]}')
    with conn.cursor() as cur:
        cur.execute("SELECT oid,proargtypes::text,prorettype,proisstrict,provolatile FROM pg_catalog.pg_proc "
                    "WHERE proname='cardinality' AND pronamespace='pg_catalog'::regnamespace")
        require(cur.fetchall() == [(3179,"2277",23,True,"i")], "unexpected pg_catalog.cardinality signature")
    for sql in ["SELECT cardinality(ARRAY[1,2])", "SELECT pg_catalog.cardinality(ARRAY[1,NULL,2])",
                "SELECT cardinality(NULL::int[])", "SELECT cardinality(ARRAY[]::integer[])",
                "SELECT cardinality(ARRAY[[1,2],[3,4]])"]:
        _, canonical = typed(binary, sql)
        for spelling in [sql, canonical]:
            explicit, _ = typed(binary, spelling, path)
            native = observe(conn, spelling, cache)
            require(explicit["profile"] == "sqlean-basic-select-v0.37" and explicit["status"] == "valid"
                    and explicit["outputColumns"] == [{"name": "cardinality", "type": "int32", "nullable": True}],
                    (spelling, explicit))
            require(native["status"] == "described" and native["parameters"] == [], (spelling, native))
            (label, typ), = native["columns"]
            require(label == "cardinality" and same_type("int32", typ), (spelling, native))
    for sql in ["SELECT cardinality(1)", "SELECT cardinality(ARRAY[1],2)"]:
        _, canonical = typed(binary, sql)
        for spelling in [sql, canonical]:
            explicit, _ = typed(binary, spelling, path)
            require(explicit["status"] != "valid" and
                    observe(conn, spelling, cache) == {"status": "prepare_error", "sqlstate": "42883"},
                    (spelling, explicit))
    for sql in ["SELECT parse_ident('a')", "SELECT parse_ident('foo.boo[]', strict => false)"]:
        fresh, canonical = typed(binary, sql)
        for spelling in [sql, canonical]:
            explicit, _ = typed(binary, spelling, path)
            require(fresh == explicit and fresh["profile"] == "sqlean-basic-select-v0.37"
                    and fresh["outputColumns"] == [{"name": "parse_ident", "type": "text[]", "nullable": True}],
                    (spelling, fresh, explicit))
    # The supplied profile can use a unique stock signature. Only describe
    # the call, since executing lo_create would allocate a large object.
    sql = "SELECT pg_catalog.lo_create(42)"
    fresh, canonical = typed(binary, sql)
    require(fresh["profile"] == PROFILE and fresh["status"] == "valid", (sql, fresh))
    signature = conn.execute(
        "SELECT oid, proargtypes::text, prorettype, proretset FROM pg_catalog.pg_proc "
        "WHERE proname = 'lo_create' AND pronamespace = 'pg_catalog'::regnamespace"
    ).fetchall()
    require(signature == [(715, "26", 26, False)], signature)
    for spelling in [sql, canonical]:
        explicit, again = typed(binary, spelling, path)
        native = observe(conn, spelling, cache)
        require(again == canonical and explicit["status"] == "valid"
                and explicit["profile"] == "sqlean-pg16-supplied-analysis-v0.1"
                and explicit["procedureOid"] == 715 and explicit["returnsSet"] is False
                and explicit["externalConditions"] and explicit["outputColumns"] == fresh["outputColumns"]
                == [{"name": "lo_create", "type": "oid", "nullable": True}], (spelling, explicit))
        require(native["status"] == "described" and native["parameters"] == [], (spelling, native))
        (label, typ), = native["columns"]
        require(label == "lo_create" and same_type("oid", typ), (spelling, native))
    for sql in ["SELECT missing_function(1 + 2)", "SELECT 'absent_fn'::regproc"]:
        fresh, _ = typed(binary, sql)
        explicit, _ = typed(binary, sql, path)
        require(fresh["profile"] == PROFILE and explicit["profile"] != PROFILE
                and explicit["status"] == "invalid" and explicit["externalConditions"]
                and explicit["diagnostic"]["code"] == fresh["diagnostic"]["code"] == "postgresql.42883"
                and explicit["expressionResolution"]["sqlstate"] == "42883"
                and observe(conn, sql, cache).get("sqlstate") == "42883", (sql, fresh, explicit))
    for sql in ["SELECT parse_ident('a') WHERE 1", "SELECT array_remove(ARRAY[1,2], 'oops')",
                "SELECT json_strip_nulls('invalid')", "SELECT has_parameter_privilege(123,'set')",
                "SELECT xpath('/', '<unclosed>')", "SELECT width_bucket('x'::text,ARRAY[1,2])",
                "SELECT to_json('untyped')", "SELECT parse_ident('a') FROM missing_function('x'::int)"]:
        static, _ = typed(binary, sql)
        require(static["status"] != "valid" and static["profile"] != PROFILE, (sql, static))
        require(observe(conn, sql, cache)["status"] == "prepare_error", sql)
    return count, len(cases)


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory(prefix="sqlean-expressions-") as tmp:
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                             dbname="postgres", autocommit=True,
                             options="-c default_transaction_read_only=on") as conn:
            count, cases = controls(conn, args.binary, Path(tmp) / "explicit.json")
    print(f"PASS: {count} PG16 signatures, {cases} SELECT pairs, argument controls and explicit catalog precedence")


if __name__ == "__main__":
    main()
