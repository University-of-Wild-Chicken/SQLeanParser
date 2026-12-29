#!/usr/bin/env python3
"""Check contextual scalar resolution against PostgreSQL 16.15 Parse and Describe.

The application SQL is never bound or executed. This matters for sequence,
file and large-object calls and for deliberately invalid run-time arguments.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE, EXIT_CODES, ROOT
from check_initial_expressions_cli import typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from generate_postgresql_scalar_catalog import selected


def inventory(conn):
    source = (ROOT / "SQLean/SelectContract/ScalarSignatures.lean").read_text()
    # Inventory the two generated families as well as the explicit branches.
    rules = source.split("def completeScalarFamily :", 1)[1].split("\n\n", 1)[0]
    require(rules.endswith("| name => generatedTextFunctions.contains name || generatedCoercionFunctions.contains name"),
            rules)
    explicit = set(re.findall(r'"(\w+)"', rules))

    def generated(label):
        body = source.split("def " + label + " : List Name :=", 1)[1].split("]", 1)[0]
        return set(re.findall(r'"(\w+)"', body))

    text = generated("generatedTextFunctions")
    coercions = generated("generatedCoercionFunctions")
    require(coercions == set("""
        sin cos tan cot asin acos atan atan2 sind cosd tand cotd asind acosd atand atan2d
        sinh cosh tanh asinh acosh atanh log10 starts_with encode decode to_char to_number
    """.split()), coercions)
    historical = set("""
        hashint2 hashint4 hashint8 hashfloat4 hashfloat8 hashtext hashname hashbpchar hash_numeric
        time_hash timetz_hash timestamp_hash interval_hash uuid_hash jsonb_hash
        hashint2extended hashint4extended hashint8extended hashfloat4extended hashfloat8extended
        hashtextextended hashnameextended hashbpcharextended hash_numeric_extended time_hash_extended
        timetz_hash_extended timestamp_hash_extended interval_hash_extended uuid_hash_extended jsonb_hash_extended
        make_timestamptz date_trunc to_char lcm width_bucket sind cosd tand cotd asind acosd atan2d
        booland_statefunc boolor_statefunc get_bit set_bit encode string_to_array
    """.split())
    jsonb = {"jsonb_delete_path", "jsonb_strip_nulls", "jsonb_pretty", "jsonb_object", "jsonb_exists"}
    require(explicit == (historical - coercions) | jsonb
            and text == {"ascii", "bit_length", "chr", "md5", "repeat", "reverse", "strpos"},
            (explicit, text))
    names = explicit | text | coercions
    expected = {(f.name, f.oid, len(f.inputs)) for f in selected() if f.name in names}
    # The two-argument width_bucket is polymorphic and handled separately.
    expected.add(("width_bucket", 3218, 2))
    require([sum(name in group for name, _, _ in expected)
             for group in (historical, jsonb, text, coercions, coercions - historical)]
            == [66, 6, 10, 36, 20], "changed stock scalar signatures")
    rows = conn.execute("""
        SELECT proname, oid, pronargs, prokind, proretset, provariadic, pronargdefaults
        FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname=ANY(%s)
    """, (sorted(names),)).fetchall()
    require({row[:3] for row in rows} == expected and names == {row[0] for row in rows}
            and all(row[3:] == ("f", False, 0, 0) for row in rows), rows)
    require(conn.execute("""
        SELECT oid FROM pg_type WHERE typcategory='D' AND typispreferred
    """).fetchall() == [(1184,)], "expected timestamptz preference")
    return len(rows)


# Non-exact first arguments and integer rather than int8 seeds.
HASH_INPUTS = [
    ("hashchar", """'b'::"char" """), ("hashoidvector", "'1 2'::oidvector"),
    ("hashmacaddr", "'08:00:2b:01:02:04'::macaddr"), ("hashinet", "'192.168.1.2/24'::inet"),
    ("hashmacaddr8", "'08:00:2b:01:02:04:36:49'::macaddr8"),
    ("pg_lsn_hash", "'1/FF'::pg_lsn"), ("hash_array", "'{1,20.25}'::money[]"),
    ("hashint2", "NULL::smallint"), ("hashint4", "1"), ("hashint8", "1"),
    ("hashfloat4", "1"), ("hashfloat8", "1.0"), ("hashname", "NULL::text"),
    ("hashbpchar", "'abc'::text"), ("hashtext", "NULL::varchar(10)"),
    ("hash_numeric", "1"), ("hashoid", "1"), ("hash_array", "ARRAY[1,2]"),
    ("time_hash", "NULL::time(3)"), ("timetz_hash", "NULL::timetz"),
    ("timestamp_hash", "NULL::timestamp(4)"), ("interval_hash", "NULL::interval"),
    ("uuid_hash", "NULL::uuid"), ("jsonb_hash", "'{}'::jsonb"),
]


def queries():
    # Recheck the final scalar expression after projecting only grouping
    # keys and aggregate results into the output scope.
    yield "SELECT 'prefix:' || string_agg(v, ',') || '!' FROM (VALUES ('a'),('b')) t(v)"
    yield "SELECT i % 3 AS k, json_arrayagg(i RETURNING text) || '!' AS detail FROM generate_series(1,6) g(i) GROUP BY 1 ORDER BY count(*)"
    yield "SELECT v || 'a', CASE WHEN v || 'a' = 'aa' THEN 1 ELSE 0 END, count(*) FROM unnest(ARRAY['a','b']) u(v) GROUP BY v || 'a' ORDER BY 1"
    yield "SELECT pg_collation_for(percentile_disc(0.5) WITHIN GROUP (ORDER BY x COLLATE \"POSIX\")) FROM (VALUES ('a'),('b')) v(x)"
    yield "SELECT json_arrayagg(i) IS NULL, json_arrayagg(i RETURNING jsonb) IS NULL FROM generate_series(1,0) AS i"
    yield "SELECT json_object('v' : json_objectagg('k' : 1 RETURNING text) FORMAT JSON)"
    yield "SELECT format(string_agg('%s', ','), VARIADIC array_agg(i)) FROM generate_series(2,4) AS g(i)"
    # Describe only. A valid division operator can still fail at execution.
    for op in ("+", "-", "*", "/", "%"):
        yield f"SELECT (1::numeric(7,3)) {op} '0', '25' {op} 10::smallint"
    yield "SELECT ARRAY[1,2] = '{}', '{10,20}' <> ARRAY[10,20]"
    for value in ("100::money", "ARRAY[100::money]"):
        branch = f"SELECT x FROM (VALUES ({value})) AS v(x)"
        yield f"EXPLAIN (COSTS OFF) {branch} UNION {branch}"
    yield "SELECT array_remove(ARRAY['a','a'], 'a') = '{}'"
    yield "SELECT pg_current_xact_id() = '0', '1' <> pg_current_xact_id()"
    yield "SELECT pg_replication_origin_create('local_name') <> 0"
    yield "SELECT tand(15), cotd(45), tand(60) IN (0, 1, 2::float8)"
    yield "SELECT parse_ident('a.b'), parse_ident('a.b[]', strict => false)"
    yield "SELECT parse_ident(strict => true, str => 'a.b' COLLATE \"C\")::name[]"
    yield "SELECT array_in('{1,2}', 'int4'::regtype, -1), anyrange_in('[1,4)', 'int4range'::regtype, -1)"
    yield "SELECT xpath('/*','<x:a/>'), xpath('/*','<elem xmlns=''&lt;''/>')"
    yield "SELECT jsonb_path_query('1e1000','$.double()')"
    yield "SELECT abs(unnest(array[1,2,null,-3]))"
    yield "SELECT unnest(int4multirange(int4range('5', '6'), int4range('1', '2')))"
    yield "SELECT '1 2'::oidvector::int4[], '3 4'::int2vector::text[]"
    yield "SELECT 'int4'::regtype = 2, COALESCE('int4'::regtype, 0)"
    yield "SELECT 'int4'::regtype IN (2), 'int4'::regtype IN (NULL::bigint), 'int4'::regtype IN (NULL::int2)"
    for typ in ["int2vector", "oidvector"]:
        yield f"SELECT ARRAY[]::{typ}, ARRAY[1,2,NULL]::{typ}, ARRAY['1','2']::{typ}"
        for arg in [f"'11 22 33'::{typ}", f"ARRAY['11 22 33'::{typ}]",
                    f"ARRAY(SELECT '11 22 33'::{typ} FROM generate_series(1,5))"]:
            yield f"SELECT unnest({arg})"
            yield f"SELECT pg_typeof(unnest({arg}))"
    for typ, literal in [("int4range", "'[1,2)'"), ("nummultirange", "'{[1,2]}'"),
                         ("datemultirange", "NULL"), ("tstzrange", "NULL")]:
        yield f"SELECT range_agg(x), range_intersect_agg(x) FROM (VALUES ({literal}::{typ})) v(x)"
    yield "SELECT any_value(a) FILTER (WHERE a > 2), any_value(a) FROM (VALUES (2), (3), (NULL)) v(a)"
    yield "SELECT pg_catalog.any_value(a) FROM (VALUES (ARRAY['a','b'])) v(a)"
    yield "SELECT covar_pop(1.25, 2::float8), covar_samp(3, 4), corr(2.0, 1)"
    yield "SELECT count(*) >= 0 AS ok FROM pg_control_system()"
    yield "SELECT count(*) > 0 AS ok FROM pg_ls_waldir()"
    yield "SELECT rank('3') WITHIN GROUP (ORDER BY x) FROM generate_series(1,5) x"
    yield "SELECT rank('adam'::varchar) WITHIN GROUP (ORDER BY x) FROM (VALUES ('a'),('b')) v(x)"
    yield "SELECT json_object_agg_unique(i,i) FROM generate_series(1,3) i"
    for name, value in HASH_INPUTS:
        extended = name + ("_extended" if "_" in name else "extended")
        yield f"SELECT pg_catalog.{name}(v), {extended}(v, 0), {extended}(v, NULL::int4) AS seeded " \
              f"FROM (VALUES ({value})) AS x(v)"
    for expressions in [
        "format_type('varchar'::regtype, 42), format_type('bpchar'::regtype, NULL)",
        "100::money + 50::money, 10.3::money, ('-0.15'::money)::numeric",
        "date '1991-02-03' - time '04:05:06', '2 days'::interval * 3, interval '6 days' / 2.0",
        "json_extract_path('{}','x','y'), jsonb_extract_path_text('{}','x','y')",
        "'-32768 32767'::pg_catalog.int2vector, '-2147483648 4294967295'::oidvector",
        "date_trunc('century', DATE '2004-08-10'), date_trunc('day', NULL::timestamp)",
        "date_trunc('day', NULL::timestamptz, 'UTC'), to_char(NULL::date, 'DD')",
        "timestamptz(NULL::date, NULL::timetz), timestamptz(NULL::date, TIME '11:00'), date(now())",
        "width_bucket(1::numeric, 1, 10, 5), width_bucket(1::float8, 1, 10, 5), lcm(1::numeric, 2)",
        "sind(30), cosd(1), tand(1), atan2d(0, 1), asind(0), acosd(1)",
        "booland_statefunc(NULL,NULL), boolor_statefunc(NULL,true)",
        "get_bit(NULL::bytea, 42), set_bit(NULL::bytea, 42, 0), encode('abc','hex')",
        "pg_lsn(-1::numeric), pg_lsn(0), pg_lsn('NaN'::numeric)",
        "array_positions(NULL, NULL::int), array_remove(ARRAY[1.0,2.1], 1), array_remove(NULL,NULL)",
        "array_remove('{{1,2,2},{1,4,3}}', 2), width_bucket(1, ARRAY[2,3]), width_bucket(NULL,NULL)",
        "array_fill(1, NULL, ARRAY[2,2]), array_fill(1, ARRAY[2,2], '{}')",
        "array_shuffle(ARRAY[1]), array_dims(array_sample(NULL::int[], 1)), trim_array(NULL::bigint[], 2)",
        "array_to_json(ARRAY[1], false), json_build_object('a'), jsonb_build_object('a',1,'b')",
        "range_adjacent(numrange(1.0,2.0),numrange(3.0,NULL)), range_minus(int4range(1,3),int4range(2,3))",
        "ts_headline('{}'::json, tsquery('cat & dog'))",
        "ts_rewrite(ts_rewrite('new & !york', 'york', '!jersey'), 'jersey', 'mexico')",
        "ts_rewrite('5 <-> (1 & (2 <2> 3))', 'SELECT a,b FROM absent_table')",
        "tsquery_phrase('a', 'b'), tsquery('a <16384> (!x | y)')",
        "pg_read_file('unused',1,20), pg_read_binary_file('unused',true)",
        "loread(lo_open(1, 32), 4), lowrite(lo_open(1, 32), 'abc'), lo_truncate(lo_open(1,32), 10)",
        "pg_has_role('a','b','USAGE'), has_column_privilege(9999, 99::int2,'select')",
        "pg_partition_root(0), pg_get_viewdef(0)",
        "nextval('s'::text), currval('s'::text), setval('s'::text, 32), setval('s'::text,99,false)",
    ]:
        yield "SELECT " + expressions


# Unknowns converted through a selected input OID have a checked SQLSTATE.
INPUT_ERRORS = [
    ("SELECT 'bad' % 2", "22P02"),
    ("SELECT 1 + '2147483648'", "22003"),
    ("SELECT width_bucket('5'::text, ARRAY[3,4]::integer[])", "42883"),
    ("SELECT ARRAY[true]::int2vector", "42846"),
    ("SELECT ARRAY[true]::oidvector", "42846"),
    ("SELECT ARRAY['4294967296']::oidvector", "22003"),
    ("SELECT ARRAY['32768']::int2vector", "22003"),
    ("SELECT '32768'::int2vector", "22003"),
    ("SELECT '0 4294967296'::oidvector", "22003"),
    ("SELECT date '1991-02-03' - time with time zone '04:05:06 UTC'", "42883"),
    ("SELECT rank('fred') WITHIN GROUP (ORDER BY x) FROM generate_series(1,5) x", "22P02"),
    ("SELECT rank(3) WITHIN GROUP (ORDER BY x) FROM (VALUES ('a'),('b')) v(x)", "42804"),
    ("SELECT hashint4extended(1,'no')", "22P02"),
    ("SELECT array_remove(ARRAY[1,2],'oops')", "22P02"),
    ("SELECT get_bit('ab',42)", "22P02"),
    ("SELECT tsquery('a' COLLATE \"C\")", "42883"),
    ("SELECT tsquery(NULL COLLATE \"C\")", "42883"),
    ("SELECT ts_headline('doc',tsquery('a' COLLATE \"POSIX\"))", "42883"),
]
# Neither ambiguity nor an out-of-fragment input can justify a positive result.
BOUNDARIES = [
    ("SELECT v || string_agg(v, ',') FROM (VALUES ('a'),('b')) t(v)", "42803"),
    ("SELECT v, count(*) FROM unnest(ARRAY['a','b']) u(v) GROUP BY v || 'a'", "42803"),
    ("SELECT sum(i) + grouped.c0 FROM generate_series(1,2) AS grouped(c0) CROSS JOIN generate_series(1,2) AS g(i)", "42803"),
    ("SELECT sum(sum(i)) + 1 FROM generate_series(1,2) g(i)", "42803"),
    ("SELECT string_agg(v, ',') || '!' FROM (VALUES ('a')) AS t(v) GROUP BY 1", "42803"),
    ("SELECT '{1}'::integer[]::int2vector", "42846"),
    ("SELECT '{1}'::integer[]::oidvector", "42846"),
    ("SELECT 3::int / 'a'", "22P02"),
    ("SELECT 4::float8 % '5'", "42883"),
    ("SELECT ARRAY[1] = '{a}'", "22P02"),
    ("SELECT '1,2'::oidvector", "22P02"),
    ("SELECT '1a'::int2vector", "22P02"),
    ("SELECT '256.1.1.1'::inet", "22P02"),
    ("SELECT '123'::macaddr", "22P02"),
    ("SELECT '0/'::pg_lsn", "22P02"),
    ("SELECT 'z'::money", "22P02"),
    ("SELECT 'no_such_type'::regtype", "42704"),
    ("SELECT date_trunc('x',NULL)", "42725"),
    ("SELECT to_char(NULL,NULL)", "42725"),
    ("SELECT timestamptz(NULL::date,NULL)", "42725"),
    ("SELECT width_bucket('x'::text,ARRAY[1,2])", "42883"),
    ("SELECT range_minus(int4range(1,2),int8range(1,2))", "42883"),
    ("SELECT array_sample(ARRAY[1],2::bigint)", "42883"),
    ("SELECT hashint4extended(1,1::numeric)", "42883"),
    ("SELECT lo_open(0,true)", "42883"),
    ("SELECT pg_lsn(TRUE)", "42883"),
    ("SELECT tsquery('a <-> (b')", "42601"),
    ("SELECT tsquery('a <16385> b')", "22023"),
]


def controls(conn, binary):
    cache = {}
    cases = [(sql, "00000") for sql in queries()] + INPUT_ERRORS + BOUNDARIES
    for sql, state in cases:
        original, canonical = typed(binary, sql)
        rendered, again = typed(binary, canonical)
        require(rendered == original and canonical == again, (sql, canonical, original, rendered))
        for spelling in {sql, canonical}:
            native = observe(conn, spelling, cache)
            if state != "00000":
                require(native == {"status": "prepare_error", "sqlstate": state}, (spelling, native))
                require(original["status"] != "valid", (spelling, original))
                # All three ambiguous calls now have an exact SQLSTATE in
                # both assurance modes, including to_char with two NULLs.
                if (sql, state) in BOUNDARIES and state != "42725":
                    continue
                require(original["status"] == "invalid" and original["diagnostic"]["code"] == "postgresql." + state,
                        (spelling, original))
            else:
                require(native["status"] == "described" and not native["parameters"], (spelling, native))
                require(original["status"] == "valid" and original["evidence"] == "declarative-derivation",
                        (spelling, original))
                cols = original["outputColumns"]
                require(len(cols) == len(native["columns"]) and all(
                    c["name"] == label and same_type(c["type"], t)
                    for c, (label, t) in zip(cols, native["columns"])), (spelling, original, native))
            for tier, status in (("contract", original["status"]),
                                 ("checked", "checked" if state == "00000" else "rejected")):
                result = subprocess.run([binary, "--assurance", tier], input=spelling, text=True,
                                        capture_output=True, timeout=30)
                doc = json.loads(result.stdout)
                require(not result.stderr and result.returncode == EXIT_CODES[status] and doc["status"] == status
                        and doc["profile"] == original["profile"]
                        and doc.get("outputColumns") == original.get("outputColumns")
                        and doc.get("diagnostic", {}).get("code") == original.get("diagnostic", {}).get("code"),
                        (spelling, tier, doc, original))
    return len(cases)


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
        total = controls(conn, args.binary)
    print(f"PASS: {count} candidate signatures and {total} stock scalar controls")


if __name__ == "__main__":
    main()
