#!/usr/bin/env python3
"""Check JSONB calls, operators, descriptors and subscript transformation.

The pinned regression file supplies 66 reviewed SELECT fragments. They
are sent individually for Parse and Describe, without their prelude.
Only stock metadata queries are executed.
"""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE
from check_initial_catalog_select_cli import PROFILE as CATALOG, direct
from check_initial_database_transitions_cli import local_cluster
from check_initial_expressions_cli import typed
from check_postgresql_grammar_cli import ROOT, require
from check_postgresql_raw_actions_cli import digest
from check_vendored_postgresql_cli import source_spans

SOURCE = ROOT / "fixtures/extended_types/sources/postgres/src/test/regress/sql/jsonb.sql"
CHECKSUM = "136298080a23e5046eb99813168180377b5b6fa6bc036f47af8e5d7b08618061"
PROFILE = "sqlean-pg16-initial-scalar-boundaries-v0.1"

# Native result, fresh rule, diagnostic with a supplied empty schema,
# and starting line numbers in the unmodified PostgreSQL regression file.
SOURCE_CASES = [
    ("00000", "catalog", "relation_binding",
     [106, 364]),
    ("00000", "jsonb-expression", "aggregate_signature",
     [401, 417]),
    ("42704", "jsonb-descriptor", "table_function_descriptor",
     [739]),
    ("00000", "jsonb-expression", "function_signature",
     [1115, 1116, 1117, 1118, 1119]),
    ("00000", "jsonb-expression", "unknown_string_context",
     [1120, 1121, 1122, 1123, 1124, 1125, 1165, 1166, 1167]),
    ("00000", "jsonb-expression", "operator_signature",
     [1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134, 1136, 1137, 1138, 1168, 1169, 1170]),
    ("00000", "jsonb-expression", "pg_scalar_operands",
     [1157, 1158, 1159, 1160, 1171, 1172, 1173]),
    ("00000", "jsonb-arguments", "function_signature",
     [1222, 1225, 1228]),
    ("00000", "jsonb-expression", "jsonb_subscript",
     [1263, 1265, 1266, 1268, 1269, 1270, 1272, 1276, 1277, 1279, 1280, 1281, 1282, 1283, 1284, 1285, 1286, 1287]),
    ("42804", "jsonb-expression", "jsonb_subscript",
     [1273, 1291, 1292, 1293, 1294]),
]
EXAMPLES = [
    ("SELECT jsonb_delete('[]'::jsonb, 'k') AS b", "00000", "jsonb-expression", "function_signature"),
    ("SELECT pg_catalog.jsonb_delete('[]'::jsonb, -1)", "00000", "jsonb-expression", "function_signature"),
    ("SELECT jsonb_delete('{}'::jsonb, '{a,b}'::text[])", "42883", "jsonb-expression", "function_signature"),
    ("SELECT '{}'::jsonb - 'key' AS deleted", "00000", "jsonb-expression", "unknown_string_context"),
    ("SELECT '[]'::jsonb - -10 AS el", "00000", "jsonb-expression", "operator_signature"),
    ("SELECT '{}'::jsonb #- '{a}' AS deleted", "00000", "jsonb-expression", "pg_scalar_operands"),
    ("SELECT '{}'::jsonb #- 'a' AS bad_path", "22P02", "jsonb-expression", "pg_scalar_operands"),
    ("SELECT pg_column_size('{}'::jsonb - 'b') = pg_column_size('{}'::jsonb) AS size", "00000", "jsonb-expression", "unknown_string_context"),
    ("SELECT ('[]'::jsonb)[-4] AS x", "00000", "jsonb-expression", "jsonb_subscript"),
    ("SELECT ('[]'::jsonb)[NULL]['x'][2] AS x", "00000", "jsonb-expression", "jsonb_subscript"),
    ("SELECT ('[]'::jsonb)[true] AS bad", "42804", "jsonb-expression", "jsonb_subscript"),
    ("SELECT ('[]'::jsonb)[1.10] AS bad", "42804", "jsonb-expression", "jsonb_subscript"),
    ("SELECT ('[]'::jsonb)[0]['x'][:1] AS bad", "42804", "jsonb-expression", "jsonb_subscript"),
    ("SELECT jsonb_set_lax(j, '{key}', NULL) FROM (VALUES ('[]'::jsonb)) v(j)", "00000", "jsonb-arguments", "function_signature"),
    ("SELECT jsonb_set_lax(j, '{key}', NULL, true, t) FROM (VALUES ('[]'::jsonb,'nonsense')) v(j,t)", "00000", "jsonb-arguments", "function_signature"),
    ("SELECT jsonb_set_lax(j, 'bad', NULL) FROM (VALUES ('[]'::jsonb)) v(j)", "22P02", "jsonb-arguments", "function_signature"),
    ("SELECT jsonb_object_agg(null, 'a') AS obj", "00000", "jsonb-expression", "aggregate_signature"),
    ("SELECT jsonb_object_agg(DISTINCT 'key', 'value') AS obj", "00000", "jsonb-expression", "aggregate_signature"),
    ("SELECT jsonb_object_agg('key',null)", "00000", "jsonb-expression", "aggregate_signature"),
    ("SELECT jsonb_set_lax(j, '{key}', null) FROM (VALUES (true)) v(j)", "42883", "jsonb-arguments", "function_signature"),
    ("SELECT '[]'::jsonb #- ('{}'::text[])", "00000", "jsonb-expression", "pg_scalar_operands"),
    ("SELECT pg_catalog.jsonb_delete('{}'::jsonb,'x'::text)", "00000", "jsonb-expression", "function_signature"),
    ("SELECT pg_catalog.jsonb_object_agg(NULL, NULL)", "00000", "jsonb-expression", "aggregate_signature"),
    ("SELECT ('[]'::jsonb)[1][-1] AS v", "00000", "jsonb-expression", "jsonb_subscript"),
    ("SELECT ('{}'::jsonb)[2147483648] AS v", "42804", "jsonb-expression", "jsonb_subscript"),
    ("SELECT '{}'::jsonb - ('k'::text)", "00000", "jsonb-expression", "operator_signature"),
    ("SELECT * FROM jsonb_to_record('{}'::jsonb) AS r(z jsonb, p missing_type)", "42704", "jsonb-descriptor", "table_function_descriptor"),
    ("SELECT * FROM pg_catalog.jsonb_to_record('{}'::jsonb) AS r(z int, p missing_schema.missing_type)", "3F000", "jsonb-descriptor", "table_function_descriptor"),
    ("SELECT jsonb_set_lax(j, 'bad', NULL) FROM (VALUES (true)) v(j)", "42883", "jsonb-arguments", "function_signature"),
    ("SELECT jsonb_set_lax(j, '{}', null, false) FROM (VALUES ('[]'::jsonb)) v(j)", "00000", "jsonb-arguments", "function_signature"),
    ("SELECT to_jsonb(histogram_bounds) AS val FROM pg_stats", "00000", "catalog", "relation_binding"),
    ("SELECT pg_catalog.to_jsonb(s.histogram_bounds) FROM pg_catalog.pg_stats AS s ORDER BY s.attname", "00000", "catalog", "relation_binding"),
    ("SELECT ('[]'::jsonb)[1.0:2] AS v", "42804", "jsonb-expression", "jsonb_subscript"),
    ("SELECT ('[]'::jsonb)['k'][false] AS v", "42804", "jsonb-expression", "jsonb_subscript"),
    ("SELECT ('[]'::jsonb)[NULL][1.5] AS v", "42804", "jsonb-expression", "jsonb_subscript"),
    ("SELECT jsonb_delete('null'::jsonb, 'a') AS z", "00000", "jsonb-expression", "function_signature"),
    ("SELECT '{}'::jsonb OPERATOR(pg_catalog.#-) '{a}'", "00000", "jsonb-expression", "pg_scalar_operands"),
    ("SELECT '{}'::jsonb #- 'not_array'", "22P02", "jsonb-expression", "pg_scalar_operands"),
    ("SELECT jsonb_delete('[]'::jsonb, 3) AS v", "00000", "jsonb-expression", "function_signature"),
    ("SELECT ('[]'::jsonb)['3'] AS v", "00000", "jsonb-expression", "jsonb_subscript"),
    ("SELECT pg_column_size('[]'::jsonb) = pg_column_size('[]'::jsonb - 0) AS zero", "00000", "jsonb-expression", "function_signature"),
]
GUARDS = [
    ("SELECT '{}'::jsonb - '{a'::text[] AS bad_path", "22P02", "invalid", "postgresql.22P02"),
    ("SELECT 'bad'::jsonb - 'a' AS bad_json", "22P02", "invalid", "postgresql.22P02"),
    ("SELECT ('bad'::jsonb)['x'] AS bad", "22P02", "invalid", "postgresql.22P02"),
    ("SELECT ('[]'::jsonb)[2]", "00000", "valid", None),
    ("SELECT pg_column_size('{}'::jsonb) = pg_column_size('{}'::jsonb)", "00000", "valid", None),
    ("SELECT x - 'k' FROM missing_table", "42P01", "invalid", "relation_binding"),
    ("SELECT public.jsonb_delete('[]'::jsonb,'k')", "42883", "invalid", "postgresql.42883"),
    ("SELECT 1 - '2'", "00000", "valid", None),
    ("SELECT * FROM jsonb_to_record('bad'::jsonb) AS r(x int, y missing_type)", "22P02", "invalid", "postgresql.22P02"),
    ("SELECT jsonb_set_lax(j, '{}', NULL) FROM (VALUES ('[]'::jsonb)) v(k)", "42703", "invalid", "column_binding"),
    ("SELECT ARRAY[1,2]::int[] AS v FROM pg_class", "00000", "valid", None),
]


def cases():
    require(digest(SOURCE) == CHECKSUM, "JSONB regression source changed")
    text = SOURCE.read_bytes().decode()
    selected = {line: (state, rule, code) for state, rule, code, lines in SOURCE_CASES for line in lines}
    source = {}
    for kind, start, end in source_spans(text):
        if kind != "sql":
            continue
        line = text.count("\n", 0, start) + 1
        if line in selected:
            sql = text[start:end].rstrip().removesuffix(";")
            require(line not in source and sql.lower().startswith("select "), (line, sql))
            source[line] = (sql, *selected[line])
    require(source.keys() == selected.keys() and len(source) == 66, "source span drift")
    result = list(source.values()) + EXAMPLES
    require(len(result) == len({r[0] for r in result}) == 107 and len(GUARDS) == 11, "probe drift")
    return result


def inventory(conn):
    require(conn.info.server_version == 160015, conn.info.server_version)
    conn.execute("SET default_transaction_read_only=on")
    functions = conn.execute("""
        SELECT p.proname,oidvectortypes(p.proargtypes),p.prorettype::regtype::text,p.prokind,
               p.pronargdefaults,p.provariadic::regtype::text
        FROM pg_catalog.pg_proc p
        WHERE p.pronamespace='pg_catalog'::regnamespace AND p.proname IN
          ('jsonb_delete','jsonb_delete_path','pg_column_size','jsonb_set_lax','jsonb_object_agg',
           'jsonb_to_record','jsonb_build_object','to_jsonb','pg_my_temp_schema','row_to_json')
    """).fetchall()
    require(set(functions) == {
        ("jsonb_build_object", "", "jsonb", "f", 0, "-"),
        ("jsonb_build_object", '"any"', "jsonb", "f", 0, '"any"'),
        ("jsonb_delete", "jsonb, integer", "jsonb", "f", 0, "-"),
        ("jsonb_delete", "jsonb, text", "jsonb", "f", 0, "-"),
        ("jsonb_delete", "jsonb, text[]", "jsonb", "f", 0, "text"),
        ("jsonb_delete_path", "jsonb, text[]", "jsonb", "f", 0, "-"),
        ("jsonb_object_agg", '"any", "any"', "jsonb", "a", 0, "-"),
        ("jsonb_set_lax", "jsonb, text[], jsonb, boolean, text", "jsonb", "f", 2, "-"),
        ("jsonb_to_record", "jsonb", "record", "f", 0, "-"),
        ("pg_column_size", '"any"', "integer", "f", 0, "-"),
        ("pg_my_temp_schema", "", "oid", "f", 0, "-"),
        ("row_to_json", "record", "json", "f", 0, "-"),
        ("row_to_json", "record, boolean", "json", "f", 0, "-"),
        ("to_jsonb", "anyelement", "jsonb", "f", 0, "-"),
    }, functions)
    operators = conn.execute("""
        SELECT o.oprname,o.oprright::regtype::text,o.oprresult::regtype::text,p.proname
        FROM pg_catalog.pg_operator o JOIN pg_catalog.pg_proc p ON p.oid=o.oprcode
        WHERE o.oprleft='jsonb'::regtype AND o.oprname IN ('-','#-')
    """).fetchall()
    require(set(operators) == {
        ("#-", "text[]", "jsonb", "jsonb_delete_path"),
        ("-", "text", "jsonb", "jsonb_delete"),
        ("-", "text[]", "jsonb", "jsonb_delete"),
        ("-", "integer", "jsonb", "jsonb_delete"),
    }, operators)


def verdict(doc):
    return doc["status"], doc.get("diagnostic", {}).get("code")


def compare(sql, rule, doc, native, checked=False):
    if rule == "catalog":
        require(doc["profile"] == CATALOG, (sql, doc))
    else:
        require(doc["profile"] == PROFILE and doc["scalarRule"] == rule, (sql, doc))
    require(doc["externalConditions"] and doc["assurance"] == ("executable" if checked else "declarative"),
            (sql, doc))
    if native["status"] == "prepare_error":
        require(verdict(doc) == ("rejected" if checked else "invalid", "postgresql." + native["sqlstate"])
                and doc["evidence"] == "none" and "outputColumns" not in doc, (sql, doc, native))
        return
    require(native["status"] == "described" and not native["parameters"] and doc["catalogUnchanged"]
            and doc["status"] == ("checked" if checked else "valid")
            and doc["evidence"] == ("checker-acceptance" if checked else "declarative-derivation"),
            (sql, doc, native))
    fields = native["columns"]
    require(len(fields) == len(doc["outputColumns"]) and all(
        c["name"] == name and same_type(c["type"], typ)
        for c, (name, typ) in zip(doc["outputColumns"], fields)), (sql, doc, native))
    require(doc["outputCollations"] == ["C" if typ == "name" else None for _, typ in fields], (sql, doc))
    if rule != "catalog":
        require(doc["sqlOutputTypes"] == [typ for _, typ in fields] and doc["inferredParameterTypes"] == [],
                (sql, doc, native))


def verify(conn, binary, schema):
    inventory(conn)
    cache, totals = {}, Counter()
    def pair(sql, expected):
        original, canonical = typed(binary, sql)
        rendered, again = typed(binary, canonical)
        require(original == rendered and canonical == again, (sql, canonical, original, rendered))
        native = observe(conn, sql, cache)
        require(native == observe(conn, canonical, cache) and native.get("sqlstate", "00000") == expected
                and native["status"] == ("described" if expected == "00000" else "prepare_error"),
                (sql, native, expected))
        return original, canonical, native

    for sql, expected, rule, code in cases():
        original, canonical, native = pair(sql, expected)
        for text in (sql, canonical):
            require(direct(binary, "contract", text) == original, ("public report", text))
            compare(sql, rule, original, native)
            compare(sql, rule, direct(binary, "checked", text), native, True)
            explicit, _ = typed(binary, text, schema)
            status = "invalid" if rule == "catalog" else "unsupported"
            require(verdict(explicit) == (status, code) and "scalarRule" not in explicit, (sql, explicit))
        totals[expected] += 1

    for sql, expected, status, code in GUARDS:
        original, canonical, _ = pair(sql, expected)
        require(verdict(original) == (status, code), (sql, original))
        for text in (sql, canonical):
            require(direct(binary, "contract", text) == original, ("public guard", text))
    return totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin.resolve()) as conn:
        schema = Path(tmp) / "empty.json"
        schema.write_text('{"tables":[]}')
        totals = verify(conn, args.binary, schema)
    print(f"JSONB Parse/Describe: {dict(totals)}, both spellings, {len(GUARDS)} guards")


if __name__ == "__main__":
    main()
