#!/usr/bin/env python3
"""Check qualified collations, unknown operands and unary signs.

These probes compare both fresh-catalog assurance tiers with PostgreSQL
16.15 Parse and Describe. No tested SELECT is executed. Explicit empty
catalogs record the original diagnostic alongside the conditional result.
"""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE
from check_collation_boundaries_cli import load_cases as collations
from check_initial_catalog_select_cli import direct
from check_initial_database_transitions_cli import local_cluster
from check_initial_expressions_cli import typed
from check_initial_routine_options_cli import assurance
from check_ordering_constants_cli import load_cases as ordering, SIGNED_PROFILE
from check_initial_standalone_calls_cli import compare as compare_call
from check_postgresql_grammar_cli import require

DATABASE = "collation_database"
SCHEMA = "collation_environment"
OPERAND = "unknown_string_context"
FIXTURES = [
    ("collation-boundary-lookup-current-db", "00000", DATABASE),
    ("collation-boundary-lookup-other-db", "0A000", DATABASE),
    ("collation-boundary-unknown-arithmetic-one", "00000", OPERAND),
    ("collation-boundary-unknown-boolean", "00000", OPERAND),
    ("collation-snapshot-qualified-hidden", "3F000", SCHEMA),
    ("ordering-constant-083", "42725", OPERAND),
    ("ordering-constant-086", "00000", OPERAND),
    ("ordering-constant-089", "42725", OPERAND),
    ("collation-boundary-lookup-qualified", "3F000", SCHEMA),
    ("collation-boundary-lookup-hidden-qualified", "3F000", SCHEMA),
    ("collation-boundary-lookup-utf8", "3F000", SCHEMA),
    ("collation-boundary-lookup-dotted", "3F000", SCHEMA),
]
EXAMPLES = [
    ("SELECT ('1' COLLATE \"C\")+1", "00000", OPERAND),
    ("SELECT 2+('1' COLLATE \"POSIX\")", "00000", OPERAND),
    ("SELECT ('bad' COLLATE \"C\")+1", "22P02", OPERAND),
    ("SELECT ('2147483648' COLLATE \"C\")=1", "22003", OPERAND),
    ("SELECT 4/('0' COLLATE \"C\") AS x", "00000", OPERAND),
    ("SELECT ('bad' COLLATE \"C\") OR false", "22P02", OPERAND),
    ("SELECT true AND ('y' COLLATE \"POSIX\")", "00000", OPERAND),
    ("SELECT NOT ('0' COLLATE \"C\")", "00000", OPERAND),
    ("SELECT 'abc' COLLATE postgres.pg_catalog.\"POSIX\"", "00000", DATABASE),
    ("SELECT 'abc' COLLATE postgres.public.\"C\"", "42704", DATABASE),
    ("SELECT 'abc' COLLATE postgres.void_schema.\"C\"", "3F000", DATABASE),
    ("SELECT 'x' COLLATE missing_ns.\"C\"", "3F000", SCHEMA),
    ("SELECT 'abc' COLLATE postgres.pg_catalog.missing", "42704", DATABASE),
    ("SELECT 'abc' COLLATE postgres.pg_catalog.\"en-x-icu\"", "00000", DATABASE),
    ("SELECT 'abc' COLLATE postgres.pg_catalog.\"C\", 'b' COLLATE pg_catalog.\"POSIX\"", "00000", DATABASE),
    ("SELECT -'1' AS neg", "42725", OPERAND),
    ("SELECT +'1' AS pos", "00000", OPERAND),
    ("SELECT - (+'1')", "00000", OPERAND),
    ("SELECT +'+foo' AS val", "22P02", OPERAND),
    ("SELECT 11 ORDER BY +'x'", "22P02", OPERAND),
    ("SELECT 11 ORDER BY -'x'", "42725", OPERAND),
    ("SELECT 11 ORDER BY - (+'3') DESC NULLS LAST", "00000", OPERAND),
    ("SELECT 11 ORDER BY -'2', + '3'", "42725", OPERAND),
    ("SELECT ('1' COLLATE not_installed)+1", "42704", OPERAND),
    ("SELECT ('true' COLLATE missing_ns.\"C\") AND true", "3F000", OPERAND),
    ("SELECT 'a' AS x ORDER BY -'1'", "42725", OPERAND),
    ("SELECT 1,2 ORDER BY +'Infinity'", "00000", OPERAND),
    ("SELECT ('1' COLLATE postgres.pg_catalog.\"C\")+1", "00000", OPERAND),
    ("SELECT ('0' COLLATE \"C\") = FALSE", "00000", OPERAND),
    ("SELECT 1 ORDER BY + '1.2'", "00000", OPERAND),
    ("SELECT +'3e9999'", "22003", OPERAND),
    ("SELECT ('1' COLLATE \"C\")-1", "00000", OPERAND),
    ("SELECT ('x' COLLATE \"C\")=1", "22P02", OPERAND),
    ("SELECT - ('x' COLLATE missing_ns.\"C\")", "3F000", OPERAND),
    ("SELECT + ('4' COLLATE \"C\")", "00000", OPERAND),
    ("SELECT + ( -'1') ORDER BY + 'bad'", "42725", OPERAND),
    ("SELECT 1 AS x, ('bad' COLLATE \"C\") - 1 AS y ORDER BY -'4'", "22P02", OPERAND),
    ("SELECT 'x' COLLATE postgres.pg_catalog.\"default\"", "00000", DATABASE),
    ("SELECT 'x' COLLATE public.\"C\"", "42704", SCHEMA),
    ("SELECT 'x' COLLATE db_other.absent.\"C\"", "0A000", DATABASE),
    ("SELECT 11 ORDER BY +'1e309'", "22003", OPERAND),
    ("SELECT 1 ORDER BY -'5' DESC NULLS FIRST", "42725", OPERAND),
    ("SELECT 'x' COLLATE another_database.pg_catalog.\"C\", 2+('bad' COLLATE \"C\")", "0A000", DATABASE),
    ("SELECT +'2' ORDER BY + '4', - '0'", "42725", OPERAND),
    ("SELECT 1 ORDER BY + '1.23' DESC", "00000", OPERAND),
    ("SELECT + '1' ORDER BY + '2'", "00000", OPERAND),
    ("SELECT +'1' AS x, -'2' AS y", "42725", OPERAND),
    ("SELECT 1 AS x ORDER BY --comment\n- '4'", "42725", OPERAND),
    ("SELECT 1, 'foo' AS b ORDER BY + '3'", "00000", OPERAND),
    ("SELECT 10+('2147483649x' COLLATE \"C\")", "22P02", OPERAND),
    ("SELECT 10+('9999999999x' COLLATE \"C\")", "22003", OPERAND),
    ("SELECT 1=('0x_10' COLLATE \"C\")", "00000", OPERAND),
    ("SELECT ('' COLLATE \"POSIX\")=true", "22P02", OPERAND),
    ("SELECT true > ('y' COLLATE \"C\")", "00000", OPERAND),
    ("SELECT ('.5' COLLATE \"C\")+1", "22P02", OPERAND),
    ("SELECT + '0e999' AS x", "00000", OPERAND),
    ("SELECT + '1e-400'", "22003", OPERAND),
    ("SELECT 1+'1' COLLATE \"C\"", "00000", OPERAND),
    ("SELECT ('2' COLLATE pg_catalog.\"default\") % 3", "00000", OPERAND),
    ("SELECT + '9' ORDER BY + '3.2', - ('9' COLLATE \"C\")", "42725", OPERAND),
    ("SELECT 'x' COLLATE postgres.pg_catalog.\"C.utf8\"", "00000", DATABASE),
    ("SELECT 'x' COLLATE postgreS.Pg_Catalog.\"C\"", "00000", DATABASE),
    ("SELECT +('0' COLLATE \"missing\") AS v", "42704", OPERAND),
    ("SELECT 1 ORDER BY +('0' COLLATE \"C\")", "00000", OPERAND),
    ("SELECT true AND ('of' COLLATE postgres.pg_catalog.\"C\")", "00000", OPERAND),
    ("SELECT ('2' COLLATE missing_namespace.\"C\") = TRUE", "3F000", OPERAND),
    ("SELECT ('' COLLATE \"C\") = 1", "22P02", OPERAND),
    ("SELECT NOT ('1' COLLATE no_schema.\"C\")", "3F000", OPERAND),
    ("SELECT 'x' COLLATE pg_toast.\"C\"", "42704", SCHEMA),
]
TEXT = {
    "SELECT 'a' COLLATE postgres.pg_catalog.\"C\" AS v": ["C"],
    "SELECT 'abc' COLLATE postgres.pg_catalog.\"POSIX\"": ["POSIX"],
    "SELECT 'abc' COLLATE postgres.pg_catalog.\"en-x-icu\"": ["custom:pg_catalog.en-x-icu"],
    "SELECT 'abc' COLLATE postgres.pg_catalog.\"C\", 'b' COLLATE pg_catalog.\"POSIX\"": ["C", "POSIX"],
    "SELECT 'x' COLLATE postgres.pg_catalog.\"default\"": ["default"],
    "SELECT 1, 'foo' AS b ORDER BY + '3'": [None, "default"],
    "SELECT 'x' COLLATE postgres.pg_catalog.\"C.utf8\"": ["custom:pg_catalog.C.utf8"],
    "SELECT 'x' COLLATE postgreS.Pg_Catalog.\"C\"": ["C"],
}
GUARDS = [
    ("SELECT 'x' COLLATE no_name, 'x' COLLATE no_such_schema.\"C\"", "42704", "invalid", "postgresql.42704"),
    ('SELECT \'x\' COLLATE "C"', '00000', 'valid', None),
    ("SELECT 'x' COLLATE missing", '42704', 'invalid', 'postgresql.42704'),
    ('SELECT 1 ORDER BY -1', '42P10', 'invalid', 'order_position'),
    ('SELECT (1 COLLATE "C")', '42804', 'invalid', 'collation_type'),
    ('SELECT missing_name, (\'true\' COLLATE "C") AND true', '42703', 'invalid', 'column_binding'),
    ("SELECT missing_name ORDER BY +'1'", '42703', 'invalid', 'column_binding'),
    ('SELECT \'x\' COLLATE pg_temp."C"', '3F000', 'invalid', 'postgresql.3F000'),
    ("SELECT + '1e308'", '00000', 'valid', None),
    ("SELECT -'1' FROM absent", '42P01', 'invalid', 'relation_binding'),
    ("SELECT + '1' WHERE missing", '42703', 'invalid', 'postgresql.42703'),
]


def inventory(conn):
    require(conn.info.server_version == 160015, conn.info.server_version)
    conn.execute("SET default_transaction_read_only=on")
    operators = conn.execute("""
        SELECT o.oprname, t.typname, t.typcategory, t.typispreferred, o.oprresult = o.oprright
        FROM pg_catalog.pg_operator o JOIN pg_catalog.pg_type t ON t.oid=o.oprright
        WHERE o.oprkind='l' AND o.oprnamespace='pg_catalog'::regnamespace AND o.oprname IN ('+','-')
    """).fetchall()
    numeric = ("float4", "float8", "int2", "int4", "int8", "numeric")
    expected = {(sign, name, "N", name == "float8", True) for sign in "+-" for name in numeric}
    require(set(operators) == expected | {("-", "interval", "T", True, True)}, operators)
    names = conn.execute("""
        SELECT n.nspname,c.collname,c.collisdeterministic
        FROM pg_catalog.pg_collation c JOIN pg_catalog.pg_namespace n ON n.oid=c.collnamespace
        WHERE c.collname IN ('C','POSIX','default','C.utf8','en-x-icu')
        AND c.collencoding IN (-1,pg_char_to_encoding('UTF8'))
    """).fetchall()
    require(set(names) == {("pg_catalog", n, True) for n in ("C", "POSIX", "default", "C.utf8", "en-x-icu")},
            names)


def cases():
    fixture = collations()
    by_id = {r["id"]: r["sql"] for r in fixture["cases"] + fixture["snapshot_cases"] + ordering()}
    rows = [(by_id[name], state, code) for name, state, code in FIXTURES] + EXAMPLES
    require(len(rows) == len({sql for sql, _, _ in rows}) == 81 and len(GUARDS) == 11, len(rows))
    return rows


def verdict(doc):
    return doc["status"], doc.get("diagnostic", {}).get("code")


def check(sql, result, native, tier):
    checked = tier == "checked"
    require(result["profile"] == SIGNED_PROFILE and result["scalarRule"] == "contextual-literals"
            and result["externalConditions"] and result["assurance"] == ("executable" if checked else "declarative"),
            (sql, result))
    if native["status"] == "prepare_error":
        require(verdict(result) == ("rejected" if checked else "invalid", "postgresql." + native["sqlstate"])
                and result["evidence"] == "none" and "outputColumns" not in result,
                (sql, result, native))
        return
    require(native["status"] == "described" and result["catalogUnchanged"]
            and result["status"] == ("checked" if checked else "valid")
            and result["evidence"] == ("checker-acceptance" if checked else "declarative-derivation")
            and result["inferredParameterTypes"] == native["parameters"] == [],
            (sql, result, native))
    columns = result["outputColumns"]
    require(len(columns) == len(native["columns"]) and all(
        col["name"] == name and same_type(col["type"], ty)
        for col, (name, ty) in zip(columns, native["columns"])), (sql, result, native))
    require(result["sqlOutputTypes"] == [ty for _, ty in native["columns"]]
            and result["outputCollations"] == TEXT.get(sql, [None] * len(columns)), (sql, result))


def float_boundaries():
    # The two decimal pairs straddle the midpoints to infinity and zero.
    # float8in accepts nonzero subnormals even when a real GUC would fail.
    for value, expected in (("1.7976931348623157e308", "00000"),
                            ("1.7976931348623158e308", "00000"),
                            ("1.7976931348623159e308", "22003"),
                            ("2.4703282292062327e-324", "22003"),
                            ("2.4703282292062328e-324", "00000"),
                            ("-5e-324", "00000"), ("0e-324", "00000")):
        yield f"SELECT + '{value}' AS x", expected
    # Target analysis precedes WHERE. An output alias is invisible there.
    yield "SELECT +'1e309' WHERE missing", "22003"
    yield "SELECT +'2' AS missing WHERE missing", "42703"


def verify(conn, binary, schema):
    inventory(conn)
    cache, counts = {}, Counter()
    def forms(sql, expected):
        original, canonical = typed(binary, sql)
        rendered, again = typed(binary, canonical)
        require(original == rendered and canonical == again, ("render drift", sql, canonical))
        native = observe(conn, sql, cache)
        require(native == observe(conn, canonical, cache)
                and native["status"] == ("described" if expected == "00000" else "prepare_error")
                and native.get("sqlstate", "00000") == expected, (sql, native, expected))
        return original, canonical, native

    boolean_inputs = {sql for sql, _, _ in cases() if "COLLATE " in sql and
                      (" AND " in sql or " OR " in sql)}
    require(len(boolean_inputs) == 5, boolean_inputs)
    for sql, expected, code in cases():
        original, canonical, native = forms(sql, expected)
        for text in (sql, canonical):
            require(direct(binary, "contract", text) == original, ("public contract", text))
            check(sql, original, native, "contract")
            check(sql, direct(binary, "checked", text), native, "checked")
            explicit, _ = typed(binary, text, schema)
            if sql in boolean_inputs and expected in ("00000", "22P02") and "postgres.pg_catalog" not in sql:
                # The Boolean rule handles these literal inputs directly,
                # with the same certificate under an explicit table snapshot.
                for doc, valid, invalid in [(explicit, "valid", "invalid"),
                                            (assurance(binary, text, "checked", schema), "checked", "rejected")]:
                    require(doc["profile"] == "sqlean-basic-select-v0.37" and "scalarRule" not in doc, doc)
                    if expected == "00000":
                        name, ty = native["columns"][0]
                        require(len(native["columns"]) == 1 and same_type("bool", ty), native)
                        require(doc["status"] == valid and doc["catalogUnchanged"] and
                                doc["outputColumns"] == [dict(name=name, type="bool", nullable=False)] and
                                doc["outputCollations"] == [None], doc)
                        require(doc["evidence"] == ("checker-acceptance" if valid == "checked" else
                                                     "declarative-derivation"), doc)
                    else:
                        require(verdict(doc) == (invalid, "postgresql." + native["sqlstate"])
                                and doc["evidence"] == "none" and "outputColumns" not in doc, doc)
                continue
            if sql in boolean_inputs:
                # Unknown Boolean input is resolved. Qualified collations
                # still require the caller's schema or database identity.
                code = "collation_database" if "postgres.pg_catalog" in sql else "collation_environment"
            compare_call(explicit, native)
            proof = explicit["standaloneCalls"]
            require(proof["priorDiagnostic"]["code"] == code and proof["rule"] == "contextual-literals"
                    and "scalarRule" not in explicit, (text, explicit))
        counts[expected] += 1
    boundaries = [(sql, state, "valid" if state == "00000" else "invalid",
                   None if state == "00000" else "postgresql." + state)
                  for sql, state in float_boundaries()]
    extended = {GUARDS[i][0] for i in (7, 8, 10)} | {row[0] for row in boundaries}
    for sql, expected, status, code in GUARDS + boundaries:
        original, canonical, native = forms(sql, expected)
        extension = sql in extended
        require(verdict(original) == (status, code) and ("scalarRule" in original) == extension, (sql, original))
        for text in (sql, canonical):
            require(direct(binary, "contract", text) == original, (text, original))
            if extension:
                check(sql, original, native, "contract")
                check(sql, direct(binary, "checked", text), native, "checked")
                for tier in ("contract", "checked"):
                    supplied = assurance(binary, text, tier, schema)
                    require(supplied["status"] == (status if tier == "contract" else
                            "checked" if status == "valid" else "rejected") and
                            supplied["externalConditions"] and "standaloneCalls" in supplied and
                            supplied.get("outputColumns") == original.get("outputColumns") and
                            supplied.get("diagnostic", {}).get("code") == code, (text, supplied))
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin.resolve()) as conn:
        schema = Path(tmp) / "empty.json"
        schema.write_text('{"tables":[]}')
        counts = verify(conn, args.binary, schema)
    print(f"Contextual literal Parse/Describe: {dict(counts)}, both spellings, {len(GUARDS)} guards, "
          f"{len(list(float_boundaries()))} additional numeric boundaries")


if __name__ == "__main__":
    main()
