#!/usr/bin/env python3
"""Check exact scalar validity and real parameter execution for type coverage.

Native observations cover 50 synthetic statements, not downloaded application
SQL. External statements receive structural rendering checks, with their
provenance separately reproduced by extract_extended_type_corpus.py.
"""
import argparse
import json
import subprocess

from check_advanced_cli import literal, question_parameters
from check_assurance_cli import PROFILES, assert_report
from check_pagination_cli import EXE, ROOT, replay
from check_postgresql_cli import connection, copy_result, marker, parse_results, run, sql_literal

FIXTURES = ROOT / "fixtures/extended_types"


def load_cases():
    synthetic = json.loads((FIXTURES / "synthetic.json").read_text())
    concrete = [json.loads(line) for line in (FIXTURES / "concrete.jsonl").read_text().splitlines()]
    for cases in (synthetic, concrete):
        assert len(cases) == len({case["id"] for case in cases}) == len({case["sql"] for case in cases}) == 50
    return synthetic, concrete


def assurance(case):
    args = ["--assurance", "contract"]
    if case["parameter_types"]:
        args += ["--param-types", case["parameter_types"]]
    args += [case["sql"]]
    return assert_report(args, "valid", "contract", (("v", case["contract_type"], case["nullable"]),))


def capture(sql, types, values):
    # Native PREPARE declarations use SQL types; ? is our metadata nullability
    # suffix and has no role in PostgreSQL's type declaration syntax.
    declarations = types.replace("?", "")
    declaration = f" ({declarations})" if declarations else ""
    source = question_parameters(sql).strip().removesuffix(";")
    observed = f"SELECT v::text, pg_typeof(v)::text FROM ({source}) AS observed"
    execute = "EXECUTE exact_type_parameters"
    if values:
        execute += " (" + ", ".join(map(literal, values)) + ")"
    body = "BEGIN RETURN QUERY EXECUTE " + sql_literal(execute) + "; END;"
    return [
        f"PREPARE exact_type_parameters{declaration} AS {observed};",
        "CREATE OR REPLACE FUNCTION pg_temp.exact_type_rows() RETURNS TABLE (value TEXT, type TEXT) "
        "LANGUAGE plpgsql VOLATILE AS " + sql_literal(body) + ";",
        copy_result("SELECT * FROM pg_temp.exact_type_rows()"),
    ]


def database_script(cases, rendered):
    assert len(cases) == len(rendered), "missing rendered type case"
    commands = ["\\encoding UTF8", "BEGIN;", "SET LOCAL statement_timeout = '5s';",
                "SET LOCAL standard_conforming_strings = on;", "SET LOCAL timezone = 'UTC';",
                "SET LOCAL datestyle = 'ISO, YMD';", "SET LOCAL intervalstyle = 'postgres';",
                "SET LOCAL bytea_output = 'hex';", "SET LOCAL extra_float_digits = 3;"]
    expected = {}
    for index, (case, canonical) in enumerate(zip(cases, rendered), 1):
        for form, sql in (("source", case["sql"]), ("postgres", canonical)):
            parts = capture(sql, case["parameter_types"], case["parameter_values"])
            key = marker("exact_types", index, True, form)
            commands += parts[:-1] + ["\\echo " + key, parts[-1], "DEALLOCATE exact_type_parameters;"]
            expected[key] = (2, [[case["expected_value"], case["postgres_type"]]])
    commands.append("ROLLBACK;")
    return "\n".join(commands), expected


def boundaries():
    invalid = [
        "SELECT JSON '{}' = JSON '{}'",
        "SELECT DISTINCT JSON '{}'",
        "SELECT JSON '{}' AS v ORDER BY v",
        "SELECT JSON '{}' AS v ORDER BY 1",
        "SELECT JSON '{}' IN (JSON '{}')",
        "SELECT JSON '{}' BETWEEN JSON '{}' AND JSON '{}'",
    ]
    for sql in invalid:
        assert_report(["--assurance", "contract", sql], "invalid", "contract")
        assert_report(["--assurance", "checked", sql], "rejected", "checked")
    # Equality/group/set paths in the expanded tier must not inherit TEXT's
    # comparison support merely because JSON's payload looks textual.
    extra = [
        "SELECT COUNT(*) FROM (SELECT JSON '{}' AS v) AS q GROUP BY v",
        "SELECT JSON '{}' UNION SELECT JSON '{}'",
        "SELECT JSON '{}' INTERSECT ALL SELECT JSON '{}'",
        "SELECT JSON '{}' EXCEPT ALL SELECT JSON '{}'",
        "SELECT JSON '{}' AS v UNION ALL SELECT JSON '{}' ORDER BY 1",
        "SELECT * FROM (SELECT JSON '{}' AS v) AS a JOIN (SELECT JSON '{}' AS v) AS b USING(v)",
    ]
    for sql in extra:
        profile = "sqlean-pg16-query-scopes-v0.1" if sql == extra[0] else None
        answer = assert_report(["--assurance", "checked", sql], "rejected", "checked", profile=profile)
        if profile:
            assert answer["diagnostic"]["code"] == "postgresql.42883", answer
    for sql in [
        "SELECT JSONB '{}' = JSONB '{}'",
        "SELECT DISTINCT JSONB '{}' AS v ORDER BY 1",
        "SELECT JSON '{}' UNION ALL SELECT JSON '{}'",
    ]:
        assert_report(["--assurance", "checked", sql], "checked", "checked")
    return len(invalid) * 2 + len(extra) + 3


def prepare_inputs(psql, cases):
    """Observe input functions that PostgreSQL invokes while analyzing PREPARE."""
    commands = ["""BEGIN;
    SET LOCAL statement_timeout = '5s';
    SET LOCAL datestyle = 'ISO, MDY';
    SET LOCAL standard_conforming_strings = on;
    CREATE FUNCTION pg_temp.analyze_literal(q text) RETURNS text LANGUAGE plpgsql AS $$
    BEGIN
        EXECUTE 'PREPARE literal_probe AS ' || q;
        DEALLOCATE literal_probe;
        RETURN '00000';
    EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE;
    END $$;"""]
    commands.extend("SELECT pg_temp.analyze_literal(" + sql_literal(q) + ");" for q, _ in cases)
    commands.append("ROLLBACK;")
    lines = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="\n".join(commands), timeout=60).stdout.splitlines()
    assert len(lines) == len(cases)
    for (sql, expected), actual in zip(cases, lines, strict=True):
        assert actual == expected, (sql, expected, actual)


def literal_inputs(psql):
    # A third field pins the executable checker's profile for both spellings.
    cases = [
        ("SELECT DATE '2000-02-29' = '2000-02-29'", "00000"),
        ("SELECT '2026-02-30' < DATE '2026-01-01'", "22008", "contract"),
        ("SELECT B'0101' & '1111'", "00000"),
        ("SELECT (B'0101' & '1111') <> '0000'", "00000"),
        ("SELECT B'0101' = '0012'", "22P02", "contract"),
        ("SELECT * FROM (VALUES (point '1,2'), (NULL), ('1234,5678')) pts(pt)", "00000"),
        ("SELECT * FROM (VALUES (tid '(1,2)'), ('(42,5)')) ts(id)", "00000"),
        ("SELECT 1 IS DISTINCT FROM 'abc'", "22P02"),
        ("SELECT 1 IS NOT DISTINCT FROM '2'", "00000"),
        ("SELECT CASE 1 WHEN 'x' THEN 1 END", "22P02"),
        ("SELECT 1 = ANY ('{1,2}')", "00000"),
        ("SELECT 1 = ALL ('{1,invalid}')", "22P02"),
        ("SELECT ARRAY['invalid']::integer[]", "22P02"),
        ("SELECT COALESCE(1, '2')", "00000"),
        ("SELECT CASE WHEN 'on' THEN 1 ELSE '5' END", "00000"),
        ("SELECT 'missing'::text::regclass = 'missing'::text::pg_catalog.regclass", "00000"),
        ("SELECT 'x'::integer", "22P02"),
        ("SELECT 'x'::text::integer", "00000"),
        # LEFT's exact signature exposes the literal failure at PREPARE.
        # Casting from text delays conversion and keeps the expanded check.
        ("SELECT left(NULL,CAST('bad' AS INTEGER))", "22P02", "contract"),
        ("SELECT left(NULL,CAST('bad'::text AS INTEGER))", "00000", "checked"),
        ("SELECT false AND ('x'::int = 0)", "22P02"),
        ("SELECT 0 WHERE 'x'::int = 0", "22P02"),
        ("SELECT '  +32_767 '::smallint", "00000"),
        ("SELECT '-32_769'::smallint", "22003"),
        ("SELECT '0x_7fff_ffff'::integer", "00000"),
        ("SELECT '0b_102'::int", "22P02"),
        ("SELECT '-0x8000_0000'::int", "00000"),
        ("SELECT '0o20000000000'::int", "22003"),
        ("SELECT '-9223372036854775808'::bigint", "00000"),
        ("SELECT '9223372036854775808'::bigint", "22003"),
        ("SELECT '1__1'::int", "22P02"),
        ("SELECT 'yes'::boolean", "00000"),
        ("SELECT 'o'::boolean", "22P02"),
        ("SELECT 'not-a-uuid'::uuid", "22P02"),
        ("SELECT '{1234-5678-0000-0000-0000-0000-0000-0000}'::uuid", "00000"),
        ("SELECT '1.25e-2'::numeric", "00000"),
        ("SELECT '1.x'::numeric", "22P02"),
        ("SELECT 'NaN x'::real", "22P02"),
        ("SELECT '1e200'::real", "22003"),
        ("SELECT '10e-400'::float8", "22003"),
        ("SELECT '1.1754944e-38'::real", "00000"),
        ("SELECT 'Infinity'::float8", "00000"),
        ("SELECT '2026-02-30'::date", "22008", "contract"),
        ("SELECT DATE '2000-02-29'", "00000"),
        ("SELECT DATE 'January 8, 1999'", "00000"),
        ("SELECT DATE '18/1/1999'", "22008", "contract"),
        ("SELECT DATE '4714-11-23 BC'", "22008", "contract"),
        ("SELECT DATE '4714-11-24 BC'", "00000"),
        ("SELECT TIMESTAMP '1900-02-29 12:00'", "22008", "contract"),
        ("SELECT TIMESTAMPTZ '2026-01-01 UTC'", "00000"),
        ("SELECT TIMESTAMP '2026-01-01 GMT'", "00000"),
        ("SELECT TIMESTAMPTZ '2026-02-30 UTC'", "22008", "contract"),
        ("SELECT BIT '101' = B'101'", "00000"),
        ("SELECT BIT '102'", "22P02"),
        ("SELECT TIMESTAMPTZ '2024-02-29 12:00:01.23-06:00'", "00000"),
        ("SELECT TIMESTAMPTZ '20011227T040506.789+08'", "00000"),
        ("SELECT TIMESTAMP '2001-12-27 25:01'", "22008", "contract"),
        ("SELECT TIME '05:00+99'", "22009", "contract"),
        ("SELECT 'not a time'::time", "22007", "contract"),
        ("SELECT INTERVAL '2147483648 days'", "22015", "contract"),
        ("SELECT INTERVAL '2 days 01:02:03.5'", "00000"),
        ("SELECT INTERVAL '1 2' DAY TO HOUR", "00000"),
        ("SELECT INTERVAL '1 2' DAY TO MINUTE", "22007", "contract"),
        ("SELECT 'not JSON'::json", "22P02"),
        ("""SELECT '{"k":[null,true,false,-12.0e3]}'::jsonb""", "00000"),
        ("""SELECT '{"k":[1,]}'::jsonb""", "22P02"),
        (r"""SELECT '"\u0000"'::json""", "00000"),
        (r"""SELECT '"\u0000"'::jsonb""", "22P05"),
        (r"""SELECT '"\uD834\uDD1E"'::jsonb""", "00000"),
        (r"""SELECT '"\uD834"'::jsonb""", "22P02"),
        (r"SELECT '\x123'::bytea", "22023"),
        (r"SELECT '\xAB cd'::bytea", "00000"),
        ("SELECT '{1,null,-3}'::int[]", "00000"),
        ("SELECT '[0:1][1:2]={{1,2},{3,4}}'::int[]", "00000"),
        ("SELECT '{{1},{2,3}}'::integer[]", "22P02"),
        ("SELECT '{1,not_int,3}'::integer[]", "22P02"),
        ("SELECT '{2024-02-29,2024-02-30}'::date[]", "22008"),
    ]
    spellings = []
    for source, state, *delegation in cases:
        canonical = replay("postgres", source)["sql"]
        for sql in (source, canonical):
            spellings.append((sql, state))
            doc = assert_report(["--assurance", "contract", sql], "valid" if state == "00000" else "invalid", "contract")
            if state != "00000":
                assert doc["diagnostic"]["code"] == "postgresql." + state, (sql, doc)
                profile = PROFILES[delegation[0] if delegation else "checked"]
                checked = assert_report(["--assurance", "checked", sql], "rejected", "checked", profile=profile)
                if delegation:
                    assert checked["diagnostic"]["code"] == "postgresql." + state, (sql, checked)
            elif delegation:
                checked = assert_report(["--assurance", "checked", sql], "checked", "checked",
                                        profile=PROFILES[delegation[0]])
                assert checked["outputColumns"] == doc["outputColumns"], (sql, checked, doc)
    prepare_inputs(psql, spellings)
    return len(spellings)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--local-bin")
    group.add_argument("--dsn")
    parser.add_argument("--psql")
    args = parser.parse_args()
    synthetic, concrete = load_cases()
    rendered = []
    for case in synthetic:
        assurance(case)
        replay("identity", case["sql"])
        rendered.append(replay("postgres", case["sql"])["sql"])
    for case in concrete:
        for mode in ("identity", "postgres"):
            replay(mode, case["sql"])
    count = boundaries()
    script, expected = database_script(synthetic, rendered)
    with connection(args) as psql:
        conversions = literal_inputs(psql)
        result = run([*psql, "-X", "-q", "-v", "ON_ERROR_STOP=1"], input=script, timeout=120)
        actual = parse_results(result.stdout)
        assert actual.keys() == expected.keys(), actual.keys() ^ expected.keys()
        for key, wanted in expected.items():
            assert actual[key] == wanted, (key, actual[key], wanted)
        version = run([*psql, "-X", "-At", "-c", "SHOW server_version;"]).stdout.strip()
    print(f"PASS: {conversions} source/canonical literal input comparisons at PREPARE")
    print("PASS: 50 synthetic exact-type certificates; 50 unchanged concrete statements; "
          "identity/PostgreSQL roundtrip and canonical checks")
    print(f"PASS: {count} comparison boundaries; PostgreSQL {version}: "
          f"{len(expected)} PREPARE/EXECUTE value and native-type observations")
    print("Scope: native values/types of the synthetic cases; no application-schema "
          "or universal database-semantic equivalence claim.")


if __name__ == "__main__":
    main()
