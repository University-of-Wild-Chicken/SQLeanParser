#!/usr/bin/env python3
"""Full certificates and native observations for scalar/conditional increments."""
import argparse
import json

from check_assurance_cli import assert_report
from check_extended_types_cli import assurance, database_script
from check_pagination_cli import ROOT, replay
from check_postgresql_cli import connection, parse_results, run, sql_literal

FACTORS = ("functions", "conditional")


def load_cases(factor):
    path = ROOT / "fixtures" / factor
    synthetic = json.loads((path / "synthetic.json").read_text())
    concrete = [json.loads(line) for line in (path / "concrete.jsonl").read_text().splitlines()]
    for population in (synthetic, concrete):
        assert len(population) == 50
        assert len({case["id"] for case in population}) == 50
        assert len({case["sql"] for case in population}) == 50
    return synthetic, concrete


def boundaries():
    # Unknown function environments are unsupported, never certified by guessing.
    for sql in ("SELECT application_function(1)", "SELECT private.abs(1)"):
        assert_report(["--assurance", "contract", sql], "unsupported", "contract")
    invalid = [
        "SELECT lower(1)", "SELECT abs(true)", "SELECT substr('a')",
        "SELECT CASE WHEN 1 THEN 2 ELSE 3 END",
        "SELECT CASE WHEN true THEN 1 ELSE DATE '2024-01-01' END",
        "SELECT COALESCE(1, DATE '2024-01-01')",
        "SELECT GREATEST(JSON '{}', JSON '{}')",
        "SELECT NULLIF(JSON '{}', JSON '{}')",
    ]
    for sql in invalid:
        assert_report(["--assurance", "contract", sql], "invalid", "contract")
    return len(invalid) + 2


def catalog_script():
    """Independently compare the Lean-linked finite table to PostgreSQL pg_proc."""
    signatures = json.loads((ROOT / "fixtures/functions/signatures.json").read_text())
    assert len(signatures) == 96
    assert len({(c["name"], tuple(c["inputs"])) for c in signatures}) == len(signatures)
    statements = []
    for index, case in enumerate(signatures):
        defaults = case.get("defaulted_inputs", [])
        arguments = "ARRAY[" + ",".join(sql_literal(t) + "::regtype::oid"
                                       for t in case["inputs"] + defaults) + "]::oid[]"
        statements.append(
            f"SELECT {index}, EXISTS(SELECT FROM pg_catalog.pg_proc "
            "WHERE pronamespace='pg_catalog'::regnamespace "
            f"AND proname={sql_literal(case['name'])} "
            f"AND ARRAY(SELECT unnest(proargtypes::oid[]))={arguments} "
            f"AND pronargdefaults >= {len(defaults)} "
            f"AND prorettype={sql_literal(case['output'])}::regtype::oid "
            "AND (proisstrict OR pronargs=0));")
    return "\n".join(statements), [f"{i}|t" for i in range(len(signatures))]


def array_and_default_calls(psql):
    # The first two native signatures are polymorphic. The final pair invokes
    # one physical four-argument pg_proc row, with and without its default.
    facts = run(psql, input="""SELECT json_build_array(oid::int,proname,oidvectortypes(proargtypes),
      prorettype::regtype::text,proisstrict,pronargdefaults) FROM pg_proc
      WHERE oid IN (378,2176,3305) ORDER BY oid;""").stdout.splitlines()
    assert list(map(json.loads, facts)) == [
        [378, "array_append", "anycompatiblearray, anycompatible", "anycompatiblearray", False, 0],
        [2176, "array_length", "anyarray, integer", "integer", True, 0],
        [3305, "jsonb_set", "jsonb, text[], jsonb, boolean", "jsonb", True, 1],
    ]
    inputs = "CAST('{}' AS JSONB), CAST('{x}' AS TEXT[]), CAST('1' AS JSONB)"
    cases = [
        ("array_append(CAST(NULL AS TEXT[]), CAST(NULL AS TEXT))", 378, "text[]", False, "default", "{NULL}"),
        ("array_length(CAST('{}' AS TEXT[]), 1)", 2176, "int32", True, None, None),
        (f"jsonb_set({inputs})", 3305, "jsonb", False, None, '{"x": 1}'),
        (f"jsonb_set({inputs}, FALSE)", 3305, "jsonb", False, None, "{}"),
    ]
    for call, oid, base, nullable, collation, expected in cases:
        sql = "SELECT " + call + " AS v"
        for variant in (sql, replay("postgres", sql)["sql"]):
            result = assert_report(["--assurance","contract"], "valid", "contract",
                                   (("v",base,nullable),), stdin=variant)
            assert result["outputCollations"] == [collation], (variant, result)
            probe = "CREATE TEMP VIEW array_default_probe AS " + variant.rstrip(";") + ";"
            probe += """SELECT json_build_array(substring(ev_action::text FROM ':funcid ([0-9]+)')::int,
              (SELECT v::text FROM array_default_probe)) FROM pg_rewrite
              WHERE ev_class='pg_temp.array_default_probe'::regclass AND rulename='_RETURN';"""
            assert json.loads(run(psql, input=probe).stdout) == [oid, expected], variant


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--local-bin")
    target.add_argument("--dsn")
    parser.add_argument("--psql")
    args = parser.parse_args()
    synthetic, rendered = [], []
    for factor in FACTORS:
        cases, concrete = load_cases(factor)
        for case in cases:
            assurance(case)
            replay("identity", case["sql"])
            rendered.append(replay("postgres", case["sql"])["sql"])
        for case in concrete:
            for mode in ("identity", "postgres"):
                replay(mode, case["sql"])
        synthetic.extend(cases)
    count = boundaries()
    script, expected = database_script(synthetic, rendered)
    with connection(args) as psql:
        result = run([*psql, "-X", "-q", "-v", "ON_ERROR_STOP=1"], input=script, timeout=120)
        actual = parse_results(result.stdout)
        assert actual.keys() == expected.keys(), actual.keys() ^ expected.keys()
        for key, wanted in expected.items():
            assert actual[key] == wanted, (key, actual[key], wanted)
        catalog_sql, catalog_expected = catalog_script()
        catalog = run([*psql, "-X", "-qAt", "-v", "ON_ERROR_STOP=1"], input=catalog_sql)
        assert catalog.stdout.splitlines() == catalog_expected, catalog.stdout
        array_and_default_calls([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"])
        version = run([*psql, "-X", "-At", "-c", "SHOW server_version;"]).stdout.strip()
    print("PASS: 50 synthetic full SELECT certificates plus 50 unchanged source renderings per factor")
    print(f"PASS: {count} validity boundaries; PostgreSQL {version}: "
          f"{len(expected)} separately bound source/rendered value and native-type observations")
    print("PASS: 96 callable argument/return signatures and strictness rules match PostgreSQL pg_proc")
    print("PASS: 8 original/rendered array and default-argument resolutions, native OIDs and runtime values")
    print("Scope: fixed built-in function environment; downloaded source statements are never executed.")


if __name__ == "__main__":
    main()
