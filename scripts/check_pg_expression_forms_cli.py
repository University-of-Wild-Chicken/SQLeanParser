#!/usr/bin/env python3
"""Compare typed SQL predicate/operator forms with PostgreSQL 16 parse analysis and evaluation."""
import argparse
import json
from pathlib import Path
import subprocess

from check_advanced_cli import question_parameters
from check_postgresql_cli import ROOT, connection, run, sql_literal


# expression, default label, contract type, PostgreSQL descriptor, nullable, text value
VALID = [
    ("position(B'' IN B'')", "position", "int32", "integer", False, "0"),
    ("position('bc' IN 'abc')", "position", "int32", "integer", False, "2"),
    ("overlay('foo' placing 'bar' from 2 for 1)", "overlay", "text", "text", False, "fbaro"),
    ("overlay(B'10' placing B'11' from 1)", "overlay", "bit", '"bit"', False, "11"),
    ("normalize('x', nfkd)", "normalize", "text", "text", False, "x"),
    ("collation for (null::text)", "pg_collation_for", "text", "text", True, '"default"'),
    ("collation for ('x')", "pg_collation_for", "text", "text", True, None),
    ("concat(VARIADIC ARRAY[2,3])", "concat", "text", "text", False, "23"),
    ("concat(VARIADIC NULL::int[])", "concat", "text", "text", True, None),
    ("pg_catalog.concat_ws('|', VARIADIC ARRAY['x',NULL,'z'])", "concat_ws", "text", "text", False, "x|z"),
    ("concat_ws(',', VARIADIC NULL::text[])", "concat_ws", "text", "text", True, None),
    ("format('%2$s-%1$s', VARIADIC ARRAY[1,2])", "format", "text", "text", False, "2-1"),
    ("format('hello', VARIADIC NULL::int[])", "format", "text", "text", False, "hello"),
    ("format(VARIADIC 'hello')", "format", "text", "text", False, "hello"),
    ("num_nonnulls(VARIADIC '{1,NULL,2}'::int[])", "num_nonnulls", "int32", "integer", False, "2"),
    ("num_nulls(VARIADIC NULL::text[])", "num_nulls", "int32", "integer", True, None),
    ("json_build_array(VARIADIC NULL::int[])", "json_build_array", "json", "json", True, None),
    ("jsonb_build_array(VARIADIC '{{1,2},{3,4}}'::int[][])", "jsonb_build_array", "jsonb", "jsonb", False, "[1, 2, 3, 4]"),
    ("json_build_object(VARIADIC ARRAY[]::int[])", "json_build_object", "json", "json", False, "{}"),
    ("jsonb_build_object(VARIADIC ARRAY['x','y'])", "jsonb_build_object", "jsonb", "jsonb", False, '{"x": "y"}'),
    ("CHAR 'abc' = CHAR 'abc  '", "?column?", "bool", "boolean", False, "t"),
    ("BIT '101' = B'101'", "?column?", "bool", "boolean", False, "t"),
    ("TRUE IS NOT FALSE", "?column?", "bool", "boolean", False, "t"),
    ("TRUE IS TRUE IS FALSE", "?column?", "bool", "boolean", False, "f"),
    ("1 at", "at", "int32", "integer", False, "1"),
    ("NULL IS UNKNOWN", "?column?", "bool", "boolean", False, "t"),
    ("NULL IS NOT UNKNOWN", "?column?", "bool", "boolean", False, "f"),
    ("NULL IS NOT TRUE", "?column?", "bool", "boolean", False, "t"),
    ("'  Ye ' IS TRUE", "?column?", "bool", "boolean", False, "t"),
    ("'of' IS FALSE", "?column?", "bool", "boolean", False, "t"),
    ("'x_y' LIKE 'x!_y' ESCAPE '!'", "?column?", "bool", "boolean", False, "t"),
    ("'Xy' NOT ILIKE 'x_%' ESCAPE ''", "?column?", "bool", "boolean", False, "f"),
    ("'x'::bytea LIKE 'x'::bytea ESCAPE '#'::bytea", "?column?", "bool", "boolean", False, "t"),
    ("CAST(NULL AS VARCHAR(4)) NOT LIKE '' ESCAPE '#'", "?column?", "bool", "boolean", True, None),
    ("'a_z' SIMILAR TO '(a|b)!_z' ESCAPE '!'", "?column?", "bool", "boolean", False, "t"),
    ("'abc' NOT SIMILAR TO 'ab|abc'", "?column?", "bool", "boolean", False, "f"),
    ("TIMESTAMP '2001-03-04 05:00' AT TIME ZONE 'UTC'", "timezone", "timestamp with time zone", "timestamp with time zone", False, "2001-03-04 05:00:00+00"),
    ("TIMESTAMPTZ '2001-03-04 05:00+00' AT TIME ZONE INTERVAL '2 hours'", "timezone", "timestamp", "timestamp without time zone", False, "2001-03-04 07:00:00"),
    ("CAST(NULL AS TIMETZ) AT TIME ZONE INTERVAL '02:00'", "timezone", "time with time zone", "time with time zone", True, None),
    ("2 ^ 3 ^ 2", "?column?", "double precision", "double precision", False, "64"),
    ("-2 ^ 2", "?column?", "double precision", "double precision", False, "4"),
    ("2 * 2 ^ 3", "?column?", "double precision", "double precision", False, "16"),
    ("CAST(2 AS NUMERIC(4,1)) ^ 3::numeric", "?column?", "numeric", "numeric", False, "8.0000000000000000"),
    ("~ 2", "?column?", "int32", "integer", False, "-3"),
    ("~ 3::bigint", "?column?", "bigint", "bigint", False, "-4"),
    ("~ CAST(3 AS BIT(4))", "?column?", "bit", '"bit"', False, "1100"),
    ("@ -5::smallint", "?column?", "smallint", "smallint", False, "5"),
    ("|/ 9", "?column?", "double precision", "double precision", False, "3"),
    ("||/ 1", "?column?", "double precision", "double precision", False, "1"),
    ("(DATE '2020-01-01', DATE '2020-01-03') OVERLAPS (DATE '2020-01-02', INTERVAL '1 day')",
     "overlaps", "bool", "boolean", False, "t"),
    ("ROW(TIME '08:00', INTERVAL '1 hour') OVERLAPS ROW(TIME '09:00', TIME '10:00')",
     "overlaps", "bool", "boolean", False, "f"),
    ("(TIMESTAMP '2000-01-01', NULL::timestamp) OVERLAPS (TIMESTAMP '2000-01-01', TIMESTAMP '2000-02-01')",
     "overlaps", "bool", "boolean", True, None),
]
# Errors during PREPARE. Each refutation is bound to the typed children of the source.
INVALID = [
    ("B' 0'", "22P02"), ("X'0 '", "22P02"), ("X'fg'", "22P02"),
    ("concat('|',VARIADIC ARRAY[1])", "42883"), ("concat(VARIADIC NULL)", "42804"),
    ("concat_ws(1,VARIADIC 3)", "42883"), ("concat_ws(',',VARIADIC 3)", "42804"),
    ("num_nulls(VARIADIC 'abc')", "42804"), ("format(VARIADIC ARRAY['abc'])", "42883"),
    ("json_build_array(1,VARIADIC ARRAY[1])", "42883"),
    ("3 IS TRUE", "42804"), ("'' IS NOT FALSE", "22P02"), ("'o' IS UNKNOWN", "22P02"),
    ("'true'::text IS TRUE", "42804"), ("1 NOT LIKE 'x' ESCAPE '!'", "42883"),
    ("'abc' ILIKE 'x' ESCAPE 1", "42883"), ("'x'::bytea ILIKE 'x'::bytea ESCAPE '!'::bytea", "42883"),
    ("true SIMILAR TO 'x'", "42883"), ("'x' NOT SIMILAR TO 2 ESCAPE ''", "42883"),
    ("1 AT TIME ZONE 'UTC'", "42883"), ("TIMESTAMP '2000-01-01' AT TIME ZONE true", "42883"),
    ("false ^ true", "42883"), ("~ true", "42883"), ("@ true", "42883"), ("|/ true", "42883"),
    ("||/ true", "42883"), ("(1,2) OVERLAPS (3,4)", "42883"),
]
SYNTAX = ["ROW() OVERLAPS ROW()", "(1,2,3) OVERLAPS (3,4)", "(1,2) OVERLAPS (3,4,5)"]
# These expressions analyze successfully and error only when evaluated.
RUNTIME = [
    ("format('%s', VARIADIC NULL::text[])", "22023"),
    ("json_build_object(VARIADIC ARRAY[1,2,3])", "22023"),
    ("'x' LIKE 'x' ESCAPE 'ab'", "22025"),
    ("'x' SIMILAR TO '['", "2201B"),
    ("TIMESTAMP '2000-01-01' AT TIME ZONE 'invalid zone name'", "22023"),
    ("|/ (-1)", "2201F"),
]


def cli(binary, arguments, sql, exit_code):
    result = subprocess.run([str(binary), *arguments], input=sql, text=True, capture_output=True, timeout=20)
    if result.returncode != exit_code:
        raise AssertionError((sql, arguments, result.returncode, result.stdout, result.stderr))
    return json.loads(result.stdout)


def type_matrix():
    types = ["smallint", "int", "bigint", "numeric", "real", "double precision", "boolean",
             "text", "varchar(2)", "char(2)", "name", '"char"', 'pg_catalog."char"', "pg_catalog.inet", "pg_catalog.pg_node_tree", "bytea", "bit(4)", "varbit(4)",
             "date", "time", "timetz", "timestamp", "timestamptz", "interval", "uuid", "int[]",
             "json", "jsonb", None]

    def operand(typ):
        return "NULL" if typ is None else "NULL::" + typ

    cases = []
    for typ in types:
        value = operand(typ)
        for template in ["~ {}", "@ {}", "|/ {}", "||/ {}", "{} IS TRUE", "{} NOT LIKE 'x' ESCAPE '!'",
                         "{} SIMILAR TO 'a'", "{} ^ 2", "2 ^ {}", "{} AT TIME ZONE 'UTC'", "NULL::timestamp AT TIME ZONE {}"]:
            cases.append("SELECT " + template.format(value))
        for endpoint in ["interval", "time", "date", "timestamp", "timestamptz", "timetz", None]:
            period = f"({value}, {operand(endpoint)})"
            cases.append(f"SELECT {period} OVERLAPS {period}")
    for subject in ["text", "bytea", "name", '"char"', 'pg_catalog."char"', None]:
        for pattern in ["text", "bytea", "char(2)", None]:
            for escape in ["text", "bytea", '"char"', 'pg_catalog."char"', None]:
                for operator in ["LIKE", "ILIKE"]:
                    cases.append(f"SELECT {operand(subject)} {operator} {operand(pattern)} ESCAPE {operand(escape)}")
    assert len(cases) == len(set(cases)) == 762
    return cases


def check_type_matrix(binary, psql):
    queries = type_matrix()
    observation = """
        CREATE FUNCTION pg_temp.describe_sql(sql text) RETURNS text LANGUAGE plpgsql AS $$
        DECLARE t text;
        BEGIN
          EXECUTE 'CREATE TEMP VIEW probe(r) AS ' || sql;
          SELECT atttypid::regtype::text INTO STRICT t FROM pg_attribute
            WHERE attrelid='pg_temp.probe'::regclass AND attnum=1;
          DROP VIEW probe;
          RETURN '00000|' || t;
        EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE;
        END $$;
    """
    native = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input=observation + "\n".join(
        "SELECT pg_temp.describe_sql(" + sql_literal(sql) + ");" for sql in queries)).stdout.splitlines()
    assert len(native) == len(queries)
    names = {"bool": "boolean", "int32": "integer", "timestamp": "timestamp without time zone",
             "time": "time without time zone"}
    certified = refuted = unsupported = 0
    for sql, state in zip(queries, native):
        p = subprocess.run([str(binary), "--assurance", "contract", sql],
                           text=True, capture_output=True, timeout=20)
        report = json.loads(p.stdout)
        if report["status"] == "valid":
            typ = report["outputColumns"][0]["type"]
            assert p.returncode == 0 and state == "00000|" + names.get(typ, typ), (sql, report, state)
            certified += 1
        elif report["status"] == "invalid":
            assert p.returncode == 1 and report["diagnostic"]["code"] == "postgresql." + state, (sql, report, state)
            refuted += 1
        else:
            fallback_periods = {"(NULL, NULL)", *(f"(NULL::{typ}, NULL)" for typ in
                                ("date", "time", "timestamp", "timestamptz"))}
            assert p.returncode == 3 and report["status"] == "unsupported", (sql, report)
            assert ('"char"' in sql or sql == "SELECT ~ NULL" or
                    any(sql == f"SELECT {period} OVERLAPS {period}" for period in fallback_periods)), sql
            unsupported += 1
    assert certified >= 173 and refuted >= 449, (certified, refuted, unsupported)
    return certified, refuted, unsupported


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/sqlean")
    args = parser.parse_args()
    statements = ["""
        CREATE FUNCTION pg_temp.state(sql text) RETURNS text LANGUAGE plpgsql AS $$
        BEGIN EXECUTE sql; RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $$;
        SET TIME ZONE 'UTC'; SET DateStyle TO ISO, YMD;
    """]
    expected = []

    def observe(sql, state):
        statements.append("SELECT pg_temp.state(" + sql_literal(sql) + ");")
        expected.append((sql, state))

    for category, population in (("valid", VALID), ("invalid", INVALID), ("syntax", SYNTAX), ("runtime", RUNTIME)):
        for row in population:
            sql = "SELECT " + (row if category == "syntax" else row[0])
            if category == "syntax":
                result = cli(args.binary, ["--render-assurance", "identity"], sql, 1)
                assert result["diagnostic"]["code"] == "input.parse", (sql, result)
                observe("PREPARE witness AS " + sql, "42601")
                continue
            rendered = cli(args.binary, ["--render-assurance", "postgres"], sql, 0)["sql"]
            for spelling in (sql, rendered):
                report = cli(args.binary, ["--assurance", "contract"], spelling, int(category == "invalid"))
                if category == "invalid":
                    assert report["status"] == "invalid" and report["diagnostic"]["code"] == "postgresql." + row[1], (spelling, report)
                    observe("PREPARE witness AS " + spelling, row[1])
                    continue
                assert report["status"] == "valid" and report["evidence"] == "declarative-derivation", (spelling, report)
                observe("PREPARE witness AS " + spelling, "00000")
                if category == "runtime":
                    observe("EXECUTE witness", row[1])
                else:
                    _, label, typ, display, nullable, value = row
                    assert report["outputColumns"] == [dict(name=label, type=typ, nullable=nullable)], (spelling, report)
                    statements.extend(["EXECUTE witness", "\\gdesc", "EXECUTE witness;"])
                    expected.extend([(spelling, label + "|" + display), (spelling, "<NULL>" if value is None else value)])
                statements.append("DEALLOCATE witness;")
    bindings = [
        ("SELECT ? AT TIME ZONE ?", "timestamp,text", ["2001-03-04 05:00", "UTC"],
         [1, 2], "timezone", "timestamp with time zone", "timestamp with time zone", "2001-03-04 05:00:00+00"),
        ("SELECT $2 NOT ILIKE $1 ESCAPE $3", "text,text,text", ["a!_", "A_", "!"],
         [2, 1, 3], "?column?", "bool", "boolean", "f"),
        ("SELECT ($2, $4) OVERLAPS ($1, $3)", "date,date,date,date",
         ["2020-01-04", "2020-01-02", "2020-01-06", "2020-01-05"],
         [2, 4, 1, 3], "overlaps", "bool", "boolean", "t"),
    ]
    for sql, declarations, values, order, label, typ, display, value in bindings:
        rendered = cli(args.binary, ["--render-assurance", "postgres"], sql, 0)
        assert [slot["target"] for slot in rendered["parameterMap"]] == order, (sql, rendered)
        for source in (sql, rendered["sql"]):
            report = cli(args.binary, ["--assurance", "contract", "--param-types", declarations], source, 0)
            assert report["outputColumns"] == [dict(name=label, type=typ, nullable=False)], (source, report)
            observe("PREPARE bound (" + declarations + ") AS " + question_parameters(source), "00000")
            execute = "EXECUTE bound (" + ", ".join(map(sql_literal, values)) + ")"
            statements.extend([execute, "\\gdesc", execute + ";", "DEALLOCATE bound;"])
            expected.extend([(source, label + "|" + display), (source, value)])
    with connection(args) as psql:
        version = run([*psql, "-XAtc", "SHOW server_version_num"]).stdout.strip()
        assert version.startswith("16"), version
        certified, refuted, unsupported = check_type_matrix(args.binary, psql)
        actual = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1", "-P", "null=<NULL>"],
                     input="\n".join(statements)).stdout.splitlines()
    assert len(actual) == len(expected), (len(actual), len(expected))
    for (sql, wanted), observed in zip(expected, actual):
        assert wanted == observed, (sql, wanted, observed)
    print(f"PASS PostgreSQL {version}: {len(VALID)} valid descriptors/results, {len(INVALID)} typed "
          f"refutations, {len(SYNTAX)} grammar-action rejections, {len(RUNTIME)} execution errors; "
          f"{len(bindings)} bound-parameter cases, {len(actual)} original/canonical native observations. In 762 stock-type combinations, "
          f"{certified} result types and {refuted} refutations matched, {unsupported} unsupported.")


if __name__ == "__main__":
    main()
