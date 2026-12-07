#!/usr/bin/env python3
"""Compare each certified scalar call to PostgreSQL's chosen pg_proc OID and output descriptor."""
import argparse
import json

from check_assurance_cli import assert_report
from check_pagination_cli import ROOT, replay
from check_postgresql_cli import connection, run, sql_literal
from generate_postgresql_scalar_catalog import GENERATED, REVIEWED, render, selected

SQL_TYPES = {
    "int2": "SMALLINT",
    "int4": "INTEGER",
    "int8": "BIGINT",
    "float4": "REAL",
    "float8": "DOUBLE PRECISION",
    "_text": "TEXT[]",
    "timestamptz": "TIMESTAMP(2) WITH TIME ZONE",
    "timetz": "TIME(2) WITH TIME ZONE",
    "timestamp": "TIMESTAMP(3)",
    "time": "TIME(3)",
    "numeric": "NUMERIC(12,2)",
    "interval": "INTERVAL(1)",
    "bit": "BIT(4)",
    "bpchar": "CHARACTER(4)",
}
LABELS = {
    **{
        t: t
        for t in (
            "bit",
            "bool",
            "bytea",
            "date",
            "interval",
            "json",
            "jsonb",
            "numeric",
            "name",
            "text",
            "time",
            "timestamp",
        )
    },
    "int4": "int32",
    "int8": "bigint",
    "float8": "double precision",
    "_text": "text[]",
    "timetz": "time with time zone",
    "timestamptz": "timestamp with time zone",
}


def query(fact, unknown_slots=()):
    operands = ", ".join(
        "'example'" if i in unknown_slots else f"CAST(NULL AS {SQL_TYPES.get(t, t.upper())})"
        for i, t in enumerate(fact.inputs)
    )
    return f"SELECT pg_catalog.{fact.name}({operands}) AS v"


def catalog_check(psql, facts):
    preferred = run(psql, input="SELECT typname FROM pg_type WHERE typcategory='S' AND typispreferred").stdout.strip()
    assert preferred == "text", preferred
    names = ",".join(map(sql_literal, sorted(REVIEWED)))
    sql = f"""
    SELECT json_build_array(p.oid, p.proname, ARRAY(SELECT t.typname FROM unnest(p.proargtypes)
           WITH ORDINALITY x(arg, ord) JOIN pg_type t ON t.oid=x.arg ORDER BY ord), out.typname,
           p.prokind, p.proretset, p.proargmodes, l.lanname, p.provolatile,
           p.provariadic::integer, p.pronargdefaults)
      FROM pg_catalog.pg_proc p JOIN pg_type out ON out.oid=p.prorettype
      JOIN pg_language l ON l.oid=p.prolang
      WHERE p.pronamespace='pg_catalog'::regnamespace AND p.proname IN ({names});"""
    rows = [json.loads(line) for line in run(psql, input=sql).stdout.splitlines()]
    assert not any(r[-2:] != [0, 0] for r in rows), "Overloads with omitted/expanded arguments"
    collisions = run(
        psql,
        input=f"SELECT typname FROM pg_catalog.pg_type WHERE "
        f"typnamespace='pg_catalog'::regnamespace AND typname IN ({names})",
    ).stdout
    assert not collisions, ("A type name could trigger function-style coercion", collisions)
    by_oid = {int(row[0]): row for row in rows}
    for fact in facts:
        row = by_oid[fact.oid]
        assert row[1:7] == [fact.name, list(fact.inputs), fact.output, "f", False, None], (row, fact)
        assert row[7] in ("internal", "sql") and row[8] in ("i", "s"), row
        if fact.sole_at_arity:
            competing = [r for r in rows if r[1] == fact.name and len(r[2]) == len(fact.inputs)]
            assert competing == [row], (fact, competing)


def descriptor_script(cases):
    commands, expected = ["BEGIN;"], []
    for fact, sql in cases:
        for variant in (sql, replay("postgres", sql)["sql"]):
            report = assert_report(
                ["--assurance", "contract", variant], "valid", "contract", (("v", LABELS[fact.output], True),)
            )
            expected.append((str(fact.oid), "v", fact.output, -1, report["outputCollations"][0]))
            # pg_rewrite stores ParseFuncOrColumn's chosen function OID on the root
            # target expression. The inputs here contain casts of NULL, never calls.
            commands += [
                "CREATE TEMP VIEW exact_scalar_probe AS " + variant.rstrip(";") + ";",
                """SELECT json_build_array(substring(r.ev_action::text FROM ':funcid ([0-9]+)'),
                                  a.attname, t.typname, a.atttypmod, c.collname)
                              FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid
                              JOIN pg_rewrite r ON r.ev_class=a.attrelid AND r.rulename='_RETURN'
                              LEFT JOIN pg_collation c ON c.oid=a.attcollation
                              WHERE a.attrelid='pg_temp.exact_scalar_probe'::regclass AND a.attnum=1;""",
                "DROP VIEW exact_scalar_probe;",
            ]
    commands.append("ROLLBACK;")
    return "\n".join(commands), expected


# Independent source spellings and successful native values, including strict
# regexp_substr returning NULL for two non-NULL arguments.
VALUES = [
    ("SELECT jsonb_set(CAST('{}' AS JSONB), CAST(NULL AS TEXT[]), CAST('1' AS JSONB)) AS v", "jsonb", None, None),
    ("SELECT gcd(42, 30) AS v", "int32", "6", None),
    ("SELECT regexp_substr(CAST('abc' AS TEXT), CAST('z' AS TEXT)) AS v", "text", None, "default"),
    ("SELECT reverse(CAST('ab' AS TEXT) COLLATE \"C\") AS v", "text", "ba", "C"),
    (
        "SELECT current_setting(CAST('server_version_num' AS TEXT)) AS v",
        "text",
        "server_version_num",
        "default",
    ),
    ("SELECT current_setting(CAST('sqlean.probe_missing' AS TEXT), TRUE) AS v", "text", None, "default"),
    ("SELECT version() AS v", "text", "version", "default"),
    ("SELECT quote_nullable(CAST(NULL AS TEXT)) AS v", "text", "NULL", "default"),
    ("SELECT current_setting('server_version_num') AS v", "text", "server_version_num", "default"),
    ("SELECT reverse(NULL) AS v", "text", None, "default"),
    ("SELECT trim_scale(CAST(1 AS NUMERIC(8,3))) AS v", "numeric", "1", None),
]

# Native's own SQLSTATE distinguishes a profile boundary from a native error.
BOUNDARIES = [
    ("SELECT gcd(CAST(1 AS SMALLINT), CAST(1 AS INTEGER))", "00000"),
    ("SELECT gcd(NULL, NULL)", "42725"),
    ("SELECT jsonb_extract_path(CAST('{}' AS JSONB), CAST('x' AS TEXT))", "00000"),
    ("SELECT array_to_string(CAST(NULL AS TEXT[]), CAST(',' AS TEXT))", "00000"),
    ("SELECT regexp_split_to_table(CAST('a,b' AS TEXT), CAST(',' AS TEXT))", "00000"),
    ("SELECT pg_catalog.lag(1)", "42809"),
    ("SELECT private.gcd(1,2)", "3F000"),
]


def controls(psql, server_version_num):
    for sql, label, expected, coll in VALUES:
        if expected == "version":
            expected = run(psql, input="SELECT version()").stdout.strip()
        elif expected == "server_version_num":
            expected = server_version_num
        for variant in (sql, replay("postgres", sql)["sql"]):
            report = assert_report(
                ["--assurance", "contract", variant], "valid", "contract", (("v", label, True),)
            )
            assert report["outputCollations"] == [coll], (sql, report)
            result = run(psql, input=f"SELECT to_json(v::text) FROM ({variant.rstrip(';')}) q")
            value = json.loads(result.stdout.strip() or "null")
            assert value == expected, (variant, value, expected)
    for sql, expected_state in BOUNDARIES:
        assert_report(["--assurance", "contract", sql], "unsupported", "contract")
        script = "\\set ON_ERROR_STOP off\nPREPARE control_probe AS " + sql + ";\n\\echo :SQLSTATE\n"
        state = run(psql, input=script).stdout.strip()
        assert state == expected_state, (sql, state, expected_state)
    # Declared parameter types have concrete identities even when their values may be NULL.
    report = assert_report(
        ["--assurance", "contract", "--param-types", "text?,bool", "SELECT current_setting($1,$2) AS v"],
        "valid",
        "contract",
        (("v", "text", True),),
    )
    assert report["outputCollations"] == ["default"]
    assert (
        run(
            psql,
            input="PREPARE exact_params(text,bool) AS SELECT current_setting($1,$2); "
            "EXECUTE exact_params('sqlean.probe_missing',true);",
        ).stdout.strip()
        == ""
    )


def river_query(psql, server_version_num):
    records = (
        json.loads(line)
        for line in (ROOT / "fixtures/external_postgresql/river.jsonl").read_text().splitlines()
    )
    (record,) = (row for row in records if row["symbol"] == "pGGetProductAndVersion")
    source = record["sql"]
    assert not record["transformations"] and source == record["raw_sql"]
    for variant in (source, replay("postgres", source)["sql"]):
        cols = (
            ("product", "text", True),
            ("version_num", "int32", True),
            ("yb_listen_notify_enabled", "bool", False),
        )
        report = assert_report(["--assurance", "contract"], "valid", "contract", cols, stdin=variant)
        assert report["outputCollations"] == ["default", None, None], report
        ddl = "CREATE TEMP VIEW river_version_probe AS " + variant.rstrip().rstrip(";") + ";"
        sql = (
            ddl
            + """
          SELECT json_agg(json_build_array(a.attname,t.typname,a.atttypmod,c.collname) ORDER BY a.attnum)
          FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid LEFT JOIN pg_collation c ON c.oid=a.attcollation
          WHERE a.attrelid='pg_temp.river_version_probe'::regclass AND a.attnum>0;
          SELECT json_build_array(product=version(),version_num,yb_listen_notify_enabled) FROM river_version_probe;"""
        )
        desc, row = map(json.loads, run(psql, input=sql).stdout.splitlines())
        assert desc == [
            ["product", "text", -1, "default"],
            ["version_num", "int4", -1, None],
            ["yb_listen_notify_enabled", "bool", -1, None],
        ], desc
        assert row == [True, int(server_version_num), False], row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--local-bin")
    target.add_argument("--dsn")
    parser.add_argument("--psql")
    args = parser.parse_args()
    facts = selected()
    assert (len(REVIEWED), len(facts)) == (145, 222), "Pinned exact-function coverage changed"
    assert GENERATED.read_text() == render(facts), "Generated exact scalar catalog differs from pinned source"
    cases = [(f, query(f)) for f in facts]
    with_unknown = []
    for fact in facts:
        slots = [i for i,t in enumerate(fact.inputs) if t == "text"]
        for mask in range(1, 1 << len(slots)):
            unknown = [i for bit,i in enumerate(slots) if mask & (1 << bit)]
            with_unknown.append((fact, query(fact, unknown)))
    assert sum(f.sole_at_arity and "text" in f.inputs for f in facts) == 53
    cases += with_unknown
    script, expected = descriptor_script(cases)
    with connection(args) as command:
        psql = [*command, "-XqAt", "-v", "ON_ERROR_STOP=1"]
        version = run(psql, input="SHOW server_version_num").stdout.strip()
        assert int(version) // 10000 == 16, version
        catalog_check(psql, facts)
        actual = [
            tuple(json.loads(line)) for line in run(psql, input=script, timeout=120).stdout.splitlines()
        ]
        assert len(actual) == len(expected), (len(actual), len(expected))
        for i, (got, want) in enumerate(zip(actual, expected)):
            assert got == want, (cases[i // 2], got, want)
        controls(psql, version)
        river_query(psql, version)
    print(
        f"PASS: PostgreSQL {version}: {len(facts)} exact pg_proc overloads across {len(REVIEWED)} names; "
        f"{len(expected)} source/rendered certificates, resolved function OIDs, output types, typmods and collations"
    )
    print(
        f"PASS: {2*len(VALUES)} source/rendered runtime observations, {len(BOUNDARIES)} native controls "
        "and one declared-parameter check"
    )
    print(
        f"PASS: {len(with_unknown)} preferred TEXT argument combinations and the unchanged River "
        "PGGetProductAndVersion query, source and rendered output metadata and rows"
    )
    print(
        "Scope: closed pg_catalog; exact operands or known exact positions and unknown-to-preferred-TEXT positions; "
        "conservative nullable outputs."
    )


if __name__ == "__main__":
    main()
