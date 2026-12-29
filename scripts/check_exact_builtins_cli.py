#!/usr/bin/env python3
"""Compare each certified scalar call to PostgreSQL's chosen pg_proc OID and output descriptor."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json

from initial_catalog_calls import check_call_context
from check_assurance_cli import BASIC_SCHEMA, assert_report
from check_pagination_cli import ROOT, replay
from check_postgresql_cli import connection, run, sql_literal
from generate_postgresql_scalar_catalog import GENERATED, render, selected, table_facts

SQL_TYPES = {
    "int2": "SMALLINT",
    "int4": "INTEGER",
    "int8": "BIGINT",
    "float4": "REAL",
    "float8": "DOUBLE PRECISION",
    "_text": "TEXT[]",
    "_int8": "BIGINT[]",
    "_float8": "DOUBLE PRECISION[]",
    "_interval": "INTERVAL[]",
    "varbit": "BIT VARYING",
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
    "_name": "name[]",
    "_text": "text[]",
    "_int8": "bigint[]",
    "_float8": "double precision[]",
    "_interval": "interval[]",
    "int2": "smallint",
    "float4": "real",
    "bpchar": "bpchar",
    "varbit": "bit varying",
    "timetz": "time with time zone",
    "timestamptz": "timestamp with time zone",
}


def query(fact, unknown_slots=(), *, table=False):
    operands = ", ".join(
        "'example'" if i in unknown_slots else f"CAST(NULL AS {SQL_TYPES.get(t, t.upper())})"
        for i, t in enumerate(fact.inputs)
    )
    call = f"pg_catalog.{fact.name}({operands})"
    return f"SELECT * FROM {call}" if table else f"SELECT {call} AS v"


def cases_for(facts, *, table=False):
    for fact in facts:
        slots = [i for i, t in enumerate(fact.inputs) if t == "text"]
        for mask in range(1 << len(slots)):
            unknown = [i for bit, i in enumerate(slots) if mask & (1 << bit)]
            yield fact, query(fact, unknown, table=table)


def catalog_check(psql, facts):
    preferred = run(psql, input="SELECT typname FROM pg_type WHERE typcategory='S' AND typispreferred").stdout.strip()
    assert preferred == "text", preferred
    names = ",".join(map(sql_literal, sorted({fact.name for fact in facts})))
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


def descriptors(case):
    fact, sql = case
    fields = (fact.columns or ((fact.name, fact.output),)) if hasattr(fact, "columns") else (("v", fact.output),)
    columns = tuple((name, LABELS[typ], True) for name, typ in fields)
    for variant in (sql, replay("postgres", sql)["sql"]):
        report = assert_report(["--assurance", "contract", variant], "valid", "contract", columns)
        expected = [[name, typ, -1, coll] for (name, typ), coll in
                    zip(fields, report["outputCollations"], strict=True)]
        yield variant, [str(fact.oid), expected]


def descriptor_script(cases):
    commands, expected = ["BEGIN;"], []
    # The server inspects the stored pg_rewrite query tree. The generated
    # views are never read, including for catalog and file-listing functions.
    with ThreadPoolExecutor(5) as pool:
        for variants in pool.map(lambda case: list(descriptors(case)), cases):
            for variant, want in variants:
                expected.append(want)
                commands += [
                    "CREATE TEMP VIEW exact_scalar_probe AS " + variant.rstrip(";") + ";",
                    """SELECT json_build_array(substring(r.ev_action::text FROM ':funcid ([0-9]+)'),
                        (SELECT json_agg(json_build_array(a.attname,t.typname,a.atttypmod,c.collname)
                                         ORDER BY a.attnum)
                         FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid
                         LEFT JOIN pg_collation c ON c.oid=a.attcollation
                         WHERE a.attrelid=r.ev_class AND a.attnum>0 AND NOT a.attisdropped))
                       FROM pg_rewrite r WHERE r.ev_class='pg_temp.exact_scalar_probe'::regclass
                       AND r.rulename='_RETURN';""",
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
    ("SELECT array_to_string(CAST(NULL AS TEXT[]), CAST(',' AS TEXT)) AS v", "text", None, "default"),
    ("SELECT array_to_string(ARRAY[1,NULL,3], ',', '-') AS v", "text", "1,-,3", "default"),
    ("SELECT array_prepend(2,ARRAY[3,5]) AS v", "integer[]", "{2,3,5}", None, False),
    ("SELECT reverse(NULL) AS v", "text", None, "default"),
    ("SELECT trim_scale(CAST(1 AS NUMERIC(8,3))) AS v", "numeric", "1", None),
]

# Native's own SQLSTATE distinguishes a profile boundary from a native error.
BOUNDARIES = [
    ("SELECT gcd(CAST(1 AS SMALLINT), CAST(1 AS INTEGER))", "00000"),
    ("SELECT gcd(NULL, NULL)", "42725"),
    ("SELECT array_to_string(NULL, CAST(',' AS TEXT))", "42804"),
    ("SELECT pg_catalog.lag(1)", "42809"),
]


def controls(psql, server_version_num):
    for sql, label, expected, coll, *nullable in VALUES:
        if expected == "version":
            expected = run(psql, input="SELECT version()").stdout.strip()
        elif expected == "server_version_num":
            expected = server_version_num
        for variant in (sql, replay("postgres", sql)["sql"]):
            report = assert_report(
                ["--assurance", "contract", variant], "valid", "contract", (("v", label, nullable[0] if nullable else True),)
            )
            assert report["outputCollations"] == [coll], (sql, report)
            result = run(psql, input=f"SELECT to_json(v::text) FROM ({variant.rstrip(';')}) q")
            value = json.loads(result.stdout.strip() or "null")
            assert value == expected, (variant, value, expected)
    for sql, expected_state in BOUNDARIES:
        if expected_state == "00000":
            # GCD widens smallint to integer in this mixed pair. Both
            # catalogs can now prove the same fixed signature directly.
            for variant in (sql, replay("postgres", sql)["sql"]):
                for schema in ([], ["--schema", str(BASIC_SCHEMA)]):
                    doc = assert_report(["--assurance", "contract", *schema, variant],
                                        "valid", "contract", (("gcd", "int32", True),))
                    assert doc["outputCollations"] == [None], doc
        elif sql == "SELECT gcd(NULL, NULL)":
            # With neither argument typed, the integer, bigint and
            # numeric declarations tie in both assurance modes.
            for variant in (sql, replay("postgres", sql)["sql"]):
                for schema in ([], ["--schema", str(BASIC_SCHEMA)]):
                    for tier, status in (("contract", "invalid"), ("checked", "rejected")):
                        doc = assert_report(["--assurance", tier, *schema, variant], status, tier,
                                            profile="sqlean-basic-select-v0.37")
                        assert doc["diagnostic"]["code"] == "postgresql." + expected_state, doc
                        assert "externalConditions" not in doc and "outputColumns" not in doc, doc
        else:
            check_call_context(assert_report, sql, expected_state)
        script = "\\set ON_ERROR_STOP off\nPREPARE control_probe AS " + sql + ";\n\\echo :SQLSTATE\n"
        state = run(psql, input=script).stdout.strip()
        assert state == expected_state, (sql, state, expected_state)
    # JSON path extraction has an independent argument and result rule.
    # Verify the stock variadic declaration and both catalog environments.
    query = "SELECT jsonb_extract_path(CAST('{}' AS JSONB), CAST('x' AS TEXT))"
    declaration = "SELECT oid, proretset FROM pg_proc WHERE oid = 'pg_catalog.jsonb_extract_path(jsonb,text[])'::regprocedure"
    assert run(psql, input=declaration).stdout.strip() == "3217|f"
    for variant in (query, replay("postgres", query)["sql"]):
        columns = (("jsonb_extract_path", "jsonb", True),)
        for tier, status in (("contract", "valid"), ("checked", "checked")):
            assert_report(["--assurance", tier, variant], status, tier, columns,
                          profile="sqlean-basic-select-v0.37")
        assert_report(["--assurance", "contract", "--schema", str(BASIC_SCHEMA), variant],
                      "valid", "contract", columns)
        run(psql, input="PREPARE control_probe AS " + variant.rstrip(";") + ";")
    # The supplied profile resolves this set-returning call only under
    # the explicit stock overload assumption.
    for query, name, ty, oid, returns_set in [
        ("SELECT regexp_split_to_table(CAST('a,b' AS TEXT), CAST(',' AS TEXT))",
         "regexp_split_to_table", "text", 2765, True),
    ]:
        declaration = f"""SELECT oid, prorettype::regtype, proretset FROM pg_catalog.pg_proc
                          WHERE oid='pg_catalog.{name}(text,text)'::regprocedure"""
        assert run(psql, input=declaration).stdout.strip() == f"{oid}|{ty}|t"
        for variant in (query, replay("postgres", query)["sql"]):
            for tier, status in (("contract", "valid"), ("checked", "checked")):
                result = assert_report(["--assurance", tier, variant], status, tier, ((name, ty, True),),
                                       profile="sqlean-pg16-stock-functions-v0.1")
                assert result["procedureOid"] == oid and result["returnsSet"] is returns_set, result
                supplied = assert_report(["--assurance", tier, "--schema", str(BASIC_SCHEMA), variant],
                                         status, tier, ((name, ty, True),),
                                         profile="sqlean-pg16-supplied-analysis-v0.1")
                assert supplied["procedureOid"] == oid and supplied["returnsSet"] is returns_set, supplied
                assert supplied["outputCollations"] == ["default"] and supplied["catalogUnchanged"] is True, supplied
                assert any("no competing visible overloads" in c for c in supplied["externalConditions"]), supplied
            run(psql, input="PREPARE control_probe AS " + variant.rstrip(";") + ";")
        private = query.replace(name + "(", "private." + name + "(")
        for variant in (private, replay("postgres", private)["sql"]):
            unresolved = assert_report(["--assurance", "contract", "--schema", str(BASIC_SCHEMA), variant],
                                       "unsupported", "contract")
            assert unresolved["diagnostic"]["code"] == "function_signature" and "procedureOid" not in unresolved
    private_call = "SELECT private.gcd(1,2)"
    for sql in (private_call, replay("postgres", private_call)["sql"]):
        report = assert_report(["--assurance", "contract", sql], "invalid", "contract",
                               profile="sqlean-pg16-initial-catalog-v0.1")
        assert report["diagnostic"]["code"] == "postgresql.3F000"
        assert_report(["--assurance", "contract", "--schema", str(BASIC_SCHEMA), sql],
                      "unsupported", "contract")
        script = "\\set ON_ERROR_STOP off\nPREPARE control_probe AS " + sql.rstrip(";") + ";\n\\echo :SQLSTATE\n"
        assert run(psql, input=script).stdout.strip() == "3F000"
    # The same source also occurs without a binding in the frozen literal replay.
    query = "SELECT current_setting($1,$2) AS v"
    inferred = assert_report(["--assurance", "contract", query], "valid", "contract",
                             (("v", "text", True),), profile="sqlean-pg16-session-parameters-v0.1")
    assert inferred["inferredParameterTypes"] == ["text", "boolean"]
    assert inferred["sessionParameters"]["parameterOids"] == [25, 16]
    describe = (f"PREPARE inferred_params AS {query}; "
                "SELECT parameter_types::oid[] FROM pg_prepared_statements WHERE name='inferred_params';")
    assert run(psql, input=describe).stdout.strip() == "{25,16}"
    # Declared parameter types have concrete identities even when their values may be NULL.
    report = assert_report(
        ["--assurance", "contract", "--param-types", "text?,bool", query],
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
    assert (len({f.name for f in facts}), len(facts)) == (760, 893), "Pinned exact-function coverage changed"
    assert GENERATED.read_text() == render(facts), "Generated exact scalar catalog differs from pinned source"
    tables = table_facts()
    assert (len(tables), len({f.name for f in tables})) == (55, 49)
    scalar_cases = list(cases_for(facts))
    table_cases = list(cases_for(tables, table=True))
    cases = scalar_cases + table_cases
    assert sum(f.sole_at_arity and "text" in f.inputs for f in facts) == 122
    script, expected = descriptor_script(cases)
    with connection(args) as command:
        psql = [*command, "-XqAt", "-v", "ON_ERROR_STOP=1"]
        version = run(psql, input="SHOW server_version_num").stdout.strip()
        assert int(version) // 10000 == 16, version
        catalog_check(psql, facts)
        actual = [
            json.loads(line) for line in run(psql, input=script, timeout=180).stdout.splitlines()
        ]
        assert len(actual) == len(expected), (len(actual), len(expected))
        for i, (got, want) in enumerate(zip(actual, expected)):
            assert got == want, (cases[i // 2], got, want)
        controls(psql, version)
        river_query(psql, version)
    print(
        f"PASS: PostgreSQL {version}: {len(facts)} exact pg_proc overloads across {len({f.name for f in facts})} names; "
        f"{len(tables)} FROM overloads, {len(expected)} source/rendered certificates, resolved function OIDs, output types, typmods and collations"
    )
    print(
        f"PASS: {2*len(VALUES)} source/rendered runtime observations, {len(BOUNDARIES) + 1} native controls "
        "and one declared-parameter check"
    )
    print(
        f"PASS: {len(cases) - len(facts) - len(tables)} preferred TEXT argument combinations and the unchanged River "
        "PGGetProductAndVersion query, source and rendered output metadata and rows"
    )
    print(
        "Scope: closed pg_catalog; exact operands or known exact positions and unknown-to-preferred-TEXT positions; "
        "conservative nullable outputs."
    )


if __name__ == "__main__":
    main()
