#!/usr/bin/env python3
"""Compare original and canonical expression contracts by PostgreSQL 16.15 Parse and Describe.

No candidate is bound or executed, including embedded SQL and XML strings. The server returns a descriptor or an SQLSTATE.
"""

import argparse
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES
from initial_catalog_calls import CALL_CONTEXT_PROFILE
from check_initial_expressions_cli import typed
from check_initial_relation_audit_cli import check_tiers, public, tier_result
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require


PROFILE = "sqlean-pg16-expression-boundaries-v0.1"
SCALAR_PROFILE = "sqlean-pg16-initial-scalar-boundaries-v0.1"
BASIC_PROFILE = "sqlean-basic-select-v0.37"
# Display names of the pinned PostgreSQL OIDs observed in this cohort.
TYPES = {16: "boolean", 23: "integer", 25: "text", 3802: "jsonb"}


VALID = [
    "SELECT WHERE '1' IN ('1'::int, '3'::int::text);",
    "SELECT WHERE '2' IN (1, '3'::text)",
    "SELECT WHERE '2' IN ('3'::text, 1)",
    "SELECT '1' IN (1, '2'::text) AS matched",
    "SELECT '1' IN (1, '2'::text)",
]
INVALID = [
    ("SELECT exec(\n    format($outer$CREATE FUNCTION iamalongfunction() RETURNS TEXT IMMUTABLE LANGUAGE SQL AS $f$SELECT text %L$f$$outer$,\n           (SELECT repeat(string_agg(to_char(g.i, 'FM0000'), ''), 50) FROM generate_series(1, 500) g(i))));", "42883"),
    ("select xslt_process( query_to_xml('select x from generate_series(1,5) as\nx',true,false,'')::text,\n$$<xsl:stylesheet version=\"1.0\"\n               xmlns:xsl=\"http://www.w3.org/1999/XSL/Transform\">\n<xsl:output method=\"xml\" indent=\"yes\" />\n<xsl:template match=\"*\">\n  <xsl:copy>\n     <xsl:copy-of select=\"@*\" />\n     <xsl:apply-templates />\n  </xsl:copy>\n</xsl:template>\n<xsl:template match=\"comment()|processing-instruction()\">\n  <xsl:copy />\n</xsl:template>\n</xsl:stylesheet>\n$$::text);", "42883"),
    ("SELECT ('{}'::int[])[1][2][3][4][5][6][7];", "54000"),
    ("select '(0,0)'::point in ('(0,0,0,0)'::box, point(0,0));", "42883"),
    ("SELECT WHERE 'x' IN ('3'::text, 1)", "22P02"),
    ("SELECT WHERE '2147483648' IN ('3'::text, 1)", "22003"),
    ("SELECT 'x' IN (1, '2'::text) AS matched", "22P02"),
    ("SELECT '(0,0)'::point IN ('(0,0,0,0)'::box)", "42883"),
    ("SELECT '(0,0)'::point IN ('(0,0)'::point, '(0,0,0,0)'::box)", "42883"),
    ("SELECT '(0,0)'::point IN ('(0,0),(1,1)'::box, point(0,0))", "42883"),
    ("SELECT '(0,0)'::point IN ('((0,0),(1,1))'::box, point(0,0))", "42883"),
    ("SELECT '(0,0)'::point IN ('0,0,1,1'::box, point(0,0))", "42883"),
    ("SELECT '(0,0)'::point IN ('(0,0,1,1)'::box, point(0,0.5))", "42883"),
    ("SELECT (ARRAY[1])[1][1][1][1][1][1][1]", "54000"),
    ("SELECT (ARRAY[1])[1:2][1][1][1][1][1][1]", "54000"),
    ("SELECT (ARRAY[1])[1][1][1][1][1][1][1][1]", "54000"),
    ("SELECT missing_handler(format('%s',(SELECT repeat(string_agg(to_char(x,'FM9'),''),2) FROM generate_series(1,3) x)))", "42883"),
    ("SELECT no_xsl(query_to_xml('not SQL', true, false, '')::text, 'opaque'::text)", "42883"),
    ("SELECT no_xsl(query_to_xml('not SQL', true, false, '')::text, 'opaque')", "42883"),
    ("SELECT missing_handler(query_to_xml('anything', TRUE, FALSE, '')::text)", "42883"),
    ("SELECT point(1,2) IN (point(2,3), '(0,0,1,1)'::box)", "42883"),
    ("SELECT '(0,0)'::point IN ('(0,0,1,1)'::box, point(2,3)) AS bad", "42883"),
]
SCALARS = [
    ("SELECT '(0,0)'::point IN ('(0,0,1)'::box, point(0,0))", "22P02"),
    ("SELECT ('{bad}'::integer[])[1][1][1][1][1][1][1]", "22P02"),
    ("SELECT ('[]'::jsonb)[1][1][1][1][1][1][1]", "00000"),
    ("SELECT (ARRAY[1])[1][1][1][1][1][1][bad()]", "42883"),
    ("SELECT (ARRAY[1])[TRUE][1][1][1][1][1][1]", "42804"),
    ("SELECT missing_handler(format('%s',(SELECT repeat(string_agg(to_char(x,'FM9'),''),'no'::integer) FROM generate_series(1,3) x)))", "22P02"),
    ("SELECT md5(format('%s',(SELECT repeat(string_agg(to_char(x,'FM9'),''),2) FROM generate_series(1,3) x)))", "00000"),
]
CALLS = [
    ("SELECT md5(query_to_xml('not SQL', true, false, '')::text)", "00000"),
    ("SELECT no_xsl(query_to_xml('not SQL', true, false, '')::text, 'opaque'::int::text)", "22P02"),
    ("SELECT length(query_to_xml('not SQL', true, false, '')::text)", "00000"),
]

STOCK_SCALARS = {
    SCALARS[3][0]: ("subscripts", "subscript_dimensions", None),
    SCALARS[5][0]: ("formatted-aggregate", "function_signature", "missing_handler"),
    SCALARS[6][0]: ("formatted-aggregate", "function_signature", "md5"),
}


def stock_scalar(binary, explicit, source, canonical, contract, alternate, state):
    rule, reason, callee = STOCK_SCALARS[source]
    replay, again = typed(binary, canonical, explicit)
    require(alternate == replay and canonical == again, (source, alternate, replay))
    proof = alternate["standaloneCalls"]
    require(alternate["profile"] == BASIC_PROFILE and alternate["externalConditions"]
            and proof["profile"] == SCALAR_PROFILE and proof["rule"] == rule
            and proof["sqlstate"] == (None if state == "00000" else state)
            and proof["priorDiagnostic"]["code"] == reason
            and all(alternate.get(key) == contract.get(key) for key in (
                "assurance", "status", "diagnostic", "evidence", "catalogUnchanged",
                "outputColumns", "outputCollations", "inferredParameterTypes", "typePrecision")),
            (source, alternate, contract))
    if callee:
        obligation = alternate["staticContract"]
        require(obligation["kind"] == "select-application" and obligation["status"] == "conditional"
                and obligation["path"] == [callee] and obligation["actualArity"] == 1,
                (source, obligation))
    # A supplied application table leaves routine resolution open. The
    # stock judgment must retain exactly this earlier diagnostic.
    rich = explicit.with_name("application.json")
    rich.write_text('{"tables":[{"name":"app","columns":[{"name":"n","type":"int"}]}]}')
    for sql in (source, canonical):
        doc, rendered = typed(binary, sql, rich)
        require(rendered == canonical and doc["status"] == "unsupported" and doc["profile"] == BASIC_PROFILE
                and doc["diagnostic"] == proof["priorDiagnostic"] and "standaloneCalls" not in doc,
                (sql, doc))


def describe(conn, sql):
    from psycopg import pq
    prepared = conn.pgconn.prepare(b"", sql.encode())
    if prepared.status == pq.ExecStatus.FATAL_ERROR:
        return prepared.error_field(pq.DiagnosticField.SQLSTATE).decode(), []
    require(prepared.status == pq.ExecStatus.COMMAND_OK, sql)
    desc = conn.pgconn.describe_prepared(b"")
    require(desc.status == pq.ExecStatus.COMMAND_OK and desc.nparams == 0, sql)
    return "00000", [[desc.fname(i).decode(), TYPES[desc.ftype(i)]] for i in range(desc.nfields)]


def controls(binary, conn, explicit):
    explicit.write_text('{"tables":[]}')
    cases = [(q, "00000", "valid") for q in VALID] + [(q, code, "invalid") for q, code in INVALID]
    cases.extend((q, code, "valid" if code == "00000" else "invalid") for q, code in SCALARS + CALLS)
    for source, expected, status in cases:
        contract, canonical = typed(binary, source)
        second, again = typed(binary, canonical)
        require(contract == second and canonical == again, (source, contract, second))
        require(contract["status"] == status, (source, contract))
        native = describe(conn, source)
        require(native[0] == expected and native == describe(conn, canonical), (source, expected, native))
        profile = CALL_CONTEXT_PROFILE if (source, expected) in CALLS else PROFILE
        if (source, expected) in SCALARS:
            profile = SCALAR_PROFILE
            alternate, rendering = typed(binary, source, explicit)
            require(rendering == canonical, (source, rendering))
            if source in STOCK_SCALARS:
                stock_scalar(binary, explicit, source, canonical, contract, alternate, expected)
            else:
                require(alternate["profile"] == SUPPLIED and alternate["status"] == status, (source, alternate))
        require(contract["profile"] == profile, (source, contract))
        answer = {"status": status, "profile": profile}
        if status == "invalid":
            answer["code"] = "postgresql." + expected
        for form in (source, canonical):
            check_tiers(public(binary, form, canonical, True), answer, {"columns": native[1]}, True, form)
    # These stock decisions use a separate expression-resolution rule.
    for source in [INVALID[0][0], INVALID[3][0]]:
        scoped, _ = typed(binary, source, explicit)
        require(scoped["profile"] not in [PROFILE, SUPPLIED], (source, scoped))
        require(scoped["status"] == "invalid" and scoped["externalConditions"] and
                scoped["diagnostic"]["code"] == "postgresql.42883" and
                scoped["expressionResolution"]["sqlstate"] == "42883", (source, scoped))
    return len(cases)


SUPPLIED = "sqlean-pg16-supplied-expression-boundaries-v0.1"
OVER = "(ARRAY[1])[1][2][3][4][5][6]"
EXTRA = [
    ("SELECT " + OVER + suffix, state) for suffix, state in [
        ("['x']", "22P02"), ("['2147483648']", "22003"), ("['1']", "54000"),
        ("['1'::text]", "42804"), ("[2147483648]", "54000"), ("[missing]", "42703"),
        ("[NULL]", "54000"), ("[1.2]", "54000"), ("[true:'x']", "42804"),
        ("['x':true]", "22P02"), ("[true:bad()]", "42804"), ("['x':bad()]", "22P02"),
    ]
] + [
    ("SELECT (ARRAY[1])[true][1][1][1][1][1][bad()]", "42804"),
    ("SELECT ('{bad}'::int[])[true][1][1][1][1][1][bad()]", "22P02"),
    ("SELECT (42)[true][1][1][1][1][1][bad()]", "42804"),
    ("SELECT ('[]'::jsonb)['1']['x'][1][1][1][1]['y']", "00000"),
    ("SELECT ('[]'::jsonb)[true][1][1][1][1][1][1]", "42804"),
    ("SELECT ('[]'::jsonb)[1:2][1][1][1][1][1][1]", "42804"),
    ("SELECT ('{bad}'::jsonb)[1][2][3][4][5][6][bad()]", "22P02"),
    ("SELECT (ARRAY['a','b'])[1][2][3][4][5][6][7] AS a", "54000"),
    ("SELECT (ARRAY[1])[:][:][:][:][:][:][:]", "54000"),
    ("SELECT '(0,0)'::point IN ('(0,0,1)'::box)", "22P02"),
]


# Both handlers see the same SQL subscripts. Their coercion policies
# differ for bigint, object identifiers and character types.
for literal, array_state, json_state in [
    ("NULL", "54000", "00000"), ("'1'::text", "42804", "00000"),
    ("1::bigint", "54000", "42804"), ("'1'::varchar", "42804", "00000"),
    ("'1'::int2", "54000", "00000"), ("1.2::real", "54000", "42804"),
    ("'1'::char", "42804", "00000"), ("NULL::regtype", "54000", "42804"),
    ("NULL::money", "42804", "42804"), ("NULL::float8", "54000", "42804"),
    ("NULL::date", "42804", "42804"), ("NULL::bool", "42804", "42804"),
    ("NULL::name", "42804", "00000"), ("NULL::bit", "42804", "42804"),
    ("'unparseable'::int:bad()", "22P02", "42804"),
]:
    EXTRA.extend([
        ("SELECT (ARRAY[1])[1][1][1][1][1][1][" + literal + "]", array_state),
        ("SELECT ('[]'::jsonb)[1][1][1][1][1][1][" + literal + "]", json_state),
    ])
EXTRA.append(("SELECT ('[]'::jsonb)[1][1][1][1][1][1][bad():bad()]", "42804"))


def supplied_pair(binary, conn, path, source, state):
    original, canonical = typed(binary, source, path)
    for sql in (source, canonical):
        doc, again = typed(binary, sql, path)
        with conn.transaction(force_rollback=True):
            actual = describe(conn, sql)
        require(doc == original and canonical == again and state == actual[0], (source, sql, actual, state))
        tiers = {"typed": tier_result(doc)}
        for tier in ("contract", "checked"):
            run = subprocess.run([binary, "--assurance", tier, "--schema", path], input=sql,
                               text=True, capture_output=True, timeout=30)
            body = json.loads(run.stdout)
            require(run.returncode == EXIT_CODES[body["status"]] and not run.stderr, (sql, body))
            tiers[tier] = tier_result(body)
        expected = {"profile": SUPPLIED, "status": "valid" if state == "00000" else "invalid"}
        if state != "00000":
            expected["code"] = "postgresql." + state
        check_tiers(tiers, expected, {"columns": actual[1]}, True, sql)


def stock_coercions(conn):
    # Pin the difference between SQL-array assignment casts and
    # the JSONB handler's implicit casts to int4 or text.
    casts = conn.execute("""
        SELECT a.typname, b.typname, c.castcontext
        FROM pg_catalog.pg_cast AS c
        JOIN pg_catalog.pg_type AS a ON a.oid = c.castsource
        JOIN pg_catalog.pg_type AS b ON b.oid = c.casttarget
        WHERE a.typnamespace = 'pg_catalog'::regnamespace
          AND b.typnamespace = 'pg_catalog'::regnamespace
          AND (b.typname = 'int4' AND c.castcontext IN ('i','a')
            OR b.typname = 'text' AND c.castcontext = 'i')
    """).fetchall()
    expected = {("int2", "int4", "i")}
    expected.update((name, "int4", "a") for name in [
        "int8", "float4", "float8", "numeric", "oid", "regproc", "regprocedure",
        "regoper", "regoperator", "regclass", "regcollation", "regtype", "regconfig",
        "regdictionary", "regrole", "regnamespace",
    ])
    expected.update((name, "text", "i") for name in [
        "bpchar", "varchar", "char", "name", "pg_node_tree", "pg_ndistinct",
        "pg_dependencies", "pg_mcv_list",
    ])
    require(set(casts) == expected, ("PostgreSQL 16 coercion inventory", casts))


def supplied(binary, conn, path):
    path.write_text('{"tables":[]}')
    cases = [(q, "00000") for q in VALID]
    cases.extend((q, state) for q, state in INVALID if state in ("54000", "22P02", "22003"))
    cases.extend([*SCALARS[:3], SCALARS[4], *EXTRA])
    for sql, state in cases:
        supplied_pair(binary, conn, path, sql, state)
    # Additional catalog keys and incomplete search paths cannot supply an
    # absence proof. Existing source and canonical reports remain deferred.
    for meta in [
        {"tables": [], "routineRegistry": {"searchPath": ["tenant", "public"], "definitions": []}},
        {"tables": [], "routineRegistry": {"searchPath": ["public"], "definitions": []}, "unmodeled": True},
    ]:
        path.write_text(json.dumps(meta))
        source = SCALARS[3][0]
        original, rendered = typed(binary, source, path)
        second, _ = typed(binary, rendered, path)
        for doc in [original, second]:
            require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "subscript_dimensions",
                    ("absence without a complete registry", meta, doc))
    require(len(cases) == 69 and len(set(cases)) == 69, "supplied control count")
    return len(cases)


def registry(binary, pg, path):
    import psycopg
    # Only the separately reviewed trivial signatures below are installed,
    # each in its own forced rollback. No expression probe is ever executed.
    with psycopg.connect(host=pg[pg.index("-h") + 1], user=pg[pg.index("-U") + 1], dbname="postgres",
                          autocommit=True) as conn:
        require(conn.info.server_version == 160015, "requires PostgreSQL 16.15")
        for declarations, array_state, json_state in [
            ([], "42883", "42883"),
            (["CREATE FUNCTION public.bad() RETURNS int LANGUAGE SQL RETURN 1"], "54000", "00000"),
            (["CREATE FUNCTION public.bad() RETURNS bool LANGUAGE SQL RETURN true"], "42804", "42804"),
        ]:
            path.write_text(json.dumps({"tables": [], "routineRegistry": {"searchPath": ["public"], "definitions": declarations}}))
            with conn.transaction(force_rollback=True):
                for declaration in declarations:
                    conn.execute(declaration, prepare=False)
                for sql, state in [
                    (SCALARS[3][0], array_state),
                    ("SELECT ('[]'::jsonb)[1][2][3][4][5][6][bad()]", json_state),
                ]:
                    # Each Parse error aborts the active transaction. A
                    # rollback savepoint isolates each individual spelling.
                    supplied_pair(binary, conn, path, sql, state)


def main():
    import psycopg
    parser = argparse.ArgumentParser(description = __doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory(prefix="sqlean-boundaries-") as tmp:
        with psycopg.connect(host=pg[pg.index("-h") + 1], user=pg[pg.index("-U") + 1], dbname="postgres",
                             autocommit=True, options = "-c default_transaction_read_only=on") as conn:
            require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
            stock_coercions(conn)
            count = controls(args.binary, conn, Path(tmp) / "explicit.json")
            scoped = supplied(args.binary, conn, Path(tmp) / "supplied.json")
        registry(args.binary, pg, Path(tmp) / "registry.json")
    print(f"PASS: {count} initial, {scoped} supplied and six registry controls, Parse and Describe only")


if __name__ == "__main__":
    main()
