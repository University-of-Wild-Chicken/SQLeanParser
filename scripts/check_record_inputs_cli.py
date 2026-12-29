#!/usr/bin/env python3
"""Replay PostgreSQL 16.15 record and descriptor controls through Parse and Describe."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import observe
from check_assurance_cli import EXE
from check_initial_expressions_cli import typed
from check_initial_relation_audit_cli import check_tiers, public, state
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require


# pg_proc argument and result identities, set status and default count.
SIGNATURES = {
    2291: ("record_out", "2249", 2275, False, 0),
    1619: ("pg_typeof", "2276", 2206, False, 0),
    3176: ("to_json", "2283", 114, False, 0),
    3787: ("to_jsonb", "2283", 3802, False, 0),
    3155: ("row_to_json", "2249", 114, False, 0),
    3156: ("row_to_json", "2249 16", 114, False, 0),
    3960: ("json_populate_record", "2283 114 16", 2283, False, 1),
    3961: ("json_populate_recordset", "2283 114 16", 2283, True, 1),
    3209: ("jsonb_populate_record", "2283 3802", 2283, False, 0),
    3475: ("jsonb_populate_recordset", "2283 3802", 2283, True, 0),
    3277: ("array_position", "5078 5077", 23, False, 0),
    3278: ("array_position", "5078 5077 23", 23, False, 0),
    3279: ("array_positions", "5078 5077", 1007, False, 0),
    3175: ("json_agg", "2283", 114, False, 0),
    3267: ("jsonb_agg", "2283", 3802, False, 0),
}


def inventory(conn):
    rows = conn.execute("""
        SELECT oid, proname, proargtypes::text, prorettype, proretset, pronargdefaults
        FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname=ANY(%s)
    """, (sorted({r[0] for r in SIGNATURES.values()}),)).fetchall()
    require({r[0]: r[1:] for r in rows} == SIGNATURES, rows)
    operators = conn.execute("""
        SELECT oprname FROM pg_operator
        WHERE oprnamespace='pg_catalog'::regnamespace AND oprleft=2249
          AND oprright=2249 AND oprresult=16
    """).fetchall()
    require({"<", "<=", "=", "<>", ">=", ">"} <= {r[0] for r in operators}, operators)


VALID = [
    "SELECT (ROW(1,2)).record_out",
    "SELECT (ROW(1)).record_out AS encoded",
    "SELECT record_out(ROW(1))",
    "SELECT pg_catalog.record_out(ROW(1))",
    "SELECT ROW(1)::record IN (SELECT 1)",
    "SELECT ROW(1) IN (ROW(NULL),ROW('1')) AS result",
    "SELECT ROW(1) NOT BETWEEN ROW(NULL) AND ROW(2::int8)",
    "SELECT ROW(NULL,1) IN (ROW(2,3),ROW(NULL,1))",
    "WITH z(a) AS (VALUES (ROW(1)),(ROW(2))) SELECT jsonb_agg(v) FROM z v",
    "WITH c AS (SELECT 1 AS x) SELECT c FROM c",
    "WITH c AS (SELECT 1 AS x) SELECT d FROM c d",
    "SELECT (ROW(1,2.0)).*",
    "SELECT (r).f1 FROM (SELECT ROW(1,2.0) AS r) ss",
    "SELECT (r).* FROM (SELECT ROW(1,2.0) AS r) ss",
    "SELECT (r).x FROM (VALUES (1)) r(x)",
    "SELECT (r).* FROM (SELECT 1 AS x,2 AS y) r",
    "SELECT (r).f1 FROM (SELECT ROW(2) AS r) r",
    "SELECT (ROW(1,2)).row_to_json",
    "SELECT (ROW(1,2)).to_jsonb",
    "SELECT (ROW(1,2)).pg_typeof",
    "SELECT * FROM (SELECT (pg_timezone_names()).name) ptn WHERE name='UTC' LIMIT 1",
    "SELECT (pg_timezone_names()).*",
    "SELECT ROW('abc','def') ~<=~ ROW('def','abc')",
    "SELECT ROW('abc','def') ~>=~ ROW('def','abc')",
    "SELECT ROW('abc') ~~ ROW('abc')",
    "SELECT row_to_json(ROW((SELECT array_agg(x) FROM generate_series(5,10) x)),false)",
    "SELECT row_to_json(q,true) FROM (SELECT ARRAY[ROW(x.*,1),ROW(y.*,2)] AS z FROM generate_series(1,2) x CROSS JOIN generate_series(4,5) y) q",
    "SELECT array_to_json(array_agg(q),false) FROM (SELECT ROW(x.*,1) AS z FROM generate_series(1,2) x) q",
    "SELECT * FROM unnest(array[row(1,row(2),array[row(3)])]) t(a int,b record,c record[])",
    "SELECT * FROM XMLTABLE (ROW() PASSING NULL COLUMNS v timestamp) AS f(v1)",
    "WITH a(c) AS MATERIALIZED (SELECT ROW(1,2)), b(d) AS (SELECT * FROM a) SELECT (d).f1 FROM b t WHERE FALSE",
    "WITH a(c) AS (SELECT ROW(1)), b(d) AS (SELECT * FROM a) SELECT * FROM b t WHERE (SELECT * FROM (SELECT d AS k) s WHERE (SELECT (k).f1 > 0)) IS NOT NULL",
    "EXPLAIN (COSTS OFF) SELECT (r).column2 FROM (SELECT r FROM (VALUES (1,2)) r LIMIT 1) ss",
    "CREATE VIEW probe_record AS SELECT (r).f1 AS x FROM (SELECT ROW(1) AS r) ss",
    "SELECT NULL::record, NULL::record[], ROW(1)::record",
    "SELECT ARRAY[ROW(1),ROW(2)]::pg_catalog.record[]",
    "SELECT ARRAY[NULL]::record[]",
    "SELECT pg_typeof(NULL::RECORD), to_json(ROW(1)), pg_catalog.to_jsonb(NULL::record[])",
    "SELECT json_populate_record(NULL::record, '{}')",
    "SELECT jsonb_populate_record(NULL::pg_catalog.record, '{}')",
    "SELECT json_populate_recordset(NULL::record, '[]')",
    "SELECT * FROM jsonb_populate_recordset(NULL::record, '[]') AS (a int, b text)",
    "SELECT * FROM json_populate_record(NULL::record, '{}') t(a record, b record[])",
    "SELECT ROW(1) = (SELECT 1)",
    "SELECT ROW(1,2) < (SELECT 1,3)",
    "SELECT (SELECT ROW(1)) = ROW(1)",
    "SELECT ROW(1)::record = (SELECT ROW(1))",
    "SELECT ROW(1) IS DISTINCT FROM NULL::record",
    "SELECT NULL::record IS NOT DISTINCT FROM ROW(1)",
    "SELECT ROW(), ROW(1,2), ROW(NULL,NULL), ROW(ROW(1),NULL)",
    "SELECT (ROW(1,2.0)).f1, (ROW(1,2.0)).f2",
    "SELECT ROW('a' COLLATE \"C\", 'b' COLLATE \"POSIX\")",
    """SELECT ROW(1,2) = ROW('1' COLLATE "C",2)""",
    "SELECT array[row(1),row(2)]",
    "SELECT (1,2) IN ((1,2),(2,3::bigint))",
    "SELECT WHERE (3,4) IN ((5,6),(7,8))",
    "SELECT ROW(1,1.1) = ANY (ARRAY[ROW(1,2.2),ROW(2,3.3)])",
    "SELECT ROW(ROW(ROW(1))) = ANY(SELECT ROW(ROW(1)))",
    "SELECT ROW(1,2)::text, CAST(ROW('a','b') AS text)",
    "SELECT v FROM (SELECT 1 AS i) v",
    "SELECT v FROM (SELECT 1 AS v) v",
    "WITH v(a,b) AS MATERIALIZED (VALUES (1,ROW(NULL,NULL)), (2,NULL)) "
        "SELECT v,v IS NULL,v IS NOT NULL FROM v",
    "SELECT pg_catalog.row_to_json(ROW(1,'foo')), row_to_json(ROW(1,2),true)",
    "SELECT row_to_json(v) FROM (SELECT 'Infinity'::float8 AS f) v",
    "SELECT json_build_object(v,2) FROM (SELECT 1 AS a,2 AS b) v",
    "SELECT json_populate_record(ROW(1,2),'{}'),jsonb_populate_record(ROW(1),'{}')",
    "SELECT json_populate_recordset(ROW(1,2),'[]')",
    "SELECT i,jsonb_populate_recordset(ROW(i),'[]') FROM (VALUES(1),(2)) v(i)",
    "SELECT * FROM json_populate_recordset(ROW(1),'[]') q(a text,b text)",
    "SELECT * FROM jsonb_populate_record(ROW(1),'{}') q(a int)",
    "SELECT * FROM unnest(array[row(1,2)]) q(a int,b int)",
    "SELECT array_position(a, ROW(1)), array_positions(a,ROW(2)) "
        "FROM (VALUES (ARRAY[ROW(1), ROW(2)])) v(a)",
    "SELECT json_agg(ROW(1,2)), jsonb_agg(ROW(3))",
    "SELECT array_to_json(array_agg(q),false) FROM (SELECT 1 AS i,2 AS j) q",
    "SELECT ROW(1,2) || array_agg(x),array_agg(x) || array_agg(x) FROM (VALUES (ROW(3,4))) v(x)",
    "SELECT x FROM (VALUES (ROW(1,2))) t(x) UNION SELECT x FROM (VALUES (ROW(3,4))) u(x)",
]
INVALID = [
    ("SELECT (r).f3 FROM (SELECT ROW(1,2.0) AS r) ss", "42703"),
    ("SELECT (r).f01 FROM (SELECT ROW(1) AS r) r", "42703"),
    ("SELECT (r).x FROM (SELECT 1 AS x,2 AS x) r", "42702"),
    ("SELECT ROW('abc','def') ~~ ROW('def','abc')", "0A000"),
    ("SELECT ROW('a') ~>=~ ROW('b','c')", "42601"),
    ("SELECT ROW() ~<=~ ROW()", "0A000"),
    ("SELECT * FROM XMLTABLE (ROW() PASSING NULL COLUMNS v timestamp) AS f(v1,v2)", "42P10"),
    ("SELECT hstore(v) FROM (VALUES (1,2.0)) v(a,b)", "42883"),
    ("SELECT 1::record", "42846"),
    ("SELECT 'foo'::record", "0A000"),
    ("SELECT NULL::record(1)", "42601"),
    ("SELECT ARRAY['foo']::record[]", "0A000"),
    ("SELECT * FROM json_populate_recordset(NULL::record, '[]')", "42601"),
    ("SELECT jsonb_populate_recordset(NULL::record, '{')", "22P02"),
    ("SELECT * FROM json_populate_recordset(NULL::record, '{') t(a int)", "22P02"),
    ("SELECT json_populate_record(NULL::record, '{}'::text)", "42883"),
    ("SELECT * FROM jsonb_populate_record(NULL::record, '{}'::json) t(a int)", "42883"),
    ("SELECT ROW(1) = (SELECT ROW(1))", "42883"),
    ("SELECT ROW(1,2) = (SELECT ROW(1,2))", "42601"),
    ("SELECT ROW('oops' COLLATE \"C\") = (SELECT 1)", "22P02"),
    ("SELECT NULL::record[] IS DISTINCT FROM 'x' COLLATE \"C\"", "22P02"),
    ("""SELECT ROW(1,2) = ROW('a' COLLATE "C",'b' COLLATE "POSIX")""", "22P02"),
    ("""SELECT ROW(1,2) < ROW('a' COLLATE "C",2)""", "22P02"),
    ("""SELECT ROW(1,2) IS DISTINCT FROM ROW('a' COLLATE "C",2)""", "22P02"),
    ("""SELECT ROW('a' COLLATE "C",2) IN (SELECT 1,2)""", "22P02"),
    ("""SELECT ROW('a' COLLATE "C",2) = ANY(SELECT 1,2)""", "22P02"),
    ("SELECT (ROW(1,2)).f3", "42703"),
    ("SELECT (ROW(1,2)).f01", "42703"),
    ("SELECT (ROW('a','b')).text", "42703"),
    ("SELECT text(ROW('a','b'))", "42883"),
    ("SELECT * FROM json_populate_recordset(ROW(1),'[]')", "42601"),
    ("SELECT * FROM unnest(array[row(1,2)])", "42601"),
    ("SELECT json_populate_record(ROW(1),'{')", "22P02"),
    ("SELECT (r).x FROM (VALUES(1)) r(r)", "42809"),
    ("SELECT (r).f1 FROM (SELECT ROW(NULL,1) AS r) ss", "XX000"),
    ("SELECT ROW(1)::record IS DISTINCT FROM ROW(1,2)::record", "42601"),
    ("SELECT ROW(1)::record = ANY (SELECT ROW(1))", "42883"),
    ("SELECT ROW(1,2) IN (ROW(1))", "42601"),
    ("SELECT ROW(1,2) IN (ROW(1,true))", "42883"),
    ("SELECT ROW(1,2) IN (ROW(1,'bad'))", "22P02"),
    ("SELECT ROW(1) BETWEEN ROW(1) AND ROW(1,2)", "42601"),
    ("SELECT ROW(1) IS DISTINCT FROM 1", "42883"),
    ("SELECT ROW(1,2) IN (ROW(1,'not an integer'))", "22P02"),
    ("SELECT ROW('oops',1) IN (ROW(1,true),ROW(2,3))", "22P02"),
    ("SELECT ROW(ROW(1)) IN (ROW('text'))", "0A000"),
    ("SELECT ROW(1)::record = ANY (SELECT 1,2)", "42601"),
    ("SELECT array_position(ARRAY[ROW(1)],1,2)", "42883"),
    ("SELECT json_populate_recordset(NULL::record, 'bad',true)", "22P02"),
    ("SELECT jsonb_populate_recordset(NULL::record, 'bad',true)", "42883"),
]
# A cast around a field, an explicit collation conflict, a child FROM
# scope and a record-array input each require additional derivations.
SCOPED = [
    ("""SELECT ROW('a' COLLATE "C") IN (ROW('b' COLLATE "POSIX"),ROW(NULL))""", "42P21"),
    ("SELECT (ROW(NULL)).f1::int", "XX000"),
    ("SELECT ROW(1)::record IN (SELECT n FROM (VALUES (1)) AS v(n))", "00000"),
    ("SELECT ROW(1)::record IS DISTINCT FROM ROW(TRUE)::record", "42883"),
    ("SELECT ROW('1') IN (ROW(ARRAY[ROW(1)]),ROW(1))", "22P02"),
]


def comparison_matrix():
    """The 1,077 previously undecided members of the closed-row differential."""
    records = ["ROW()", "ROW(1)", "ROW('x')", "ROW(NULL)", "ROW(NULL::int)", "ROW(TRUE)",
               "ROW('{}'::json)", "ROW(1,2)", "ROW(1,2::int8)", "ROW(1,true)", "ROW('x',2)",
               "ROW(NULL,NULL)", "ROW(ROW(1))", "ROW(ARRAY[1,2])",
               """ROW('a' COLLATE "C",'b' COLLATE "POSIX")"""]
    # Equal-width concrete integer constructors already have a basic SELECT rule.
    integer_width = {"ROW(1)": 1, "ROW(1,2)": 2, "ROW(1,2::int8)": 2}
    for row in records:
        for other in records + ["NULL", "'text'"]:
            if row in integer_width and integer_width.get(other) == integer_width[row]:
                continue
            yield f"select {row} in ({other},{row})"
            yield f"select {row} between {other} and {row}"
        for other in ["'text'", "1", "'{}'::json", "'[]'::jsonb", "array[1]", "TRUE", "array[row(1)]"]:
            yield f"select {row} is distinct from {other}"
            yield f"select array_position(array[{row}],{other})"
        yield f"select {row} = 'text'"
        yield f"select {row} < 'text'"
        yield f"select coalesce({row},'text')"
        yield f"select ({row}).record_out"
        for doc in ["'{}'", "'[]'", "'oops'", "NULL", "'[]'::text", "'[]'::jsonb"]:
            for suffix in ["", "set"]:
                yield f"select jsonb_populate_record{suffix}({row},{doc},true)"
                if "::" in doc or (suffix == "set" and doc == "'oops'"):
                    yield f"select json_populate_record{suffix}({row},{doc},true)"
        for agg in ["array_agg(q)", "array_to_json(array_agg(q),true)", "json_agg(q)"]:
            yield f"with q(x) as (values({row})) select {agg} from q"
    for row in [records[2], records[3], records[10], records[11], records[14]]:
        yield f"select ({row}).f1"
    for row in [records[11], records[14]]:
        yield f"select ({row}).f2"


def matrix(conn, binary):
    import json
    import subprocess
    from collections import Counter
    from check_domain_production_pairs_cli import typed as batch_typed
    from check_initial_control_records_cli import prior
    from check_initial_relation_audit_cli import tier_result
    from check_postgresql_bootstrap_cli import fingerprint

    def batch(forms):
        result = subprocess.run([binary, "--postgres-typed"], input=";\n".join(q.removesuffix(";") for q in forms) + ";",
                                capture_output=True, text=True, check=True, timeout=60)
        document = json.loads(result.stdout)
        require(document["status"] == "typed" and not result.stderr, (forms, document))
        return document["statements"]

    queries = list(comparison_matrix())
    require(len(queries) == len(set(queries)) == 1077, "incomplete row comparison matrix")
    # Replay the same Parse/Describe observations against both spellings
    # in the compact catalog. Pin precisely the previously deferred subset.
    with TemporaryDirectory(prefix="sqlean-record-") as tmp:
        path = Path(tmp) / "compact.json"
        compact = batch_typed(binary, path, queries, {"tables": []})
        forms = [r["canonical"] for r in compact]
        again = batch_typed(binary, path, forms, {"tables": [], "rawModeVariables": []})
    selected, pending = [], []
    cache, counts = {}, Counter()
    for offset in range(0, len(queries), 24):
        part = queries[offset:offset+24]
        parsed = batch(part)
        rerendered = batch([item["canonical"] for item in parsed])
        for i, (query, item, replay) in enumerate(zip(part, parsed, rerendered, strict=True), offset):
            canonical, contract = item["canonical"], item["static"]
            require(replay["static"] == contract and replay["canonical"] == canonical, (query, item, replay))
            native = observe(conn, query, cache)
            require(observe(conn, canonical, cache) == native, (query, canonical, native))
            sqlstate = state(native)
            counts[sqlstate] += 1
            expected = {"profile": "sqlean-pg16-record-v0.1",
                        "status": "valid" if sqlstate == "00000" else "invalid"}
            if sqlstate != "00000":
                expected["code"] = "postgresql." + sqlstate
            check_tiers({"typed": tier_result(contract)}, expected, native, False, query)
            result = compact[i]["static"]
            if "controlRecord" in result:
                require(compact[i]["ast"] == again[i]["ast"] == item["ast"] and
                        forms[i] == again[i]["canonical"] == canonical and result == again[i]["static"],
                        ("compact record round trip", query))
                element, = item["ast"]["query"]["query"]["body"]["select"]["items"]
                rule = {"inList": "membership", "between": "bounds",
                        "distinctFrom": "distinct"}[element["expr"]["constructor"]]
                selected.append((query, canonical, fingerprint(item["ast"])))
                pending.append(prior(result, contract, rule, sqlstate))
    require(len(selected) == 564 and
            fingerprint(selected) == "74622ea79f09fb5cf74969c8d07e960cb4accd292b2d55c0a8cb293b380c0292" and
            fingerprint(pending) == "4258b2689ed034e03603c2aeb24a1637f199f2343d25c3aa0670a634af57c0fc",
            ("changed record comparisons", len(selected), fingerprint(selected), fingerprint(pending)))
    require(counts == {"00000": 154, "42883": 496, "42601": 248, "0A000": 113, "22P02": 59, "XX000": 7},
            counts)
    return len(queries)


def scoped(binary):
    with TemporaryDirectory(prefix="sqlean-record-") as tmp:
        explicit = Path(tmp) / "explicit.json"
        explicit.write_text('{"tables":[]}')
        for query, code in [
            ("SELECT ROW(1) IN (ROW(NULL),ROW('1'))", "record_comparison"),
            ("SELECT ROW(1)::record IN (SELECT 1)", "row_sublink"),
            ("SELECT ROW(1) IS DISTINCT FROM 1", "distinct_composite"),
            ("SELECT (ROW(1)).record_out", "composite_field"),
            ("SELECT array_position(ARRAY[ROW(1)],1,2)", "function_signature"),
            ("SELECT jsonb_populate_recordset(NULL::record,'bad',true)", "jsonpath_input"),
        ]:
            result, _ = typed(binary, query, explicit)
            if code == "function_signature":
                require(result["status"] == "invalid" and result["externalConditions"] and
                        result["expressionResolution"]["rule"] == "record" and
                        result["diagnostic"]["code"] == "postgresql.42883", (query, result))
            elif code in {"record_comparison", "distinct_composite"}:
                from check_initial_control_records_cli import prior
                rule, expected = ("membership", "00000") if code == "record_comparison" else ("distinct", "42883")
                fresh, _ = typed(binary, query)
                original = prior(result, fresh, rule, expected)
                require(original["diagnostic"]["code"] == code, (query, original))
            elif code == "row_sublink":
                # A subquery keeps the earlier scope derivation. Its
                # descriptor is independent of the closed row predicates.
                fresh, _ = typed(binary, query)
                proof = result["standaloneCalls"]
                require(result["status"] == "valid" and result["catalogUnchanged"] and
                        result["externalConditions"] and proof["rule"] == "query-scope" and
                        proof["priorDiagnostic"]["code"] == code and result["sqlOutputTypes"] == ["boolean"]
                        and result["outputColumns"] == fresh["outputColumns"], (query, result))
                rich = Path(tmp) / "rich.json"
                rich.write_text('{"tables":[{"name":"u","columns":[{"name":"id","type":"int"}]}]}')
                pending, _ = typed(binary, query, rich)
                require(pending["status"] == "unsupported" and pending["diagnostic"] == proof["priorDiagnostic"],
                        (query, pending))
            elif code in {"composite_field", "jsonpath_input"}:
                fresh, _ = typed(binary, query)
                require(result["status"] == fresh["status"] and result["externalConditions"] and
                        result["priorDiagnostic"]["code"] == code, (query, result))
                if code == "composite_field":
                    require(result["contextQuery"] == dict(rule="record-output", sqlstate=None) and
                            result["outputColumns"] == fresh["outputColumns"] ==
                            [dict(name="record_out", type="cstring", nullable=False)], (query, result))
                else:
                    require(result["contextQuery"] == dict(rule="record-analysis", sqlstate="42883") and
                            result["diagnostic"]["code"] == fresh["diagnostic"]["code"] == "postgresql.42883",
                            (query, result))
                rich = Path(tmp) / "rich.json"
                rich.write_text('{"tables":[{"name":"u","columns":[{"name":"id","type":"int"}]}]}')
                pending, _ = typed(binary, query, rich)
                require(pending["status"] == "unsupported" and pending["diagnostic"] == result["priorDiagnostic"],
                        (query, pending))
            else:
                require(result["status"] == "unsupported" and result["diagnostic"]["code"] == code, (query, result))


def controls(conn, binary):
    cache = {}
    cases = [(s, "00000", "valid") for s in VALID] + [(s, c, "invalid") for s, c in INVALID]
    cases.extend((s, c, "valid" if c == "00000" else "invalid") for s, c in SCOPED)
    for source, expected, status in cases:
        result, canonical = typed(binary, source)
        second, again = typed(binary, canonical)
        require(again == canonical and second == result and result["status"] == status, (source, result, second))
        for form in (source, canonical):
            native = observe(conn, form, cache)
            require(state(native) == expected, (form, native, expected))
            if (source, expected) in SCOPED:
                require(result["profile"] == "sqlean-pg16-query-scopes-v0.1", (source, result))
            answer = {"status": status, "profile": result["profile"]}
            if status == "invalid":
                answer["code"] = "postgresql." + expected
            check_tiers(public(binary, form, canonical, True), answer, native, True, form)
    return len(cases)


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with connection(args) as pg, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True,
            options="-c default_transaction_read_only=on") as conn:
        require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
        inventory(conn)
        count = controls(conn, args.binary)
        scoped(args.binary)
        comparisons = matrix(conn, args.binary)
    print(f"PASS: {len(SIGNATURES)} stock signatures and {count} controls, {comparisons} paired record probes")


if __name__ == "__main__":
    main()
