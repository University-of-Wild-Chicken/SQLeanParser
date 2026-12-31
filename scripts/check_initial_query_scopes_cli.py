#!/usr/bin/env python3
"""Check the fresh-catalog query scopes against PostgreSQL 16.15.

All source statements are hash-selected from reviewed static SELECT probes.
The server only receives Parse and Describe for these inputs. Metadata is read
separately from pg_proc. No source query is executed.
"""
import argparse
import ast
from collections import Counter
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE, ROOT
from check_initial_catalog_select_cli import direct
from check_initial_expressions_cli import typed
from check_initial_standalone_calls_cli import previous as previous_call
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

PROFILE = "sqlean-pg16-query-scopes-v0.1"

SOURCES = {
    "check_aggregate_cli.py": (
        (0, "be9f627584aee854"),
    ),
    "check_aggregate_levels_cli.py": (
        (1, "91e08c4badcdba7c"),
        (2, "09a6a6f37122fd78"),
        (3, "b121678e5c0e480b"),
        (4, "5c96c9f9ef0c5982"),
        (5, "528a49e7cc9640c1"),
    ),
    "check_concatenation_cli.py": (
        (6, "8f359780a0efb6ec"),
    ),
    "check_cte_contract_cli.py": (
        (7, "2ad27857efca490d"),
    ),
    "check_dialect_cli.py": (
        (8, "7708cf4ff5c3b946"),
    ),
    "check_distinct_on_cli.py": (
        (9, "57b18c45a5858b46"),
        (10, "702e57136f73088d"),
    ),
    "check_expression_windows_cli.py": (
        (11, "04c15cb1a79d9dd1"),
        (12, "7154bb49edbe7ad8"),
    ),
    "check_extended_types_cli.py": (
        (13, "388ae4432fb47707"),
    ),
    "check_grouping_cli.py": (
        (14, "55f7abd127f48fda"),
        (15, "4920c3b979a142bb"),
        (16, "557566364f8b9cea"),
        (17, "fba1bb4546ce9782"),
        (18, "c5b551f6d4dac3f2"),
    ),
    "check_industrial_cli.py": (
        (19, "35ad834c81e8adeb"),
    ),
    "check_initial_call_resolution_cli.py": (
        (20, "bd74659470653149"),
    ),
    "check_initial_describe_cli.py": (
        (21, "feaa3b61fd7c3c21"),
    ),
    "check_initial_pl_stock_relations_cli.py": (
        (22, "63ab1e2c62dffbad"),
        (23, "88849470985f668d"),
    ),
    "check_initial_system_relations_cli.py": (
        (24, "046906d1f4b44367"),
    ),
    "check_initial_utility_queries_cli.py": (
        (25, "2c662c794db8249d"),
        (26, "b329cb45ddd8c26d"),
    ),
    "check_lateral_cli.py": (
        (27, "446824ee0984d6d9"),
        (28, "3ddd0abf3bf8bab6"),
        (29, "c321f0d073a177b7"),
        (30, "9dcb9f0a79d7716e"),
    ),
    "check_quantified_subqueries_cli.py": (
        (31, "4ee57b4ec8f08e12"),
    ),
    "check_record_inputs_cli.py": (
        (32, "ed962db1fc27628e"),
        (33, "e01a74ccb67a4916"),
        (34, "f521817c2d7cdbc2"),
        (35, "6472522b354f07a8"),
        (36, "4cdcfdb91e13e785"),
    ),
    "check_recursive_projections_cli.py": (
        (37, "e01ed1d3db862ba0"),
    ),
    "check_row_in_subqueries_cli.py": (
        (38, "2293c75901be56bf"),
    ),
    "check_set_returning_cli.py": (
        (39, "a65a6624d532d6b0"),
        (40, "587bc86a8c186831"),
    ),
    "check_sql_source_bodies.py": (
        (41, "613dc4db6a8a28ad"),
    ),
    "check_stock_scalar_inputs_cli.py": (
        (42, "cedc1e68121c5cc2"),
        (43, "4f9b1594e689ac44"),
        (44, "5b9a95c829617139"),
        (45, "ef6a6963778e0760"),
    ),
    "check_structured_types_cli.py": (
        (46, "c31b8f1f5bc359f0"),
        (47, "4dbc81359d8dff22"),
    ),
    "check_subqueries_cli.py": (
        (48, "87c3bccbbf2aa0aa"),
        (49, "3758c5e1b25e26c2"),
        (50, "52297b495de7d5ca"),
    ),
    "check_table_call_projections_cli.py": (
        (51, "2f6da7c25c149916"),
    ),
    "check_table_functions_cli.py": (
        (52, "e34eabf96e321a57"),
    ),
    "check_window_cli.py": (
        (53, "0ad9647efb577405"),
    ),
}

CONTROLS = [
    "SELECT COUNT(*) FROM no_relation_scopes FOR SHARE",
    "SELECT row_number() OVER () FROM no_events FOR SHARE",
    "SELECT ARRAY(SELECT sum(r.n+l.n) FROM (VALUES (2)) r(n) GROUP BY l.n) FROM (VALUES(1)) l(n)",
    "SELECT (SELECT sum(t.x) FROM (VALUES (2)) t(z)) FROM (VALUES(3)) t(x)",
    "SELECT (SELECT sum(x) FROM (VALUES(1,2)) i(x,x)) FROM (VALUES(1)) o(x)",
    "SELECT (SELECT count(*) FILTER (WHERE b > 1) FROM (VALUES(2)) v(i) WHERE b=i) FROM (VALUES (1)) t(b)",
    "SELECT max((SELECT sum('not_int'::int) FROM (VALUES (1)) a(k)))",
    "SELECT (ROW(5,7,9)).row_to_json || 'row'::text",
    "WITH s AS (SELECT 3 AS y) SELECT m.y FROM s CROSS JOIN LATERAL (SELECT s.y) m",
    "SELECT CAST(2 AS NUMERIC(4,3)), sum(0) FILTER(WHERE false), 2 IN (3,4)",
    "SELECT DISTINCT ON (z) 7 AS z, 7 AS z",
    "SELECT DISTINCT ON (z) 7 AS z, 8 AS z",
    "SELECT dense_rank() OVER (ORDER BY rank() OVER (ORDER BY missing))",
    "SELECT JSON_ARRAYAGG(k ORDER BY k) OVER () FROM generate_series(2,3) k",
    "SELECT count(*) FROM (SELECT '[]'::json AS x) a GROUP BY x",
    "SELECT p AS z, q AS z FROM (VALUES (3,4)) v(p,q) GROUP BY CUBE(p,q) ORDER BY z",
    "SELECT p AS z, q AS z FROM (VALUES (3,4)) v(p,q) GROUP BY CUBE(z)",
    "SELECT p AS q FROM (VALUES (3,4)) v(p,q) GROUP BY CUBE(q)",
    "SELECT p AS q FROM (VALUES (3,4)) v(p,q) GROUP BY ROLLUP(4)",
    "WITH RECURSIVE loop(x) AS (SELECT 2 UNION ALL SELECT x FROM loop GROUP BY x) SELECT x FROM loop",
    "SELECT info FROM pg_catalog.pg_xact_commit_timestamp_origin(NULL) info",
    "WITH RECURSIVE t(n) AS (SELECT 1 UNION ALL SELECT n+2 FROM t WHERE n<7) SELECT n,max(n) FROM t",
    "SELECT table_schema IS NULL FROM information_schema.tables WHERE table_name='q'",
    "SELECT * FROM missing_generator((SELECT bad_attribute FROM pg_class))",
    "SELECT missing_field GROUP BY DEFAULT",
    "SELECT missing_field HAVING DEFAULT",
    "SELECT * FROM (VALUES(1)) a(x) CROSS JOIN LATERAL (SELECT sum(a.x) FROM (VALUES(1)) b(x) WHERE x=y) z",
    "SELECT * FROM (VALUES(1)) a(x) CROSS JOIN LATERAL (SELECT sum(a.x) FROM (VALUES(1)) b(x) LIMIT x) z",
    "SELECT * FROM (VALUES(1)) a(x) CROSS JOIN LATERAL (SELECT 1 FROM (VALUES(1)) b(y) LIMIT y) z",
    "SELECT * FROM (VALUES(1)) v(x) RIGHT JOIN generate_series(1,v.x) f ON true",
    "SELECT * FROM (VALUES(1)) v(x),LATERAL (SELECT ROW(x,2)) q",
    "SELECT 1 = ALL(SELECT src.k) FROM (SELECT 1 AS k) src",
    "SELECT ROW('x' COLLATE \"C\")::record IS DISTINCT FROM ROW('y' COLLATE \"POSIX\")::record",
    "SELECT ROW('x' COLLATE \"C\") IN (ROW('y' COLLATE \"POSIX\"))",
    "SELECT (ROW(1,NULL)).f2::int",
    "SELECT (ROW('bad',1)).f1::numeric",
    "SELECT ROW(2)::record IN (SELECT z FROM (VALUES (1)) AS v(z))",
    "SELECT ROW(TRUE)::record IS DISTINCT FROM ROW(1)::record",
    "SELECT ROW('3') IN (ROW(ARRAY[ROW(4)]),ROW(2))",
    "WITH RECURSIVE t(x) AS (SELECT 1 UNION ALL SELECT max(absent) FROM t) SELECT x FROM t",
    "SELECT (2,3) IN (SELECT k.x, 3) FROM (SELECT 2 AS x) k",
    "SELECT unnest(ARRAY[2],ARRAY[4],ARRAY[1])",
    "SELECT unnest(ARRAY[1,2,3]) AS n ORDER BY 1",
    "SELECT x,count(*) FROM unnest(ARRAY['a','b']) u(x) GROUP BY x || 'b'",
    "SELECT sum(n)+k FROM generate_series(1,2) a(k) CROSS JOIN generate_series(1,3) b(n)",
    "SELECT max(sum(i))+3 FROM generate_series(1,5) g(i)",
    "SELECT string_agg(x, ':') || 'z' FROM (VALUES ('b')) t(x) GROUP BY 1",
    "SELECT v FROM jsonb_array_elements(no_column->'k') AS v",
    "SELECT EXISTS (SELECT missing_col)",
    "SELECT 2 AS p,(SELECT p)",
    "SELECT generate_series(1,2) AS y,generate_series(2,4) AS y ORDER BY y",
    "SELECT * FROM ROWS FROM(generate_series(1,3),no_generator(9)) WITH ORDINALITY AS g(a,b,pos)",
    "SELECT x,(SELECT SUM((SELECT x))) FROM (VALUES(1)) a(x)",
    "SELECT sum(x),(SELECT SUM((SELECT x))) FROM (VALUES(1)) a(x)",
    "SELECT x,(SELECT SUM((SELECT x FROM (VALUES(1)) b(x)))) FROM (VALUES(1)) a(x)",
    "SELECT sum(x),(SELECT SUM((SELECT r.r FROM ROWS FROM(generate_series(1,3)) AS r))) FROM (VALUES(1)) a(x)",
    "SELECT sum(x),(SELECT SUM((SELECT r.r FROM ROWS FROM(unnest(ARRAY[1])) WITH ORDINALITY AS r))) FROM (VALUES(1)) a(x)",
]


def facts(conn):
    return conn.execute("""
        SELECT oid,proname,proargtypes::text,prorettype,proretset,proallargtypes,proargnames
        FROM pg_catalog.pg_proc WHERE pronamespace=11 AND proname IN
            ('unnest','generate_series','row_to_json','pg_event_trigger_dropped_objects',
             'pg_xact_commit_timestamp_origin','sum','count','string_agg','min','max',
             'avg','rank','dense_rank','row_number','json_agg')
        ORDER BY oid
    """).fetchall()


def compare(text, doc, native, tier):
    checked = tier == "checked"
    require(doc["profile"] == PROFILE and doc["externalConditions"] and
            doc["assurance"] == ("executable" if checked else "declarative"), (text, doc))
    if native["status"] == "prepare_error":
        require(doc["status"] == ("rejected" if checked else "invalid")
                and doc["diagnostic"]["code"] == "postgresql." + native["sqlstate"]
                and doc["refutation"] == "initial-query-scope" and doc["evidence"] == "none",
                (text, doc, native))
        return
    require(native["status"] == "described" and native["parameters"] == [] and doc["catalogUnchanged"]
            and doc["status"] == ("checked" if checked else "valid")
            and doc["evidence"] == ("checker-acceptance" if checked else "declarative-derivation"),
            (text, doc, native))
    columns = doc["outputColumns"]
    require(len(columns) == len(native["columns"]) and all(
        col["name"] == name and same_type(col["type"], typ)
        for col, (name, typ) in zip(columns, native["columns"])), (text, doc, native))


def digest(records):
    return hashlib.sha256(json.dumps(records, sort_keys=True).encode()).hexdigest()


def sources():
    rows = {}
    for file, entries in SOURCES.items():
        expected = dict((h, i) for i, h in entries)
        tree = ast.parse((ROOT / "scripts" / file).read_text())
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, str):
                # Some fixtures store several independent SELECTs together.
                # Only preselected fragments can enter the source list.
                for s in [node.value, *node.value.split(";")]:
                    text = s.strip()
                    key = hashlib.sha256(text.encode()).hexdigest()[:16]
                    if key in expected:
                        require(rows.setdefault(expected[key], text) == text, ("collision", file, key))
        require(all(i in rows for i in expected.values()), ("changed fixture", file, entries))
    result = [rows[i] for i in range(54)]
    require(len(set(result)) == 54 and
            digest(result) == "02d37897973528756f89f98620ab261d737233bc9382eecab47b8c393eb2b948",
            "Reviewed query scope inputs changed")
    return result


def other_control(sql, reply, native, tier):
    """Older profiles retain their own evidence and diagnostics."""
    status = reply["status"]
    if status == "unsupported":
        require(reply["evidence"] == "none", (sql, reply))
        return
    if native["status"] == "prepare_error":
        require(status == ("invalid" if tier == "contract" else "rejected") and
                reply["diagnostic"]["code"] == "postgresql." + native["sqlstate"], (sql, reply, native))
        return
    columns = reply.get("outputColumns", [])
    require(status == ("valid" if tier == "contract" else "checked") and
            not native["parameters"] and len(columns) == len(native["columns"]) and all(
                c["name"] == name and same_type(c["type"], typ)
                for c, (name, typ) in zip(columns, native["columns"])), (sql, reply, native))


def prior_explicit(rows, *, controls, before_obligations):
    # Only two range calls in each set gain a binding requirement. ROWS FROM
    # aliases cover the whole table, never just its first member.
    prefix = ["pg_catalog"] if controls else []
    common = dict(kind="select-application", status="conditional", stage="catalog-check",
                  profile="sqlean-pg16-select-obligations-v0.1", formalNames=[],
                  minimumResultFields=0, obligations=["visible-binding", "argument-coercions",
                                                      "result-type", "range-descriptor", "enclosing-query"])
    expected = {
        20: dict(common, path=prefix + ["pg_xact_commit_timestamp_origin"], site="range",
                 actualArity=1, arguments=[dict(name=None, input="unknown-null")],
                 bindingAlternatives=["routine", "type-conversion"], columnAliases=[], withOrdinality=False),
        (51 if controls else 52): dict(common, path=["generate_series"], site="function-table-member",
                                       actualArity=2, arguments=[dict(name=None, input="int4")] * 2,
                                       bindingAlternatives=["routine"]),
    }
    prior = [dict(row) for row in rows]
    for i, contract in expected.items():
        row = prior[i]
        require(row["status"] == "unsupported" and row["evidence"] == "none" and
                row["diagnostic"]["code"] == "table_function_descriptor", (i, row))
        if before_obligations:
            require("staticContract" not in row, (i, row))
        else:
            require(row.get("staticContract") == contract, (i, row, contract))
            del row["staticContract"]
    return prior


def check(conn, binary, explicit, before_obligations=False):
    require(conn.info.server_version == 160015, conn.info.server_version)
    stock = sources()
    metadata = facts(conn)
    size = len(metadata)
    require(size == 85 and
            digest(metadata) == "55df4f1c48e6753c3c26eb2b757aa6e2707661d3bfdac8763fdfa07905c6eeb6",
            ("Catalog facts changed", size, digest(metadata)))
    explicit.write_text('{"tables":[]}')
    cache, records, saved, checks, explicit_controls = {}, [], [], [], []
    decisions, controls = Counter(), Counter()
    for i, sql in enumerate(stock + CONTROLS):
        expected, canonical = typed(binary, sql)
        observations, snapshots = [], []
        for spelling in (sql, canonical):
            native = observe(conn, spelling, cache)
            require(native["status"] in ("described", "prepare_error"), (spelling, native))
            observations.append(native)
            current, replay = typed(binary, spelling)
            require(current == expected and canonical == replay, (spelling, current, expected, replay))
            snapshot, rendered = typed(binary, spelling, explicit)
            require(snapshot["profile"] != PROFILE and rendered == canonical, (spelling, snapshot))
            snapshots.append(previous_call(snapshot, native))
            for tier in ("contract", "checked"):
                answer = direct(binary, tier, spelling)
                if tier == "contract":
                    require(answer == current, (spelling, answer, current))
                if i < len(stock) or expected["profile"] == PROFILE:
                    compare(spelling, answer, native, tier)
                else:
                    require(answer["profile"] == current["profile"] and
                            (answer["status"] == "unsupported") == (current["status"] == "unsupported"),
                            (spelling, answer, current))
                    other_control(spelling, answer, native, tier)
        require(observations[0] == observations[1], (sql, canonical, observations))
        require(snapshots[0] == snapshots[1], (sql, canonical, snapshots))
        if i < len(stock):
            decisions[expected["status"]] += 1
            records.append([sql, canonical, observations[0]])
            saved.append(snapshots[0])
        else:
            explicit_controls.append(snapshots[0])
            key = expected["status"]
            if expected["profile"] != PROFILE and key != "unsupported":
                key = "existing_" + key
            controls[key] += 1
            checks.append([sql, canonical, observations[0], expected["profile"], expected["status"]])
    # The historical binary rendered five comma lists as explicit CROSS JOINs.
    if before_obligations:
        observed_sha = "643bad20448984dccad7833b63f977c335f589e5006a9b3acf3296875e38cc8e"
        controls_sha = "9befbdede41418086cecd5fb80e2dd6d3039eb27cfe08280783157b4c42e9da0"
    else:
        observed_sha = "7f43767a3fa0eceb67de1d8e691fa5642cd2e111e59a6debd14fe4b232a86881"
        controls_sha = "d888e808760272ac89532a8ed47e8bd4af7bc01fec42fa3a443f398a483a4f14"
    require(decisions == {"valid": 15, "invalid": 39} and digest(records) == observed_sha,
            ("Unexpected PostgreSQL decisions", decisions, digest(records)))
    # Recheck both complete prior reports after independently checking
    # only the four additional contracts. Keep the raw reports pinned too.
    old = prior_explicit(saved, controls=False, before_obligations=before_obligations)
    old_controls = prior_explicit(explicit_controls, controls=True, before_obligations=before_obligations)
    require(digest(old_controls) == "25ffc22f8106c460e3664256f92f4304a682bca39cc6c292db03ca894e37b8d4",
            ("Explicit control behavior changed", digest(old_controls)))
    missing = {0: ["a"], 23: ["undroppable_objs"], 53: ["events"]}
    kept = [(i, row) for i, row in enumerate(old) if i not in missing]
    require(digest(kept) == "c103e64e51889ac24c734882a23dd9602d3e9c66525ae056902c2fe8246713e1",
            ("Unrelated explicit catalog behavior changed", digest(kept)))
    for i, target in missing.items():
        row = saved[i]
        require(row["status"] == "invalid" and row["refutation"] == "select-dependency" and
                row["diagnostic"]["code"] == "select.missing_relation" and
                row["staticContract"]["missingRelation"] == target, (stock[i], row))
    lateral = saved[7]
    require(lateral["status"] == "valid" and lateral["profile"] == "sqlean-pg16-derived-query-v0.1" and
            lateral["evidence"] == "declarative-derivation" and lateral["catalogUnchanged"] is True and
            lateral["outputColumns"] == [{"name": "x", "type": "int32", "nullable": False}] and
            lateral["outputCollations"] == [None], ("Closed CTE scope", lateral))
    require(digest(old) == "8ae35d42c0d3ab3ba7a7001771a43c7cb3b1954ef3957f6d56919a96ad9a9e2a",
            ("Prior explicit catalog behavior changed", digest(old)))
    if not before_obligations:
        require(digest(saved) == "648f24ff34ffde5ab6f89f979e047a72e758fa5216791afa78920b47af9234dd" and
                digest(explicit_controls) == "a354ae88f1ac27f593f943dd38409b550a28953e93fbb588b4bf139e1667bc07",
                ("Explicit binding requirements changed", digest(saved), digest(explicit_controls)))
    require(controls == {"valid": 17, "invalid": 38, "existing_invalid": 2} and
            digest(checks) == controls_sha,
            ("Guard decisions changed", controls, digest(checks)))
    return dict(queries=dict(decisions), controls=dict(controls), spellings=2 * (len(records) + len(checks)),
                facts=size, facts_sha256=digest(metadata), observed_sha256=digest(records),
                explicit_sha256=digest(saved), controls_sha256=digest(checks))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--before-obligations", action="store_true")
    args = parser.parse_args()
    binary_sha = hashlib.sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, connection(args, utc=True) as pg, psycopg.connect(
            host=pg[pg.index("-h") + 1], user=pg[pg.index("-U") + 1], dbname="postgres",
            autocommit=True, options="-c default_transaction_read_only=on") as conn:
        report = check(conn, args.binary, Path(tmp) / "empty.json", args.before_obligations)
    require(binary_sha == hashlib.sha256(args.binary.read_bytes()).hexdigest(), "Binary changed")
    print(json.dumps(dict(binary_sha256=binary_sha, **report), sort_keys=True))


if __name__ == "__main__":
    main()
