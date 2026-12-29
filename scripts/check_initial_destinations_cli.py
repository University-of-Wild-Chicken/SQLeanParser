#!/usr/bin/env python3
"""Compare fresh CTAS, EXPLAIN and SELECT INTO against a disposable PG16.15."""

import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_materialization_transitions_cli as transitions
from check_assurance_cli import EXE
from check_initial_definitions_cli import typed
from check_initial_transfer_cli import EMPTY, FIELDS, PROFILE, REGISTRATION_PROFILE, RELATION, VIEW_PROFILE
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


# Pin the source, canonical spelling and expected SQLSTATE before executing
# either spelling. Every destination is initially unoccupied. EXECUTE names
# have no entry in the session, so no prepared body can run.
CASES = [
    ('plan', 'EXPLAIN CREATE TABLE ct_copy (v,v) AS VALUES (1,2)', '00000'),
    ('reject', 'EXPLAIN ANALYZE CREATE TABLE ct_copy (v,v) AS VALUES (1,2)', '42701'),
    ('plan', 'EXPLAIN ANALYZE SELECT INTO blank', '00000'),
    ('reject', 'CREATE TABLE blank AS SELECT FOR UPDATE OF missing', '42P01'),
    ('reject', 'CREATE TABLE blank AS WITH x AS (SELECT), x AS (SELECT) SELECT', '42712'),
    ('reject', 'CREATE TABLE blank AS WITH x(a) AS (SELECT) SELECT', '42P10'),
    ('reject', 'CREATE TABLE blank AS SELECT LIMIT -1', '2201W'),
    ('reject', 'CREATE TABLE blank AS SELECT UNION ALL SELECT FOR UPDATE', '0A000'),
    ('reject', "CREATE TABLE outside_ct AS SELECT '(1,2),(1,2)'::line", '22P02'),
    ('reject', "CREATE TABLE outside_ct AS SELECT '1,1,-1'::circle", '22P02'),
    ('reject', "CREATE TABLE outside_ct AS SELECT '192.0.2.17/24'::cidr", '22P02'),
    ('reject', "CREATE TABLE outside_ct AS SELECT '5:8:5,4'::pg_snapshot", '22P02'),
    ('reject', "CREATE TABLE outside_ct AS SELECT '8:10:10'::txid_snapshot", '22P02'),
    ('reject', "CREATE TABLE outside_ct AS SELECT 'bad'::pg_lsn", '22P02'),
    ('reject', "CREATE TABLE outside_ct AS SELECT '42749'::int2vector", '22003'),
    ('reject', "CREATE TABLE outside_ct AS SELECT 'bad'::int4range", '22P02'),
    ('reject', "CREATE TABLE outside_ct AS SELECT '[2024-03-01,2024-02-29)'::daterange", '22000'),
    ('reject', "CREATE TABLE outside_ct AS SELECT '(2024-05-30 10:11:12,2024-05-01 00:00:00)'::tsrange", '22000'),
    ('reject', "CREATE TABLE outside_ct AS SELECT 'not_visible_sq_type'::regtype", '42704'),
    ('reject', "CREATE TABLE outside_ct AS SELECT '1,1,1'::circle AS ctid", '42701'),
    ('reject', 'CREATE TABLE q AS SELECT 9/0 AS n WHERE false', '22012'),
    ('reject', 'CREATE TABLE q AS SELECT 9/0 AS n LIMIT 0', '22012'),
    ('reject', 'CREATE TABLE q AS SELECT 9/0 AS n OFFSET 1', '22012'),
    ('reject', 'CREATE MATERIALIZED VIEW m AS SELECT (1 + 1)::unknown AS unsupported', '42846'),
    ('reject', 'CREATE TABLE q AS SELECT oid, oid FROM pg_class', '42701'),
    ('created', 'CREATE TABLE q AS SELECT i FROM generate_series(1, 3, 0) i WHERE 1 = 2', '00000'),
    ('reject', 'CREATE TABLE q AS SELECT i FROM generate_series(1, 3, 0) i WHERE i = 2', '22023'),
    ('created', 'CREATE TABLE q AS SELECT i FROM generate_series(1, 3) i ORDER BY i', '00000'),
    ('plan', 'EXPLAIN CREATE TABLE q AS SELECT 7 / 1', '00000'),
    ('reject', 'EXPLAIN CREATE TABLE q AS SELECT 9 / 0 WHERE false', '22012'),
    ('reject', 'EXPLAIN CREATE TABLE q AS SELECT 9 / 0 LIMIT 0', '22012'),
    ('reject', 'EXPLAIN CREATE TABLE q AS SELECT 2147483648 / 0', '22012'),
    ('reject', 'EXPLAIN CREATE TABLE plain AS SELECT badexpr', '42703'),
    ('reject', 'EXPLAIN CREATE TABLE missing_schema.plain AS SELECT', '3F000'),
    ('register', "CREATE TABLE bad AS SELECT 't'::char(2) AS c UNION ALL SELECT 'hi'::char(3) WITH NO DATA", '00000'),
    ('register', 'CREATE TABLE bad AS SELECT 1::bit(2) AS b UNION ALL SELECT 1::bit(3) WITH NO DATA', '00000'),
    ('reject', 'CREATE TABLE bad (ctid) AS SELECT 1 AS x', '42701'),
    ('created', 'CREATE TABLE arith AS SELECT 1+2 AS n', '00000'),
    ('absent', 'CREATE TABLE pg_temp.dst AS EXECUTE select1', '26000'),
    ('absent', 'CREATE TABLE pg_temp.dst ON COMMIT PRESERVE ROWS AS EXECUTE select1', '26000'),
    ('reject', 'CREATE MATERIALIZED VIEW pg_temp.dst USING heap AS SELECT 1', '42501'),
    ('reject', 'EXPLAIN CREATE TEMP TABLE app.dst USING bad AS SELECT 1', '3F000'),
    ('plan', 'EXPLAIN CREATE MATERIALIZED VIEW dst USING bad AS SELECT 1', '00000'),
    ('reject', 'EXPLAIN CREATE UNLOGGED MATERIALIZED VIEW dst AS SELECT 1', '0A000'),
    ('reject', 'EXPLAIN CREATE TABLE IF NOT EXISTS app.as_select1 USING bad AS SELECT 1', '3F000'),
    ('plan', 'EXPLAIN (ANALYZE,COSTS OFF) CREATE MATERIALIZED VIEW dst USING heap AS SELECT 1 AS val', '00000'),
    ('plan', 'EXPLAIN SELECT 1 INTO TEMP dst', '00000'),
    ('created', 'SELECT 1 AS "a.b" INTO postgres.public.made', '00000'),
    ('created', 'SELECT 2 AS x INTO pg_temp.made', '00000'),
    ('reject', 'SELECT 1 AS x INTO otherdb.public.made', '0A000'),
    ('reject', "CREATE TABLE bad_line AS SELECT '(0,0),(0.00,0.0)'::pg_catalog.line", '22P02'),
    ('reject', "CREATE TABLE bad_circle AS SELECT '-2,4,-0.01'::circle WITH NO DATA", '22P02'),
    ('reject', "CREATE TABLE bad_net AS SELECT '198.51.100.8/28'::cidr", '22P02'),
    ('reject', "CREATE TABLE bad_snap AS SELECT '5:8:6,5'::pg_snapshot", '22P02'),
    ('reject', "CREATE TABLE bad_snap AS SELECT '(1,2)'::point AS p, '5:8:4'::pg_snapshot AS s", '22P02'),
    ('reject', "CREATE TABLE bad_snap AS SELECT '9:8:'::txid_snapshot", '22P02'),
    ('reject', "CREATE TABLE bad_snap AS SELECT '9:10:11'::txid_snapshot", '22P02'),
    ('reject', "CREATE TABLE bad_lsn AS SELECT 'ABCDEF'::pg_lsn", '22P02'),
    ('reject', "CREATE TABLE bad_vec AS SELECT '1 -32769'::int2vector", '22003'),
    ('reject', "CREATE TABLE bad_vec AS SELECT '4294967296'::oidvector", '22003'),
    ('reject', "CREATE TABLE bad_range AS SELECT '[90,10)'::int8range", '22000'),
    ('reject', "CREATE TABLE bad_range AS SELECT '[2024-02-29,2024-02-28]'::daterange", '22000'),
    ('reject', "CREATE TABLE bad_range AS SELECT '[1999-12-31 23:59:59,1999-12-31 23:59:58]'::tsrange", '22000'),
    ('reject', "CREATE TABLE bad_type AS SELECT 'missing_local_kind'::pg_catalog.regtype", '42704'),
    ('reject', 'CREATE TABLE bad_name (xmax) AS SELECT 1', '42701'),
    ('reject', "CREATE TABLE bad_name AS SELECT '4,5,1'::circle AS tableoid", '42701'),
    ('reject', 'CREATE TABLE duplicate_fields AS SELECT oid AS alias, relname AS alias FROM pg_catalog.pg_class', '42701'),
    ('reject', 'CREATE TABLE repeated AS WITH a AS (SELECT 1),a AS (SELECT 2) SELECT', '42712'),
    ('reject', 'CREATE TABLE excessive AS WITH a(x,y) AS (SELECT 1) SELECT', '42P10'),
    ('reject', 'CREATE TABLE lock_target AS SELECT FOR SHARE OF absent', '42P01'),
    ('reject', 'CREATE TABLE lock_union AS SELECT INTERSECT SELECT FOR SHARE', '0A000'),
    ('reject', 'CREATE TABLE neg AS SELECT LIMIT -2', '2201W'),
    ('reject', 'CREATE TABLE zerostep AS SELECT v FROM generate_series(1,4,0) v WHERE 1=1', '22023'),
    ('reject', 'CREATE TABLE zerostep AS SELECT v FROM generate_series(1,4,0) v WHERE 5>v', '22023'),
    ('created', 'CREATE TABLE skipped AS SELECT v FROM generate_series(1,4,0) v WHERE 1>2', '00000'),
    ('created', 'CREATE TABLE sums AS SELECT 12-19 AS n', '00000'),
    ('created', 'CREATE MATERIALIZED VIEW results AS SELECT 8*12 AS product', '00000'),
    ('created', 'CREATE TABLE quotients AS SELECT 23/4 AS n', '00000'),
    ('created', 'CREATE TABLE residues AS SELECT 23%4 AS n', '00000'),
    ('reject', 'CREATE MATERIALIZED VIEW bad AS SELECT 10/0 WHERE true LIMIT 1', '22012'),
    ('reject', 'EXPLAIN CREATE TABLE bad AS SELECT 9223372036854775807/0 OFFSET 2', '22012'),
    ('reject', 'EXPLAIN ANALYZE CREATE MATERIALIZED VIEW bad USING missing_am AS SELECT 1', '42704'),
    ('plan', 'EXPLAIN (FORMAT JSON) CREATE TABLE dst (a,a) AS VALUES (4,5),(6,7)', '00000'),
    ('plan', 'EXPLAIN ANALYZE SELECT 7 AS count INTO public.dst', '00000'),
    ('plan', 'EXPLAIN (ANALYZE, TIMING OFF) SELECT 9 AS n INTO TEMP dst', '00000'),
    ('plan', 'EXPLAIN CREATE TABLE good AS SELECT 0/2 AS n', '00000'),
    ('absent', 'CREATE TABLE pg_temp.target AS EXECUTE not_created', '26000'),
    ('created', 'SELECT 42 AS result INTO TABLE postgres.public.dst', '00000'),
    ('reject', 'SELECT 42 AS result INTO TABLE elsewhere.public.dst', '0A000'),
    ('register', "CREATE TABLE mixed AS SELECT 'xy'::char(2) AS c, 7::bit(3) AS b UNION ALL SELECT 'abcdef'::char(6), 1::bit(1) WITH NO DATA", '00000'),
]
ADDITIONAL = [
    "CREATE TABLE no_claim AS SELECT '5:8:5,5'::pg_snapshot",
    "CREATE TABLE no_claim AS SELECT 'timestamp'::regtype",
    "CREATE TABLE no_claim AS SELECT 'made.up'::regtype",
    "CREATE TABLE no_claim AS SELECT '127.1/24'::cidr",
    "CREATE TABLE no_claim AS SELECT '[2023-02-29,2023-02-01)'::daterange",
    'CREATE TABLE no_claim AS SELECT 2147483647+1 AS n',
    'CREATE TABLE no_claim AS SELECT 2/0 WHERE (1 = 2)',
    'CREATE TABLE no_claim AS SELECT i FROM generate_series(1,3,0) i WHERE i%2=1',
    "CREATE TABLE no_claim AS SELECT 'x'::char(2) UNION ALL SELECT 'y'::char(2) WITH NO DATA",
    'EXPLAIN CREATE TABLE no_claim AS SELECT 1/0 WHERE (1 = 2)',
    'EXPLAIN ANALYZE CREATE TABLE no_claim AS SELECT random()',
]
REVIEWED = "41e0f59db5d7cea476b9ce1877a80ef1f47cb02c95a3f19aee70dabe8d69f14e"
NATIVE = "dd684b6e4660e0845738ea247a479a5e04323b3c494598509731b14973dd3b88"


def reviewed(binary):
    pairs = [(k, q, typed(binary, q)[1], code) for k, q, code in CASES]
    require(len(pairs) == len(set(pairs)) == 90 and digest(encoded(pairs)) == REVIEWED,
            "changed destination or rendering")
    return pairs


def initial(conn):
    require(conn.autocommit and conn.info.server_version == 160015 and
            conn.execute(EMPTY).fetchone() == (True,) and conn.execute("""
        SELECT current_schemas(true)='{pg_catalog,public}'::name[]
          AND current_setting('default_tablespace')=''
          AND current_setting('temp_tablespaces')=''
          AND NOT EXISTS (TABLE pg_event_trigger)
          AND NOT EXISTS (TABLE pg_prepared_statements)
          AND NOT EXISTS (SELECT FROM pg_type WHERE typnamespace='public'::regnamespace)
          AND NOT EXISTS (SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
          AND NOT EXISTS (SELECT FROM pg_namespace WHERE nspname IN ('app','missing_schema'))
          AND NOT EXISTS (SELECT FROM pg_am WHERE amname IN ('bad','missing_am'))
          AND (SELECT dattablespace FROM pg_database WHERE datname=current_database())=1663
        """, prepare=False).fetchone() == (True,), "unexpected destination catalog or prepared registry")


def created(conn, registration):
    import psycopg
    row, = conn.execute(RELATION).fetchall()
    oid, ns, temp, name, kind, persistence, populated, owner, method, space, opts, composite, array = row
    require((temp and persistence == 't') or (ns == 'public' and persistence == 'p'), row)
    require(kind in ('m', 'r') and not opts and composite == name and array == '_' + name and
            owner == 'sqlean_test' and method == 'heap' and space == 0 and populated, row)
    if registration:
        require(kind == 'r' and not temp, row)
        fields = conn.execute("""
            SELECT a.attname,t.typname,a.atttypmod,c.collname,NOT a.attnotnull
            FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid
            LEFT JOIN pg_collation c ON c.oid=a.attcollation
            WHERE a.attrelid=%s AND a.attnum>0 AND NOT a.attisdropped ORDER BY a.attnum
            """, (oid,)).fetchall()
        require(fields and all(mod == -1 for _, _, mod, _, _ in fields), fields)
        columns = [dict(name=n, sqlType=t, collation=c, nullable=b) for n, t, _, c, b in fields]
        return dict(schema=ns, name=name, kind=kind, owner=owner, accessMethod=method,
                    tablespace=space, arrayType=array, columns=columns)
    # Align the physical backend number only after checking pg_my_temp_schema().
    target = dict(name=name, schema="pg_temp_3" if temp else ns)
    placement = dict(**target, persistence=persistence, accessMethod=method, tablespace=space,
                     options=opts, onCommit=None)
    columns = [dict(name=n, type=t, nullable=nullable, collation=coll)
               for n, t, nullable, coll in conn.execute(FIELDS, (oid,))]
    table = psycopg.sql.Identifier(ns, name)
    if columns:
        query = psycopg.sql.SQL("SELECT * FROM {}").format(table)
        rows = [[str(value) for value in record] for record in conn.execute(query)]
    else:
        count, = conn.execute(psycopg.sql.SQL("SELECT count(*) FROM {}").format(table)).fetchone()
        rows = [[]] * count
    return dict(id=target, kind=kind, columns=columns, rows=rows, owner=owner,
                populated=populated, placement=placement)


def observe(conn, kind, statement):
    import psycopg
    with conn.transaction(force_rollback=True):
        conn.execute("SET LOCAL statement_timeout='3s'")
        try:
            cursor = conn.execute(statement, prepare=False)
        except psycopg.Error as exc:
            return exc.sqlstate, exc.diag.source_function, None
        plan = None
        if kind == "plan":
            field, = cursor.description
            require(field.name == "QUERY PLAN" and field.type_code in (25, 114), statement)
            plan = "text" if field.type_code == 25 else "json"
            if "ANALYZE" not in statement:
                require(conn.execute(EMPTY).fetchone() == (True,), ("plan created destination", statement))
                return "00000", plan, None
        return "00000", plan, created(conn, kind == "register")


def replay(conn, pairs):
    initial(conn)
    records = []
    for k, source, canonical, code in pairs:
        a, b = [observe(conn, k, form) for form in (source, canonical)]
        require(a == b and a[0] == code, (source, a, b, code))
        records.append(a)
    initial(conn)
    require(digest(encoded(records)) == NATIVE, "changed native destination, first error or plan")
    return records


def compare(result, kind, observation, checked=False):
    code, detail, native = observation
    valid = code == "00000"
    status = ("checked" if checked else "valid") if valid else ("rejected" if checked else "invalid")
    profile = {"register": REGISTRATION_PROFILE, "absent": VIEW_PROFILE,
               "plan": "sqlean-pg16-explain-v0.1"}.get(kind, PROFILE)
    require(result["status"] == status and result["profile"] == profile, (kind, code, result))
    state = result.get("outputMaterializationState")
    placement = result.get("outputTablePlacement")
    if not valid:
        require(result["diagnostic"]["code"] == "postgresql." + code and
                state is None and placement is None and "materializationRegistration" not in result, result)
        return
    require(result["evidence"] == ("checker-acceptance" if checked else "declarative-derivation"), result)
    if kind == "plan":
        require(result["outputColumns"] == [dict(name="QUERY PLAN", type=detail, nullable=False)] and
                result["outputCollations"] == ["default" if detail == "text" else None] and
                result["catalogUnchanged"] == (native is None), result)
        if native is None:
            require(state is None and placement is None, "plain plan claimed a destination")
            return
    else:
        require(result["outputColumns"] == [] and not result.get("catalogUnchanged"), result)
    if kind == "register":
        require(result["materializationRegistration"] == native and state is None and placement is None,
                (native, result))
        return
    store, = state["stores"]
    target = native["id"]
    array = {**target, "name": "_" + target["name"]}
    require(state["types"] == [target, array] and state["closedNames"] == [target["name"]] and
            state["actor"] == native["owner"] and placement == native["placement"], (native, result))
    require(all(store[key] == native[key] for key in ("id", "columns", "owner", "populated", "rows")) and
            (store["definition"] is not None) == (native["kind"] == "m"), (store, native))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    inputs = [args.binary, args.local_bin / "postgres"]
    hashes = [digest(p.read_bytes()) for p in inputs]
    pairs = reviewed(args.binary)
    with connection(args, utc=True) as pg, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
            autocommit=True, prepare_threshold=None) as conn:
        records = replay(conn, pairs)
    with TemporaryDirectory() as tmp:
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        for index, ((kind, source, canonical, state), observation) in enumerate(zip(pairs, records, strict=True)):
            for form in (source, canonical):
                result, rendering = typed(args.binary, form)
                require(rendering == canonical, ("unstable rendering", form))
                compare(result, kind, observation)
                for tier in ("contract", "checked"):
                    compare(assurance(args.binary, form, tier), kind, observation, tier == "checked")
                compact = typed(args.binary, form, empty)[0]
                from check_initial_standalone_ddl_cli import previous as before_ddl
                compact = before_ddl(compact, result, form)
                if index in {1, *range(3, 20), 23, 24, 36, *range(50, 72)}:
                    from check_initial_standalone_destinations_cli import confirm
                    compact = confirm(compact, result)
                if index in {20, 21, 22, 25, 26, 27, 34, 35, 37, *range(72, 80), 89}:
                    compact = transitions.confirm(compact, state)
                if index in {0, 2, 28, 38, 39, 40, 42, 45, 46, 48, *range(82, 87)}:
                    from check_schema_materialization_cli import check_decision
                    info = compact["destinationCreation"]
                    require(info.get("state") == result.get("outputMaterializationState") and
                            info.get("placement") == result.get("outputTablePlacement"), (form, info))
                    compact = check_decision(compact, state)
                require(compact["status"] == "unsupported",
                        ("explicit catalog inherited fresh assumptions", form))
        from check_initial_destination_analysis_cli import CASES as analyzed
        states = dict(analyzed)
        for source in ADDITIONAL:
            result, rendering = typed(args.binary, source)
            code = states[source]
            require(result == typed(args.binary, rendering)[0] and
                    (result["status"] == "valid" if code == "00000" else result["status"] == "invalid" and
                     result["diagnostic"]["code"] == "postgresql." + code), (source, result))
    require([digest(p.read_bytes()) for p in inputs] == hashes, "changed binary during replay")
    counts = dict(Counter(code for code, _, _ in records))
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in inputs}, "refusing to overwrite inputs")
        report = {"binarySha256": hashes[0], "postgresSha256": hashes[1], "serverVersion": 160015,
                  "counts": counts, "pairs": pairs, "observations": records,
                  "reviewedSha256": REVIEWED, "nativeSha256": NATIVE}
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Passed {len(records)} paired PostgreSQL 16.15 destinations and {len(ADDITIONAL)} additional decisions {counts}")


if __name__ == "__main__":
    main()
