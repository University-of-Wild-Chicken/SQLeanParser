#!/usr/bin/env python3
"""Replay fresh range, composite and domain transitions on disposable PostgreSQL 16.15."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_domain_definitions_cli import DOMAIN_ROWS, projection
from check_initial_administration_cli import created_type
from check_initial_definitions_cli import typed
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance
from check_type_definitions_cli import predicate


# Every source and canonical rendering is approved before running the first
# transition. Each tuple records its expected initial SQLSTATE, independent of
# the explicit inventories used by the other type-definition gates.
CASES = [
    ('composite', "CREATE TYPE c AS (v numeric(5,'2'))", '00000'),
    ('composite', "CREATE TYPE c AS (v numeric(5,'-2'))", '00000'),
    ('composite', 'CREATE TYPE c AS (v numeric(5,1+1))', '42601'),
    ('composite', "CREATE TYPE c AS (v numeric(0,'2'))", '22023'),
    ('composite', 'CREATE TYPE c AS (title varchar(12) COLLATE "C",other text COLLATE app.test0)', '3F000'),
    ('composite', 'CREATE TYPE c AS (a text COLLATE "C",a integer)', '42701'),
    ('composite', 'CREATE TYPE c AS (a integer COLLATE "C")', '42804'),
    ('composite', "CREATE TYPE t AS (v numeric(5,'2'))", '00000'),
    ('composite', 'CREATE TYPE comp AS (a integer,b numeric(8,3),c varchar(3) COLLATE pg_catalog."C",d text)', '00000'),
    ('composite', 'CREATE TYPE c AS (a int, b int COLLATE "C")', '42804'),
    ('composite', 'CREATE TYPE typed AS (a varchar(19) COLLATE "C", b numeric(13,5), c text COLLATE "POSIX")', '00000'),
    ('composite', 'CREATE TYPE c AS (a varchar(2) COLLATE "C", b int COLLATE absent)', '42704'),
    ('composite', 'CREATE TYPE c AS (a numeric(5,1+1), a varchar(3))', '42701'),
    ('composite', 'CREATE TYPE c AS (a text COLLATE public.absent)', '42704'),
    ('composite', 'CREATE TYPE c AS (a varchar(3) COLLATE pg_catalog."POSIX")', '00000'),
    ('composite', 'CREATE TYPE c AS (a numeric(9,\'-2\') COLLATE "C")', '42804'),
    ('composite', 'CREATE TYPE c AS (x text COLLATE "C",x numeric(0,\'2\'))', '42701'),
    ('composite', 'CREATE TYPE c AS (a integer COLLATE "C", a text)', '42701'),
    ('composite', 'CREATE TYPE c AS (a varchar(3) COLLATE pg_catalog."C", b json)', '00000'),
    ('domain', 'CREATE DOMAIN box int[2][3]', '00000'),
    ('domain', 'CREATE DOMAIN box setof int array[5]', '00000'),
    ('domain', 'CREATE DOMAIN box numeric(4,2)[1]', '00000'),
    ('domain', 'CREATE DOMAIN box int CHECK (value > 0) CHECK (value < 20)', '00000'),
    ('domain', 'CREATE DOMAIN box int CONSTRAINT a CHECK (value > 0) CONSTRAINT a CHECK (value < 20)', '42710'),
    ('domain', 'CREATE DOMAIN box int NULL NULL', '00000'),
    ('domain', 'CREATE DOMAIN box int NOT NULL NULL', '42601'),
    ('domain', 'CREATE DOMAIN box int DEFAULT NULL DEFAULT 1', '42601'),
    ('domain', 'CREATE DOMAIN box text COLLATE "C"', '00000'),
    ('domain', 'CREATE DOMAIN box int COLLATE "C"', '42804'),
    ('domain', 'CREATE DOMAIN box int GENERATED ALWAYS AS (3) STORED', 'XX000'),
    ('domain', 'CREATE DOMAIN box int PRIMARY KEY', '42601'),
    ('domain', 'CREATE DOMAIN box int UNIQUE', '42601'),
    ('domain', 'CREATE DOMAIN box int CHECK(value>0) NO INHERIT', '42P17'),
    ('domain', 'ALTER DOMAIN pg_catalog.int4 DROP NOT NULL', '42809'),
    ('domain', 'CREATE DOMAIN box AS int DEFAULT 7', '00000'),
    ('domain', 'CREATE DOMAIN public.circle AS numeric(7,2) NOT NULL', '00000'),
    ('domain', 'CREATE DOMAIN polygon AS varchar(3) COLLATE "C"', '00000'),
    ('domain', 'CREATE DOMAIN public.box AS text COLLATE "POSIX"', '00000'),
    ('domain', 'CREATE DOMAIN box AS box', '00000'),
    ('domain', 'CREATE DOMAIN public.path AS public.box', '42704'),
    ('domain', 'CREATE DOMAIN nested_box AS box[]', '00000'),
    ('domain', 'CREATE DOMAIN public.lseg AS int NOT NULL NULL', '42601'),
    ('domain', 'CREATE DOMAIN box AS int CHECK (value > 0) CHECK (value > 0)', '00000'),
    ('duplicate', 'CREATE TYPE absent AS (x int,x text)', '42701'),
    ('duplicate', 'CREATE TYPE dup AS (a int, a int)', '42701'),
    ('duplicate', 'CREATE TYPE dup AS (a invalid_type, a int)', '42701'),
    ('duplicate', 'CREATE TYPE dup AS (a serial, a date)', '42701'),
    ('duplicate', 'CREATE TYPE dup AS (a pg_class, a pg_class)', '42701'),
    ('range', 'CREATE TYPE r AS RANGE (subtype=text, canonical=f)', '42P17'),
    ('range', 'CREATE TYPE r AS RANGE(subtype=varchar,subtype_opclass=text_ops)', '00000'),
    ('range', 'CREATE TYPE r AS RANGE(subtype=varchar)', '00000'),
    ('range', 'CREATE TYPE r AS RANGE(subtype=integer,multirange_type_name=later.m,subtype_diff=diff)', '3F000'),
    ('range', 'CREATE TYPE r AS RANGE(subtype=integer,subtype=text)', '42601'),
    ('range', 'CREATE TYPE r AS RANGE(subtype=json)', '42704'),
    ('range', 'CREATE TYPE r AS RANGE(subtype=int4,subtype_opclass=text_ops)', '42804'),
    ('range', 'CREATE TYPE r AS RANGE(subtype=text,subtype_opclass=missing)', '42704'),
    ('range', 'CREATE TYPE r AS RANGE(subtype=text,collation=missing)', '42704'),
    ('range', 'CREATE TYPE r AS RANGE(subtype=int4,canonical=canonical)', '42P17'),
    ('range', 'CREATE TYPE r AS RANGE(subtype=int4,subtype_diff=missing)', '42883'),
    ('range', 'CREATE TYPE r AS RANGE(subtype=int4,subtype_diff=diff)', '42883'),
    ('range', 'CREATE TYPE blocked.r AS RANGE(subtype=int4)', '3F000'),
    ('range', 'CREATE TYPE r AS RANGE(subtype=character varying)', '00000'),
    ('range', 'CREATE TYPE public.words AS RANGE (subtype=varchar, subtype_opclass=pg_catalog.varchar_pattern_ops, collation="C")', '00000'),
    ('range', 'CREATE TYPE amounts AS RANGE (subtype=integer, subtype_opclass=oid_ops)', '00000'),
    ('range', 'CREATE TYPE nums AS RANGE (subtype=text, subtype_opclass=bpchar_ops)', '00000'),
    ('range', 'CREATE TYPE x AS RANGE (subtype=text, subtype_opclass=oid_ops)', '42804'),
    ('range', 'CREATE TYPE x AS RANGE (subtype=integer, subtype_opclass=missing,canonical=f)', '42704'),
    ('range', 'CREATE TYPE x AS RANGE (subtype=integer, subtype_opclass=public.not_visible)', '42704'),
    ('range', 'CREATE TYPE x AS RANGE (subtype=integer, subtype=text, subtype_diff=not_present)', '42601'),
    ('range', 'CREATE TYPE x AS RANGE (subtype=integer, canonical=f, collation="C")', '42809'),
    ('range', 'CREATE TYPE fresh AS RANGE (subtype=varchar, canonical=normalize_range)', '42P17'),
    ('range', 'CREATE TYPE r AS RANGE(subtype=integer, subtype_opclass=pg_catalog.varchar_ops)', '42804'),
    ('range', 'CREATE TYPE r AS RANGE(subtype=integer, subtype_opclass=pg_catalog.array_ops)', '42804'),
    ('range', 'CREATE TYPE r AS RANGE(subtype=text, subtype_opclass=text_pattern_ops)', '00000'),
    ('range', 'CREATE TYPE r AS RANGE(subtype=int, subtype_opclass=pg_catalog.bool_ops)', '42804'),
    ('range', 'CREATE TYPE r AS RANGE(subtype=int, collation=missing)', '42809'),
    ('range', 'CREATE TYPE r AS RANGE(subtype=integer, subtype_diff=pg_catalog.nosuch)', '42883'),
    ('range', 'CREATE TYPE r AS RANGE(subtype=integer, subtype_diff=pg_catalog.float8mi)', '42883'),
]
ADDITIONAL = [
    'CREATE TYPE r AS RANGE (subtype=int,subtype_diff=pg_temp.no_such)',
    'CREATE TYPE r AS RANGE (subtype=time)',
    'CREATE TYPE r AS RANGE (subtype=int,subtype_diff=pg_catalog.int4eq)',
    'CREATE TYPE r AS RANGE (subtype=time,canonical=f)',
    'CREATE TYPE pg_catalog.c AS (t polygon)',
    'CREATE TYPE c AS (f text COLLATE information_schema.unknown)',
    'CREATE DOMAIN public.line AS box CHECK (area(VALUE)>0)',
    'CREATE DOMAIN pg_catalog.box AS text CHECK (VALUE IS NOT NULL)',
    'CREATE DOMAIN pg_catalog.nosuch AS int DEFAULT 2',
]
REVIEWED = "2405f9cebbee6cf88c5dea3c6a47206607d84a79c48ee4b99e44d2c6cda84955"
NATIVE = "bc9c40252a89310f0590305bb479fcd789fed7e667040135485e7f19e82c5fe8"
PROFILES = {"range": "sqlean-pg16-initial-administration-v0.1", "composite": "sqlean-pg16-initial-administration-v0.1",
            "duplicate": "sqlean-pg16-initial-catalog-v0.1", "domain": "sqlean-pg16-domain-definitions-v0.1"}


def initial(conn):
    require(conn.info.server_version == 160015 and conn.autocommit and conn.execute("""
        SELECT current_user='sqlean_test' AND current_database()='postgres'
          AND current_schemas(true)='{pg_catalog,public}'::name[]
          AND current_setting('server_encoding')='UTF8'
          AND current_setting('allow_system_table_mods')='off'
          AND NOT EXISTS(TABLE pg_event_trigger)
          AND NOT EXISTS(SELECT FROM pg_type WHERE typnamespace='public'::regnamespace)
          AND NOT EXISTS(SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
          AND NOT EXISTS(SELECT FROM pg_class WHERE relnamespace='public'::regnamespace)
          AND (SELECT typtype FROM pg_type WHERE oid='pg_catalog.int4'::regtype)='b'
        """).fetchone() == (True,), "unexpected type or namespace inventory")
    tree = (ROOT / "SQLean/InitialCatalog/TypeCreation.lean").read_text().split(
        "private def btreeClasses", 1)[1].split("where", 1)[0]
    classes = [(int(oid), stem + "_ops", int(typ), not flag) for oid, stem, typ, flag in
               re.findall(r'cls (\d+) "([^"]+)" (\d+)( false)?', tree)]
    actual = conn.execute("""
        SELECT oid,opcname,opcintype,opcdefault FROM pg_opclass WHERE opcmethod=403
        AND opcnamespace='pg_catalog'::regnamespace ORDER BY opcname COLLATE "C"
        """).fetchall()
    require(len(classes) == 44 and classes == actual, "btree class inventory")
    casts = conn.execute("""
        SELECT castsource,casttarget FROM pg_cast WHERE castmethod='b' AND castcontext='i'
          AND castsource IN (21,23,20,700,701,790,1082,1700,25,1007,1043,114)
          AND casttarget IN (SELECT opcintype FROM pg_opclass WHERE opcmethod=403) ORDER BY 1,2
        """).fetchall()
    temporal = conn.execute("""
        SELECT castsource,casttarget FROM pg_cast WHERE castmethod='b' AND castcontext='i'
          AND castsource IN (1114,1184)
          AND casttarget IN (SELECT opcintype FROM pg_opclass WHERE opcmethod=403) ORDER BY 1,2
        """).fetchall()
    require(not temporal, "unexpected binary compatible timestamp btree inputs")
    require(casts == [(23, 26), (25, 1042), (1043, 25), (1043, 1042)], "binary compatible btree inputs")
    require(conn.execute("""
        SELECT oid,typname,typcategory,typispreferred,typcollation FROM pg_type
          WHERE oid IN (25,114,1043) ORDER BY oid
        """).fetchall() == [(25, "text", "S", True, 100), (114, "json", "U", False, 0),
                             (1043, "varchar", "S", False, 100)], "range subtype facts")
    shapes = conn.execute("""
        SELECT t.typname, t.oid, a.oid
        FROM pg_type t JOIN pg_type a ON a.oid=t.typarray AND a.typelem=t.oid
        WHERE t.typnamespace='pg_catalog'::regnamespace AND a.typnamespace=t.typnamespace
          AND t.typcategory='G' AND t.typtype='b' AND a.typtype='b'
          AND a.typname='_'||t.typname AND t.typcollation=0 AND a.typcollation=0
          AND has_type_privilege(t.oid,'USAGE') AND has_type_privilege(a.oid,'USAGE')
        ORDER BY t.oid
        """).fetchall()
    require(shapes == [("point", 600, 1017), ("lseg", 601, 1018), ("path", 602, 1019), ("box", 603, 1020),
                       ("polygon", 604, 1027), ("line", 628, 629), ("circle", 718, 719)], "geometry inventory")


def composite(conn):
    (name, array, fields), = conn.execute("""
        SELECT t.typname, ar.typname,
          (SELECT jsonb_agg(jsonb_build_object('name',a.attname,'oid',a.atttypid::int,
                                               'modifier',a.atttypmod,'collation',a.attcollation::int)
                            ORDER BY a.attnum)
           FROM pg_attribute a WHERE a.attrelid=r.oid AND a.attnum>0 AND NOT a.attisdropped)
        FROM pg_type t JOIN pg_class r ON t.typrelid=r.oid AND r.reltype=t.oid
        JOIN pg_type ar ON ar.oid=t.typarray AND ar.typelem=t.oid AND ar.typnamespace=t.typnamespace
        WHERE t.typtype='c' AND r.relkind='c' AND t.typnamespace='public'::regnamespace
          AND r.relnamespace=t.typnamespace
        """).fetchall()
    return {"composite": dict(name=name, arrayName=array, attributes=fields)}


def observe(conn, kind, statement):
    import psycopg
    with conn.transaction(force_rollback=True):
        conn.execute("SET LOCAL statement_timeout='3s'")
        try:
            conn.execute(statement, prepare=False)
        except psycopg.Error as exc:
            return exc.sqlstate, None
        if kind == "domain":
            (rows,), = conn.execute(DOMAIN_ROWS).fetchall()
            row, = rows
            if row["id"]["name"] == "box":
                require(conn.execute("""
                    SELECT to_regtype('box')::oid=603 AND to_regtype('public.box')::oid<>603
                       AND to_regtype('box[]')::oid=1020 AND to_regtype('public.box[]')::oid<>1020
                    """).fetchone() == (True,), "public domain hid the geometric built-in")
            return "00000", rows
        if kind == "range":
            return "00000", created_type(conn, "CreateRangeStmt")
        require(kind == "composite", statement)
        return "00000", composite(conn)


def compare(result, kind, expected, record, checked=False):
    status = ("checked" if checked else "valid") if expected == "00000" else ("rejected" if checked else "invalid")
    require(result["profile"] == PROFILES[kind] and result["status"] == status, (kind, expected, result))
    if expected != "00000":
        require(result["diagnostic"]["code"] == "postgresql." + expected
                and "initialAdministration" not in result and "outputDomainState" not in result, result)
        return
    require(result["evidence"] == ("checker-acceptance" if checked else "declarative-derivation"), result)
    if kind != "domain":
        require(result["initialAdministration"] == {"typeCreation": {"created": record}}, (result, record))
        return
    state = result["outputDomainState"]
    definition, = state["domains"]
    names = {c["name"] for c in definition["constraints"]}
    row, = record
    normalized = dict(row, checks=[(n, v, predicate(p) if n in names else p) for n, v, p in row["checks"]])
    require(projection(state) == [normalized], (projection(state), normalized))
    if row["id"]["name"] == "box":
        for name in ("box", "_box"):
            require({t["id"]["schema"] for t in state["types"] if t["id"]["name"] == name}
                    == {"pg_catalog", "public"}, "domain and base must retain distinct namespaces")


def review(binary):
    pairs = [(kind, sql, typed(binary, sql)[1], state) for kind, sql, state in CASES]
    require(len(pairs) == len(set(pairs)) == 78 and digest(encoded(pairs)) == REVIEWED,
            "changed type transition controls or renderings")
    return pairs


def replay(conn, pairs):
    initial(conn)
    outcomes = []
    for kind, sql, rendering, expected in pairs:
        a, b = [observe(conn, kind, form) for form in (sql, rendering)]
        require(a == b and a[0] == expected, (sql, a, b, expected))
        outcomes.append(a)
    initial(conn)
    require(digest(encoded(outcomes)) == NATIVE, "changed native type rows or first errors")
    return outcomes


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    inputs = [args.binary, args.local_bin / "postgres"]
    hashes = [digest(p.read_bytes()) for p in inputs]
    pairs = review(args.binary)
    with connection(args, utc=True) as pg, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True) as conn:
        native = replay(conn, pairs)
    with TemporaryDirectory() as tmp:
        explicit = Path(tmp) / "empty.json"
        explicit.write_text('{"tables":[]}')
        for (kind, sql, rendering, expected), (_, row) in zip(pairs, native, strict=True):
            for form in (sql, rendering):
                result, canon = typed(args.binary, form)
                require(canon == rendering, ("rendering", sql))
                compare(result, kind, expected, row)
                for tier in ("contract", "checked"):
                    compare(assurance(args.binary, form, tier), kind, expected, row, tier == "checked")
                supplied = typed(args.binary, form, explicit)[0]
                from check_initial_standalone_ddl_cli import previous as before_ddl
                supplied = before_ddl(supplied, result, form)
                if kind == "duplicate":
                    require(supplied["status"] == "invalid" and expected == "42701" and
                            supplied["diagnostic"]["code"] == "composite.duplicate" and
                            supplied["refutation"] == "all-composite-catalogs" and
                            supplied["staticContract"]["resolution"] == "catalog-independent-refutation",
                            (form, supplied))
                elif kind == "range" and sql.count("subtype=") == 2:
                    require(supplied["status"] == "invalid" and expected == "42601" and
                            supplied["diagnostic"]["code"] == "structured_type.shape" and
                            supplied["refutation"] == "type-definition" and
                            supplied["staticContract"]["resolution"] == "type-definition", (form, supplied))
                elif kind == "domain" and sql.endswith((" STORED", " PRIMARY KEY", " UNIQUE", " NO INHERIT")):
                    issue = "generated" if sql.endswith(" STORED") else (
                        "inheritance" if sql.endswith(" NO INHERIT") else "key")
                    require(supplied["status"] == "invalid" and
                            supplied["diagnostic"]["code"] == "domain." + issue and
                            supplied["refutation"] == "all-domain-catalogs" and
                            supplied["staticContract"]["clauseSqlstate"] == expected, (form, supplied))
                elif kind in ("range", "composite"):
                    from check_type_transitions_cli import stock_report
                    stock_report(supplied, expected, row)
                elif sql.startswith("CREATE DOMAIN "):
                    require(supplied["externalConditions"] and supplied["status"] == result["status"] and
                            (supplied["domainTransition"]["sqlstate"] or "00000") == expected, supplied)
                    if expected != "00000":
                        require(supplied["diagnostic"]["code"] == "postgresql." + expected, supplied)
                else:
                    require(supplied["status"] == "unsupported",
                            ("explicit catalog inherited fresh assumptions", form))
        # Recheck these formerly deferred probes against their paired
        # PG16.15 outcomes in the type-input and domain replays.
        from check_initial_type_inputs_cli import EXPECTED, check_control
        for sql in ADDITIONAL:
            check_control(args.binary, sql, EXPECTED[sql])
    require([digest(p.read_bytes()) for p in inputs] == hashes, "binary changed during replay")
    counts = dict(Counter(code for code, _ in native))
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in inputs}, "refusing to overwrite inputs")
        report = {"binarySha256": hashes[0], "postgresSha256": hashes[1], "serverVersion": 160015,
                  "counts": counts, "pairs": pairs, "observations": native,
                  "reviewedSha256": REVIEWED, "nativeSha256": NATIVE}
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Passed {len(pairs)} paired fresh type transitions against PostgreSQL 16.15 {counts}")


if __name__ == "__main__":
    main()
