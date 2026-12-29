#!/usr/bin/env python3
"""Recheck stock call selection, argument conversion and result descriptions.

Only catalog metadata is queried. The reviewed SELECT controls go through
Parse/Describe without execution, including calls naming WAL and object APIs.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from audit_initial_catalog_inputs import TSQUERY_INPUTS
from check_assurance_cli import EXE, EXIT_CODES
from check_initial_expressions_cli import typed
from check_initial_functions_cli import MODULE, render, signatures
from check_initial_standalone_calls_cli import (
    JSON_CALLS, TO_CHAR_CALLS, check_direct_json, check_direct_to_char, check_tsquery, compare as compare_call,
)
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require, strict_json

PROFILE = "sqlean-pg16-initial-call-resolution-v0.1"
OBSERVED_SHA256 = "9ae43ba253226d74366b0aa32804f8645b6f50bd437a92d7b2d7af3cda03c4b8"
STOCK_SHA256 = "5c57daeba6dfc3d1b63f15b8da3987580913e91ff369013843e1d0a0560fa19c"

# One witness per reviewed source query. The native state and result metadata
# must agree on the original spelling and on the independently reparsed SQL.
CONTROLS = [
    ("SELECT sum(NULL)", "42725"),
    ("SELECT * FROM generate_series(1::smallint,2::smallint)", "42725"),
    ("SELECT json_strip_nulls('invalid')", "22P02"),
    ("SELECT has_parameter_privilege(123,'set')", "42883"),
    ("SELECT xpath('/', '<unclosed>')", "2200N"),
    ("SELECT to_json('untyped')", "42804"),
    ("SELECT pg_catalog.amvalidate('08')", "22P02"),
    ("SELECT pg_catalog.mxid_age('09'::xid)", "22P02"),
    ("SELECT * FROM pg_catalog.pg_xact_status('0123456789'::xid8)", "22P02"),
    ("SELECT pg_replication_origin_advance('r','XY/1')", "22P02"),
    ("SELECT pg_replication_origin_advance('r','1/123456789')", "22P02"),
    ("SELECT pg_replication_origin_progress(1, false)", "42883"),
    ("SELECT pg_current_wal_lsn(1)", "42883"),
    ("SELECT * FROM pg_xact_commit_timestamp_origin(NULL) t(a,b,c)", "42P10"),
    ("SELECT y FROM pg_xact_commit_timestamp_origin(NULL) t", "42703"),
    ("select polygon('1,2')", "00000"),
    ("select parse_ident(foo=>1)", "42883"),
    ("select '4'::money * '86e544fa58'", "22003"),
    ("select '0/15'::inet, 'bad'::regtype", "42704"),
    ("select 'x'::regtype(8)", "42601"),
    ("select '1/00'::inet where false", "00000"),
    ("select '1:2:3:4:5:6:7:8'::inet", "00000"),
    ("select 'x'::money(2)", "42601"),
    ("select '0/15'::inet + 2::float4", "42883"),
    ("select '1/00'::inet as x order by 2", "42P10"),
    ("select 'z'::macaddr8 from (values (1)) t(k)", "22P02"),
    ("select makeaclitem('sqlean_test'::regrole, 'sqlean_test'::regrole,'SELECT',true)", "00000"),
    ("select point(1,2) <@ polygon(circle(point(3,4),6))", "00000"),
    ("select point(1,2) <<@@ polygon(circle(point(3,no_column),6))", "42703"),
    ("SELECT '(0,0)trailing'::tid", "00000"),
    ("SELECT '(0,)'::tid", "00000"),
    ("SELECT 4::float8 % '5'", "42883"),
    ("SELECT '1,2'::oidvector", "22P02"),
    ("SELECT '1a'::int2vector", "22P02"),
    ("SELECT 'no_such_type'::regtype", "42704"),
    ("SELECT date_trunc('x',NULL)", "42725"),
    ("SELECT to_char(NULL,NULL)", "42725"),
    ("SELECT timestamptz(NULL::date,NULL)", "42725"),
    ("SELECT range_minus(int4range(1,2),int8range(1,2))", "42883"),
    ("SELECT array_sample(ARRAY[1],2::bigint)", "42883"),
    ("SELECT hashint4extended(1,1::numeric)", "42883"),
    ("SELECT lo_open(0,true)", "42883"),
    ("SELECT pg_lsn(TRUE)", "42883"),
    ("SELECT tsquery('a <-> (b')", "42601"),
    ("SELECT tsquery('a <16385> b')", "22023"),
    ("SELECT * FROM missing_fn(x := missing, x := 1)", "42703"),
    ("SELECT * FROM sin('bad') AS t(h int)", "22P02"),
    ("SELECT * FROM array_in('{1,2,3}','missing_type'::regtype,-1)", "42704"),
]

# Perturb the qualified names, types, error order, lexemes and aliases.
VARIANTS = [
    ("SELECT sum(DISTINCT 'x')", "42725"),
    ("SELECT '0001'::oid", "00000"),
    ("SELECT '07'::xid8", "00000"),
    ("SELECT '0777'::xid", "00000"),
    ("SELECT '08'::oid, 'bad'::regtype", "22P02"),
    ("SELECT '1,2'::polygon", "00000"),
    ("SELECT '(1,2)'::polygon", "00000"),
    ("SELECT '5'::money * '1e309xyz'", "22003"),
    ("SELECT null::float4 % 'bad'", "42883"),
    ("SELECT date_trunc(NULL::varchar,'15')", "42725"),
    ("SELECT to_char('abc',NULL::char)", "42725"),
    ("SELECT parse_ident(missing_arg=>2)", "42883"),
    ("SELECT pg_current_wal_lsn('bad'::regtype)", "42704"),
    ("SELECT pg_last_wal_receive_lsn(1,2)", "42883"),
    ("SELECT pg_is_in_recovery(TRUE)", "42883"),
    ("SELECT * FROM pg_xact_commit_timestamp_origin('08') t(a,b,c)", "22P02"),
    ("SELECT * FROM pg_xact_commit_timestamp_origin('0123') t(a,b,c)", "42P10"),
    ("SELECT pg_replication_origin_advance(1,'bad')", "42883"),
    ("SELECT pg_catalog.amvalidate(TRUE)", "42883"),
    ("SELECT * FROM pg_catalog.generate_series(NULL::smallint,NULL::smallint)", "42725"),
    ("SELECT range_minus(int8range(1,2),numrange(1,2))", "42883"),
    ("SELECT * FROM sin('1e999xyz') AS t(h int)", "22003"),
    ("SELECT '9a'::int2vector", "22P02"),
    ("SELECT pg_catalog.to_jsonb('word')", "42804"),
    ("SELECT pg_catalog.xpath('x','<root>')", "2200N"),
    ("SELECT '2001:db8:1234:0000:ffff:0001:0002:0004'::inet AS address WHERE TRUE ORDER BY 1", "00000"),
    ("SELECT '1/15'::inet AS address WHERE FALSE ORDER BY 1", "00000"),
    ("SELECT '(123,0)trailing'::pg_catalog.tid AS id", "00000"),
    ("SELECT pg_catalog.point(9,15) <@ pg_catalog.polygon(pg_catalog.circle(pg_catalog.point(10,20),5)) AS contained", "00000"),
    ("SELECT makeaclitem('pg_monitor'::regrole,'sqlean_test'::regrole,'UPDATE',false) AS permission", "00000"),
    ("SELECT parse_ident(strict=>1)", "42883"),
    # Known OIDs filter candidates before contextual conversion. Explicit
    # argument casts are analyzed first, even behind an untyped literal.
    ("SELECT hashint4extended('bad',TRUE)", "42883"),
    ("SELECT hashint4extended('bad','missing'::regtype)", "42704"),
    ("SELECT hashint4extended('bad','08'::xid)", "22P02"),
]

# Positive and negative controls that must bypass this profile.
OTHER = [
    ("SELECT hashint4extended('bad',1)", "22P02"),
    ("SELECT 1::smallint % 'bad'", "22P02"),
    ("SELECT '0'::money * '1e308xyz'", "22P02"),
    ("SELECT '0/15'::inet + 2::float8", "42883"),
    ("SELECT '1/17'::inet + 2::float4", "22P02"),
    ("SELECT * FROM pg_xact_commit_timestamp_origin(NULL) WITH ORDINALITY t(a,b,c)", "00000"),
    ("SELECT t FROM pg_xact_commit_timestamp_origin(NULL) t", "00000"),
    ("SELECT w FROM pg_xact_commit_timestamp_origin(NULL) t(w)", "00000"),
    ("SELECT pg_replication_origin_advance('x','0000000A/000000FF')", "00000"),
    ("SELECT pg_catalog.amvalidate('0x10')", "00000"),
    ("SELECT pg_catalog.amvalidate(1::smallint)", "00000"),
    ("SELECT pg_catalog.amvalidate(NULL)", "00000"),
    ("SELECT array_sample(ARRAY[1],1::int2)", "00000"),
    ("SELECT 'a'::public.regtype", "42704"),
    ("SELECT pg_catalog.polygon('23,456') AS shape FROM absent_table", "42P01"),
    ("SELECT missing_fn(foo=>x) FROM (VALUES(1)) t(x)", "42883"),
    ("SELECT absent.pg_current_wal_lsn(1)", "3F000"),
    ("SELECT pg_catalog.to_jsonb(t.k) FROM (VALUES(1)) t(k)", "00000"),
]


def digest(value):
    return hashlib.sha256(json.dumps(value).encode()).hexdigest()


def stock(conn):
    require(conn.info.server_version == 160015, conn.info.server_version)
    inventory = list(signatures(conn))
    require(render(inventory) == MODULE.read_text(), "Stock signature inventory changed")
    names = [
        "date_trunc", "to_char", "to_json", "to_jsonb", "timestamptz", "range_minus",
        "array_sample", "pg_lsn", "parse_ident", "polygon", "pg_current_wal_lsn",
        "generate_series", "xpath", "pg_xact_commit_timestamp_origin", "pg_xact_status",
        "mxid_age", "point", "circle", "makeaclitem", "sum", "tsquery",
        "pg_current_wal_flush_lsn", "pg_current_wal_insert_lsn", "pg_last_wal_receive_lsn",
        "pg_last_wal_replay_lsn", "pg_is_in_recovery",
    ]
    rows = conn.execute("""
        SELECT proname, oid, proargtypes::text, proretset, prorettype, pronargdefaults,
               provariadic, proargnames FROM pg_proc
         WHERE pronamespace='pg_catalog'::regnamespace AND proname=ANY(%s)
         ORDER BY proname, oid
    """, (names,)).fetchall()
    domain = [16, 20, 21, 23, 25, 26, 28, 114, 142, 700, 701, 1042, 1043, 1700, 3220, 3802, 5069]
    edges = conn.execute("""
        SELECT castsource, casttarget FROM pg_cast
         WHERE castcontext='i' AND castsource=ANY(%s) AND casttarget=ANY(%s) ORDER BY 1,2
    """, (domain, domain)).fetchall()
    operators = conn.execute("""
        SELECT oprname, oprleft, oprright, oprresult FROM pg_operator
         WHERE oprnamespace='pg_catalog'::regnamespace AND
           ((oprname='*' AND oprleft=790) OR (oprname='+' AND oprleft=869)
            OR (oprname='%' AND oprleft IN (700,701,1700))
            OR (oprname='<@' AND oprleft=600)) ORDER BY 1,2,3
    """).fetchall()
    require(digest([rows, edges, operators]) == STOCK_SHA256, "Call or operator resolution facts changed")
    return len(inventory)


def direct(binary, tier, sql, schema=None):
    extra = ["--schema", schema] if schema else []
    result = subprocess.run([binary, "--assurance", tier, *extra], input=sql, text=True,
                            capture_output=True, timeout=30)
    report = strict_json(result.stdout)
    require(not result.stderr and result.returncode == EXIT_CODES[report["status"]], (sql, result))
    return report


def compare(text, answer, native, tier):
    require(answer["profile"] == PROFILE and answer.get("externalConditions"), (text, answer))
    checked = tier == "checked"
    require(answer["assurance"] == ("executable" if checked else "declarative"), (text, answer))
    if native["status"] == "prepare_error":
        require(answer["status"] == ("rejected" if checked else "invalid") and
                answer["diagnostic"]["code"] == "postgresql." + native["sqlstate"] and
                answer["refutation"] == "initial-call-resolution" and answer["evidence"] == "none",
                (text, native, answer))
        return
    require(answer["status"] == ("checked" if checked else "valid") and answer["catalogUnchanged"] and
            answer["evidence"] == ("checker-acceptance" if checked else "declarative-derivation"),
            (text, native, answer))
    cols = answer["outputColumns"]
    require(len(cols) == len(native["columns"]) and all(
        c["name"] == name and same_type(c["type"], typ)
        for c, (name, typ) in zip(cols, native["columns"])), (text, native, answer))
    require(answer["outputCollations"] == [None] * len(cols), (text, answer))


def check(conn, binary, explicit):
    controls = CONTROLS + VARIANTS
    cases = controls + OTHER
    require(len(controls) == 82 and len(cases) == len(set(q for q, _ in cases)) == 100, len(cases))
    explicit.write_text('{"tables":[]}')
    cache = {}
    observed = []
    inquiry_rejections = 0
    notation_rejections = 0
    literal_rejections = 0
    json_rejections = 0
    format_rejections = 0
    for sql, code in cases:
        first, canonical = typed(binary, sql)
        pair = []
        for text in (sql, canonical):
            native = observe(conn, text, cache)
            if code == "00000":
                require(native["status"] == "described" and native["parameters"] == [], (text, native))
            else:
                require(native == {"status": "prepare_error", "sqlstate": code}, (text, native))
            current, again = typed(binary, text)
            require(current == first and again == canonical, (sql, canonical, first, current))
            pair.append(native)
            if sql in JSON_CALLS:
                supplied, rerendered = typed(binary, text, explicit)
                require(current == supplied and rerendered == canonical, (text, current, supplied))
                for schema in (None, explicit):
                    check_direct_json(current, native, direct(binary, "contract", text, schema),
                                      direct(binary, "checked", text, schema))
                if (sql, code) in controls:
                    require(code == "42804", (sql, code))
                    json_rejections += 1
                continue
            if (sql, code) in OTHER:
                require(current["profile"] != PROFILE, (text, current))
                if sql == "SELECT absent.pg_current_wal_lsn(1)":
                    # The missing namespace rules out both binding alternatives.
                    for tier, status in (("contract", "invalid"), ("checked", "rejected")):
                        report = direct(binary, tier, text, explicit)
                        proof = report["expressionResolution"]
                        require(report["status"] == status and report["externalConditions"] and
                                report["diagnostic"]["code"] == "postgresql." + native["sqlstate"] and
                                proof["rule"] == "schema" and proof["name"] == "absent" and
                                proof["priorDiagnostic"]["code"] == "function_signature" and
                                report["staticContract"]["path"] == ["absent", "pg_current_wal_lsn"],
                                (text, report))
                continue
            supplied, rerendered = typed(binary, text, explicit)
            require(supplied["profile"] != PROFILE and rerendered == canonical, (text, supplied))
            if sql in TO_CHAR_CALLS:
                require(current == supplied and code == "42725", (text, current, supplied))
                for schema in (None, explicit):
                    check_direct_to_char(sql, current, native, direct(binary, "contract", text, schema),
                                         direct(binary, "checked", text, schema))
                format_rejections += 1
                continue
            if sql in TSQUERY_INPUTS:
                # The literal conversion itself rejects both spellings with
                # the native SQLSTATE, independent of stock call assumptions.
                require(current == supplied, (text, current, supplied))
                for schema in (None, explicit):
                    check_tsquery(sql, current, native, direct(binary, "contract", text, schema),
                                  direct(binary, "checked", text, schema))
                literal_rejections += 1
                continue
            if sql == "SELECT has_parameter_privilege(123,'set')":
                # The two-argument form requires a text parameter name.
                # The stock overloads alone rule out the integer argument.
                require(native == {"status": "prepare_error", "sqlstate": "42883"}, native)
                for tier, status in (("contract", "invalid"), ("checked", "rejected")):
                    report = direct(binary, tier, text, explicit)
                    require(report["profile"] == "sqlean-pg16-privilege-inquiry-v0.1" and
                            report["status"] == status and report["externalConditions"] and
                            report["diagnostic"]["code"] == "postgresql." + native["sqlstate"] and
                            "procedureOid" not in report and (tier != "contract" or supplied == report),
                            (text, report))
                inquiry_rejections += 1
            elif sql == "SELECT * FROM missing_fn(x := missing, x := 1)":
                # The missing column fails first on the fresh database.
                # Repeating x independently rules out any successful binding.
                require(native == {"status": "prepare_error", "sqlstate": "42703"}, native)
                for tier, status in (("contract", "invalid"), ("checked", "rejected")):
                    report = direct(binary, tier, text, explicit)
                    require(report["profile"] == "sqlean-pg16-stock-call-inputs-v0.1" and
                            report["status"] == status and report["evidence"] == "none" and
                            report["diagnostic"]["code"] == "select.range_argument_order" and
                            report["refutation"] == "range-argument-order" and
                            (tier != "contract" or report == supplied), (text, report))
                notation_rejections += 1
            else:
                compare_call(supplied, native)
                require(supplied["standaloneCalls"]["rule"] == "overload", (text, supplied))
            for tier in ("contract", "checked"):
                answer = direct(binary, tier, text)
                if tier == "contract":
                    require(answer == current, (text, current, answer))
                compare(text, answer, native, tier)
        require(pair[0] == pair[1], (sql, canonical, pair))
        observed.append((sql, canonical, pair[0]))
    require(digest(observed) == OBSERVED_SHA256, ("Canonical or native facts changed", digest(observed)))
    require(inquiry_rejections == notation_rejections == 2, (inquiry_rejections, notation_rejections))
    require(literal_rejections == 2 * len(TSQUERY_INPUTS), literal_rejections)
    require(json_rejections == 4, json_rejections)
    require(format_rejections == 2 * len(TO_CHAR_CALLS) == 4, format_rejections)
    valid = sum(code == "00000" for _, code in controls)
    return dict(inputs=len(CONTROLS), variants=len(VARIANTS), guards=len(OTHER), valid=valid,
                invalid=len(controls) - valid, native_spellings=len(observed) * 2,
                conditional_calls=(len(controls) * 2 - inquiry_rejections - notation_rejections
                                   - literal_rejections - json_rejections - format_rejections),
                literal_rejections=literal_rejections, direct_json_rejections=json_rejections,
                direct_to_char_rejections=format_rejections,
                explicit_notation_rejections=notation_rejections,
                explicit_inquiry_rejections=inquiry_rejections, observed_sha256=digest(observed))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    binary_sha = hashlib.sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, connection(args) as pg, psycopg.connect(
            host=pg[pg.index("-h") + 1], user=pg[pg.index("-U") + 1], dbname="postgres",
            autocommit=True, options="-c default_transaction_read_only=on") as conn:
        signatures_count = stock(conn)
        result = check(conn, args.binary, Path(tmp) / "empty.json")
    require(binary_sha == hashlib.sha256(args.binary.read_bytes()).hexdigest(), "Binary changed")
    print(json.dumps(dict(binary_sha256=binary_sha, stock_sha256=STOCK_SHA256,
                          unique_signatures=signatures_count, **result), sort_keys=True))


if __name__ == "__main__":
    main()
