#!/usr/bin/env python3
"""Check supplied aggregate scopes and positional pg_catalog signatures using Parse and Describe."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from audit_application_contracts import observe
from check_assurance_cli import EXE, EXIT_CODES, ROOT
from check_initial_expressions_cli import typed
from check_initial_relation_audit_cli import check_decision, check_tiers, tier_result
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import COMMIT, require
from check_vendored_postgresql_cli import collect

PROFILE = "sqlean-pg16-supplied-analysis-v0.1"
EXPLAIN = "sqlean-pg16-explain-v0.1"
BASIC = "sqlean-basic-select-v0.37"
COERCIONS = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-28-catalog-coercions/vendored-call-evidence.json"
COERCIONS_SHA256 = "eb65ef87eb29e3b1ff7e7f1bdb8d2e34fefccacf29f59e595574b14aa3da544c"
# One location per distinct upstream SQL string. The native commands below
# never execute the replication, large object or session functions.
SOURCES = {
    "contrib/amcheck/sql/check_heap.sql": [60],
    "contrib/lo/sql/lo.sql": [8, 9, 13, 14, 38, 39, 40, 44, 49, 64],
    "contrib/pg_stat_statements/sql/select.sql": [145, 150],
    "contrib/pg_walinspect/sql/oldextversions.sql": [17, 20, 36],
    "contrib/pg_walinspect/sql/pg_walinspect.sql": [14, 76, 78, 84, 87],
    "contrib/test_decoding/sql/ddl.sql": [4, 8, 16, 21, 23, 139, 163],
    "contrib/test_decoding/sql/decoding_in_xact.sql": [20],
    "contrib/test_decoding/sql/replorigin.sql": [
        7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 31, 40, 41, 42, 57, 66, 73, 80, 81, 94, 98, 101, 125, 126, 129],
    "contrib/test_decoding/sql/twophase.sql": [4, 113],
    "contrib/xml2/sql/xml2.sql": [3],
    "src/test/modules/commit_ts/sql/commit_timestamp.sql": [20, 21, 22, 31, 32, 33, 34, 50, 64],
    "src/test/modules/unsafe_tests/sql/guc_privs.sql": [175, 190],
    "src/test/modules/worker_spi/sql/worker_spi.sql": [20],
    "src/test/regress/sql/aggregates.sql": [
        144, 145, 212, 216, 676, 867, 870, 873, 913, 918, 951, 963, 968, 1346, 1349],
    "src/test/regress/sql/async.sql": [23],
    "src/test/regress/sql/create_table.sql": [49],
    "src/test/regress/sql/date.sql": [368, 374, 375],
    "src/test/regress/sql/event_trigger.sql": [401],
    "src/test/regress/sql/groupingsets.sql": [77, 166, 235, 236, 237, 246, 247, 477, 480, 578, 584, 586, 588, 590],
    "src/test/regress/sql/guc.sql": [194],
    "src/test/regress/sql/json.sql": [
        329, 330, 332, 333, 410, 411, 412, 413, 707, 710, 713, 716, 719, 722, 725, 728, 732, 735, 739, 741, 745, 749, 793, 795, 797, 799, 801, 803, 805, 808, 823, 824, 825, 826, 827, 828, 844, 845, 846, 847, 849, 850, 851, 852, 853],
    "src/test/regress/sql/largeobject.sql": [14, 268, 276, 293, 297, 313, 317, 321],
    "src/test/regress/sql/misc_functions.sql": [80, 152, 153],
    "src/test/regress/sql/name.sql": [77],
    "src/test/regress/sql/namespace.sql": [7],
    "src/test/regress/sql/numeric.sql": [1398, 1411, 1429, 1517, 1518, 1519, 1520, 1521],
    "src/test/regress/sql/object_address.sql": [
        62, 63, 64, 84, 85, 86, 87, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150],
    "src/test/regress/sql/partition_info.sql": [4, 6, 8],
    "src/test/regress/sql/partition_prune.sql": [1367, 1376],
    "src/test/regress/sql/prepared_xacts.sql": [98, 99],
    "src/test/regress/sql/privileges.sql": [
        1363, 1364, 1365, 1366, 1367, 1382, 1383, 1403, 1404, 1427, 1428, 1429, 1430, 1431],
    "src/test/regress/sql/rules.sql": [1226, 1227, 1228, 1229, 1230, 1231, 1233, 1234, 1235, 1236, 1238],
    "src/test/regress/sql/sequence.sql": [260],
    "src/test/regress/sql/sqljson.sql": [137, 184, 421, 422, 459],
    "src/test/regress/sql/stats.sql": [460, 465, 471, 477, 483, 488, 496, 510, 513, 541, 543, 593, 594, 761, 764],
    "src/test/regress/sql/strings.sql": [
        323, 326, 329, 332, 334, 336, 339, 342, 343, 344, 345, 346, 349, 350, 351, 722, 723, 725, 726, 728, 729, 731, 732],
    "src/test/regress/sql/text.sql": [98],
    "src/test/regress/sql/tid.sql": [33, 42, 47, 52, 58, 62, 69],
    "src/test/regress/sql/unicode.sql": [16, 34],
    "src/test/regress/sql/xml.sql": [27, 28, 29, 30, 31],
    "src/test/regress/sql/xmlmap.sql": [33, 34, 35, 44, 45, 46, 47, 48],
}
SOURCES_SHA256 = "af37b81d77c76e0c61a76cb3b822ba0ac7de7f0b07b1a24d0d71b9d6b240d8c8"
PROCEDURES_SHA256 = "59798fb5477c6672079264d51464ffd385533fd68163001790a94aa26fd245a6"
ERRORS = {913: "42809", 918: "42809", 963: "42803", 968: "42803"}
NAMED = [
    ("SELECT x AS label, GROUPING(x) FROM src GROUP BY ROLLUP(label)", "00000"),
    ("select x, grouping(x) from src group by rollup(x)", "00000"),
    ("select (select grouping(x)) from src group by cube(x)", "00000"),
    ("select array(select sum(x) from src) from (values(1)) z(a)", "00000"),
    ("select x, case grouping(x) when 1 then 1 else 0 end from src group by rollup(x)", "00000"),
    ("select (select count(*) filter(where x<>0)) from src", "00000"),
    ("select x + count(*) from src group by x", "00000"),
    ("select grouping(y) from src group by x", "42803"),
    ("select (select grouping(y)) from src group by x", "42803"),
    ("select percentile_cont(0.5,x) from src", "42809"),
    ("SELECT (SELECT GROUPING(x) FROM (VALUES (1)) v(x)) FROM src GROUP BY x", "42803"),
]
UNRESOLVED = [
    ("SELECT x AS grouping, GROUPING(x) FROM src GROUP BY grouping", "42702"),
    ("SELECT x AS count, count(*), GROUPING(x) FROM src GROUP BY count", "42702"),
    ("SELECT x AS ctid, GROUPING(x) FROM src GROUP BY ctid", "42803"),
    ("SELECT (SELECT GROUPING(ctid) FROM src) FROM (VALUES(1)) t(ctid) GROUP BY ctid", "42803"),
    ("SELECT GROUPING(missing) FROM src GROUP BY x", "42703"),
    ("SELECT (SELECT GROUPING(src.x) FROM (VALUES (1)) src(z)) FROM src GROUP BY src.x", "42703"),
    ("SELECT GROUPING(x) FROM src s JOIN src z ON true GROUP BY s.x", "42702"),
] + [
    (f"SELECT x AS {n}, GROUPING(x) FROM src GROUP BY ROLLUP({n})", "42803")
    for n in ("ctid", "xmin", "xmax", "tableoid", "cmin", "cmax")
]
OPEN = [
    "SELECT nonexistent_proc(42)",
    "SELECT private.pg_current_wal_lsn()",
    "SELECT pg_replication_origin_advance('x','invalid-lsn')",
    "SELECT pg_current_wal_lsn(123)",
    "SELECT * FROM pg_xact_commit_timestamp_origin(NULL) AS invalid(a,b,c)",
]


def upstream():
    commit, _, rows, _ = collect()
    selected = {(file, line) for file, lines in SOURCES.items() for line in lines}
    result = {}
    for sql, refs in rows.items():
        for file, line, *_ in refs:
            if (file, line) in selected:
                result[sql] = ERRORS.get(line, "00000") if file == "src/test/regress/sql/aggregates.sql" else "00000"
    digest = hashlib.sha256("\0".join(sorted(result)).encode()).hexdigest()
    require(len(result) == len(selected) == 305 and digest == SOURCES_SHA256 and commit == COMMIT,
            "Changed aggregate and function source inputs")
    return result


def basic_calls():
    data = COERCIONS.read_bytes()
    require(hashlib.sha256(data).hexdigest() == COERCIONS_SHA256, "Changed catalog call evidence")
    calls = {entry["sql"]: entry for entry in json.loads(data).values()}
    require(len(calls) == 14 and all(c["profile"] == BASIC for c in calls.values()), "Changed basic calls")
    return calls


def native_procedure(conn, entry):
    # The basic SELECT report omits the supplied profile's procedureOid.
    # Check the selected overload in PostgreSQL's rewrite tree without
    # reading the view, including when several overloads return one type.
    results = []
    for sql in (entry["sql"], entry["canonical"]):
        with conn.transaction(force_rollback=True):
            conn.execute("CREATE TEMP VIEW supplied_call(v) AS " + sql)
            row, = conn.execute("""
                SELECT substring(r.ev_action::text FROM ':funcid ([0-9]+)')::integer,
                       a.atttypid, a.atttypmod, a.attcollation
                FROM pg_rewrite r JOIN pg_attribute a ON a.attrelid=r.ev_class
                WHERE r.ev_class='pg_temp.supplied_call'::regclass AND r.rulename='_RETURN'
                  AND a.attnum=1 AND NOT a.attisdropped""").fetchall()
            require(row[0] and row[1:] == (entry["resultOid"], -1, 0), (sql, row))
            results.append(row[0])
    require(results[0] == results[1], (entry["sql"], results))
    return results[0]


def check(conn, args, cache, path, query, state, basic=None):
    value, rendered = typed(args.binary, query, path)
    repeated, second = typed(args.binary, rendered, path)
    require((value, rendered) == (repeated, second), ("unstable canonical analysis", query, rendered, value, repeated))
    # Parse errors abort the open transaction that holds the supplied
    # tables. Roll each observation back independently.
    with conn.transaction(force_rollback=True):
        native = observe(conn, query, cache)
    with conn.transaction(force_rollback=True):
        again = observe(conn, rendered, cache)
    require(native == again, ("changed native descriptor", query, native, again))
    profile = EXPLAIN if rendered.startswith("EXPLAIN ") else PROFILE
    if basic:
        require(state == "00000" and rendered == basic["canonical"] and
                fingerprint(value) == basic["current"] and value["outputColumns"] == basic["columns"] and
                value["outputCollations"] == [None], (query, value, basic))
        profile = BASIC
    expected = {"status": "valid", "profile": profile}
    if state != "00000":
        expected.update(status="invalid", code="postgresql." + state)
    check_decision(expected, native, query)
    if args.baseline:
        require(value["status"] == "unsupported", ("previously decided", query, value))
        return value
    for form in (query, rendered):
        tiers = {"typed": tier_result(value)}
        for level in ("contract", "checked"):
            proc = subprocess.run([args.binary, "--schema", path, "--assurance", level],
                                  input=form, text=True, capture_output=True, timeout=45)
            doc = json.loads(proc.stdout)
            require(not proc.stderr and proc.returncode == EXIT_CODES[doc["status"]], (form, proc))
            if basic:
                expected_doc = value if level == "contract" else dict(
                    value, assurance="executable", evidence="checker-acceptance", typePrecision="family",
                    status="checked")
                require(doc == expected_doc, (form, level, doc, expected_doc))
            else:
                require(any("competing visible overloads" in c for c in doc.get("externalConditions", [])),
                        (form, doc))
            for key in ("returnsSet", "procedureOid"):
                require(doc.get(key) == value.get(key), (form, key, doc, value))
            tiers[level] = tier_result(doc)
        check_tiers(tiers, expected, native, True, form)
    return value


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    rows = upstream()
    basic = {} if args.baseline else basic_calls()
    require(basic.keys() <= rows.keys(), "Missing reviewed catalog calls")
    cache, calls = {}, []
    with TemporaryDirectory(prefix="sqlean-aggregate-") as tmp, connection(args) as server:
        path = Path(tmp) / "schema.json"
        path.write_text('{"tables":[]}')
        with psycopg.connect(host=server[server.index("-h")+1], user=server[server.index("-U")+1],
                             dbname="postgres", autocommit=True) as conn:
            require(conn.info.server_version == 160015, conn.info.server_version)
            routines = {oid: (name, many) for oid, name, many in conn.execute(
                "SELECT oid, proname, proretset FROM pg_proc WHERE pronamespace = 'pg_catalog'::regnamespace "
                "AND prokind = 'f'")}
            for sql, state in rows.items():
                result = check(conn, args, cache, path, sql, state, basic.get(sql))
                if sql in basic:
                    oid = native_procedure(conn, basic[sql])
                    require(routines[oid] == (result["outputColumns"][0]["name"], False), (sql, oid))
                    calls.append((sql, oid))
                elif "procedureOid" in result:
                    oid = result["procedureOid"]
                    name, many = routines[oid]
                    require(name in sql.lower() and result["returnsSet"] is many, (sql, result))
                    calls.append((sql, oid))
            if not args.baseline:
                digest = hashlib.sha256(json.dumps(sorted(calls), separators=(",", ":")).encode()).hexdigest()
                require(len(calls) == 264 and len({oid for _, oid in calls}) == 94 and digest == PROCEDURES_SHA256,
                        "Changed positional pg_catalog signatures")
            controls = [("42883", None), ("3F000", None), ("22P02", "function_signature"),
                        ("42883", "function_signature"), ("42P10", "table_function_descriptor")]
            for sql, (state, prior) in zip(OPEN, controls, strict=True):
                before, form = typed(args.binary, sql, path)
                if args.baseline:
                    require(before["status"] == "unsupported", (sql, before))
                else:
                    if prior is not None:
                        resolution = before["standaloneCalls"]
                        require(resolution["rule"] == "overload" and
                                resolution["priorDiagnostic"]["code"] == prior, before)
                    else:
                        resolution = before["expressionResolution"]
                    require(before["status"] == "invalid" and before["externalConditions"]
                            and resolution["sqlstate"] == state
                            and before["diagnostic"]["code"] == "postgresql." + state
                            and typed(args.binary, form, path) == (before, form), (sql, before))
                    for text in (sql, form):
                        require(observe(conn, text, cache).get("sqlstate") == state, (text, state))
            for ty in ("integer", "bigint"):
                path.write_text(json.dumps({"tables": [{"schema": "public", "name": "src", "exposeUnqualified": True,
                                                      "columns": [{"name": "x", "type": ty},
                                                                  {"name": "y", "type": "integer"}]}]}))
                with conn.transaction(force_rollback=True):
                    conn.execute(f"CREATE TABLE src (x {ty} NOT NULL, y integer NOT NULL)")
                    for sql, state in NAMED:
                        value = check(conn, args, cache, path, sql, state)
                        if not args.baseline and "group by rollup(x)" in sql.lower():
                            require([c["nullable"] for c in value["outputColumns"]] == [True, False], value)
                    for sql, state in UNRESOLVED:
                        with conn.transaction(force_rollback=True):
                            require(observe(conn, sql, cache).get("sqlstate") == state, sql)
                        require(typed(args.binary, sql, path)[0]["status"] == "unsupported", sql)
            # A competing user function can change the output type. The
            # stock profile explicitly excludes this search path.
            with conn.transaction(force_rollback=True):
                conn.execute("CREATE FUNCTION public.pg_current_wal_lsn() RETURNS integer LANGUAGE SQL AS 'SELECT 1'")
                conn.execute("SET LOCAL search_path = public, pg_catalog")
                shadowed = observe(conn, "SELECT pg_current_wal_lsn()", cache)
                builtin = observe(conn, "SELECT pg_catalog.pg_current_wal_lsn()", cache)
                require(shadowed["columns"][0][1] == "integer" and builtin["columns"][0][1] == "pg_lsn",
                        (shadowed, builtin))
            # A caller can supply an additional catalog. Never assume that
            # this makes the built-in candidates the complete namespace.
            path.write_text('{"tables":[],"routineRegistry":{}}')
            special, _ = typed(args.binary, "SELECT pg_current_wal_lsn()", path)
            require(special["profile"] != PROFILE, special)
    print(f"Verified {len(rows)} supplied queries {Counter(rows.values())}, {len(calls)} pg_catalog calls, "
          f"{2 * len(NAMED)} table-dependent cases and {len(OPEN)+2+2*len(UNRESOLVED)} controls.")


if __name__ == "__main__":
    main()
