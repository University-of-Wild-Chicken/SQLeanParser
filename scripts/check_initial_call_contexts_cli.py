#!/usr/bin/env python3
"""Validate stock scalar call contexts by PostgreSQL 16.15 Parse/Describe.

Read only fixed catalog metadata. No supplied SELECT is bound or executed,
including those with pg_notify and embedded SQL text.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from audit_initial_catalog_inputs import SCALAR_NO_MATCH
from check_assurance_cli import EXE, EXIT_CODES
from check_initial_expressions_cli import typed
from check_initial_standalone_calls_cli import (
    GCD_CALLS, JSON_CALLS, assurance, check_direct_gcd, check_direct_json, previous as previous_call,
    previous_gcd, previous_json,
)
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require, strict_json
from check_select_obligations_cli import inspect_pending
from initial_catalog_calls import CALL_CONTEXT_PROFILE as PROFILE

FUNCTIONS = [
    "gcd", "lcm", "array_to_string", "lag", "lead", "pg_relation_size", "query_to_xml", "md5", "length",
    "to_regclass", "to_regprocedure", "pg_my_temp_schema", "pg_notify", "to_jsonb", "to_json", "left",
    "right", "lower", "upper", "amvalidate", "unnest", "_pg_expandarray"]
OPERATORS = ["~", "|", "!~~", "~~", "?&", "?|", "&&", "<@", "->", "?-", "?||"]

INPUTS = [
    ("SELECT gcd(CAST(1 AS SMALLINT), CAST(1 AS INTEGER))", "00000"),
    ("SELECT gcd(NULL, NULL)", "42725"),
    ("SELECT array_to_string(NULL, CAST(',' AS TEXT))", "42804"),
    ("SELECT pg_catalog.lag(1)", "42809"),
    ("SELECT md5(query_to_xml('not SQL', true, false, '')::text)", "00000"),
    ("SELECT no_xsl(query_to_xml('not SQL', true, false, '')::text, 'opaque'::int::text)", "22P02"),
    ("SELECT length(query_to_xml('not SQL', true, false, '')::text)", "00000"),
    ("SELECT pg_catalog.amvalidate('0x10')", "00000"),
    ("SELECT pg_catalog.to_jsonb(t.k) FROM (VALUES(1)) t(k)", "00000"),
    ("SELECT pg_relation_size('pg_class')", "00000"),
    ("SELECT pg_relation_size('42')", "00000"),
    ("SELECT pg_relation_size('missing',true)", "42883"),
    ("SELECT to_regclass('v') IS NULL", "00000"),
    ("SELECT to_regclass('pg_temp.t1') IS NULL", "00000"),
    ("SELECT pg_my_temp_schema()=0", "00000"),
    ("SELECT ARRAY[pg_notify('a','b')]", "42704"),
    ("SELECT pg_notify('a','b')=pg_notify('a','b')", "42883"),
    ("SELECT array_agg(x ORDER BY x) FROM (SELECT win() OVER (ORDER BY i) x FROM generate_series(1,3) i) w", "42883"),
    ("SELECT to_regprocedure('p2.pick(int)') IS NULL", "00000"),
    ("SELECT unnest(ARRAY[1]) WHERE unnest(ARRAY[true])", "0A000"),
    ("SELECT (ss.a).bad FROM (SELECT information_schema._pg_expandarray(array[1,2]) AS a) ss", "42703"),
    ("SELECT to_regclass('app.v') IS NOT NULL AND to_regclass('public.v') IS NULL", "00000"),
    ("SELECT && ARRAY[1]", "42883"),
    ("SELECT OPERATOR(app.%~%) 3", "3F000"),
    ("SELECT 'x' | 'y'", "42725"),
    ("SELECT <@ '{}'::JSONB", "42883"),
    ("SELECT ?| ARRAY['a']", "42883"),
    ("SELECT ?& ARRAY['a']", "42883"),
    ("SELECT '{}'::JSONB ?- 'a'", "42883"),
    ("SELECT '{}'::JSONB ?|| 'a'", "42883"),
    ("SELECT -> 'a'", "42883"),
    ("SELECT ~ 'x'", "42725"),
    ("SELECT 'x' !~~ 'y'", "00000"),
    ("SELECT ~ NULL", "42725"),
    ("SELECT '<p:x xmlns:p=\"http://example.test\"><p:y/><z/></x>' IS DOCUMENT", "2200N"),
    ("SELECT '<p:x xmlns:p=\"a\" xmlns:p=\"b\"/>' IS DOCUMENT", "2200N"),
    ("SELECT '<x name=\"a\" name=\"b\"/>' IS DOCUMENT", "2200N"),
    ("SELECT '<r>&unknown;</r>' IS DOCUMENT", "2200N"),
    ("SELECT 'content' IS DOCUMENT", "00000"),
    ("SELECT '<unclosed' IS DOCUMENT", "2200N"),
    ("SELECT missing_fn(foo=>x) FROM (VALUES(1)) t(x)", "42883"),
    ("SELECT no_call(1,missing => 2, missing => 3)", "42601"),
    ("SELECT absent_builtin(z => $1, z => $2)", "42601"),
    ("SELECT left(string => 'abc', n => 1)", "42883"),
    ("SELECT lower(string => 'X')", "42883"),
    ("SELECT DISTINCT ARRAY['1'::JSON] || ARRAY['2'::JSON]", "42883"),
    ("SELECT ARRAY[JSON '{}'] = ARRAY[JSON '{}']", "00000"),
    ("SELECT DISTINCT ARRAY[JSON '{}']", "42883"),
    ("SELECT CAST('{\"{}\"}' AS JSON[]) = CAST('{\"{}\"}' AS JSON[])", "00000"),
    ("SELECT DISTINCT CAST('{\"{}\"}' AS JSON[])", "42883"),
    ("SELECT (NULL::JSON[],1) = (NULL::JSON[],1)", "00000"),
    ("SELECT ARRAY['{}'::JSON] IN(SELECT ARRAY['{}'::JSON])", "00000"),
]

VARIANTS = [
    ("SELECT gcd(5::smallint,1::smallint)", "42725"),
    ("SELECT lcm('abc','def')", "42725"),
    ("SELECT array_to_string(NULL, 'x', 'NULL')", "42804"),
    ("SELECT array_to_string('abc',','::text)", "42804"),
    ("SELECT lead(NULL)", "42809"),
    ("SELECT pg_catalog.lead(TRUE)", "42809"),
    ("SELECT pg_catalog.pg_relation_size('pg_catalog.pg_type', 'main')", "00000"),
    ("SELECT pg_relation_size('pg_missing', true)", "42883"),
    ("SELECT pg_catalog.amvalidate('0xFaCe') AS ok", "00000"),
    ("SELECT md5(pg_catalog.query_to_xml('SELECT 2', false, true, '')::text) AS hash", "00000"),
    ("SELECT missing_handler(query_to_xml('opaque',false,true,'')::TEXT, '2147483649'::INTEGER::TEXT)", "22003"),
    ("SELECT pg_catalog.to_regclass('nope') IS NULL OR to_regprocedure('f()') IS NOT NULL", "00000"),
    ("SELECT pg_catalog.pg_my_temp_schema()=9 AS temporary", "00000"),
    ("SELECT pg_notify('x','')<>pg_catalog.pg_notify('z','')", "42883"),
    ("SELECT ARRAY[pg_notify('m',''),pg_notify('n','')]", "42704"),
    ("SELECT pg_catalog.to_json(val) AS j FROM (VALUES(true),(false)) AS tab(val)", "00000"),
    ("SELECT missing_handler(arg:=v) FROM (VALUES(false)) t(v)", "42883"),
    ("SELECT right(a=>'xy',b=>1)", "42883"),
    ("SELECT upper(s=>'x')", "42883"),
    ("SELECT pg_catalog.lower(x:='x',x:='y')", "42601"),
    ("SELECT absent.f(n=>'x',n=>'y')", "42601"),
    ("SELECT OPERATOR(no_such_schema.&&) 1", "3F000"),
    ("SELECT OPERATOR(pg_catalog.?|) ARRAY[42]", "42883"),
    ("SELECT 'x' ~~ NULL", "00000"),
    ("SELECT ~ '0011'", "42725"),
    ("SELECT '<q attr=\"v\" attr=\"v\"/>' IS NOT DOCUMENT", "2200N"),
    ("SELECT '<root>&myentity;</root>' IS DOCUMENT", "2200N"),
    ("SELECT '<abc' IS DOCUMENT", "2200N"),
    ("SELECT '<root><a/></z>' IS DOCUMENT", "2200N"),
    ("SELECT 'hello world' IS NOT DOCUMENT AS fragment", "00000"),
    ("SELECT ARRAY['null'::json] = ARRAY['[]'::json] AS test", "00000"),
    ("SELECT NULL::json[] = NULL::json[]", "00000"),
    ("SELECT (ARRAY['{}'::json],true) = (ARRAY['{}'::json],false)", "00000"),
    ("SELECT ARRAY['{}'::json] IN(SELECT NULL::json[])", "00000"),
    ("SELECT DISTINCT NULL::json[]", "42883"),
    ("SELECT 1 WHERE unnest(ARRAY[false,true])", "0A000"),
    ("SELECT (item.rowvalue).absent FROM (SELECT information_schema._pg_expandarray(ARRAY[true]) rowvalue) item", "42703"),
    ("SELECT pg_relation_size('pg_class','invalid')", "00000"),
    ("SELECT pg_catalog.amvalidate('0x')", "22P02"),
    ("SELECT pg_catalog.amvalidate('0x100000000')", "22003"),
    ("SELECT pg_catalog.amvalidate('0x-10')", "22P02"),
    ("SELECT missing(x=>'bad'::int,x=>1)", "22P02"),
    ("SELECT unnest(ARRAY[1]) WHERE unnest(1)", "42883"),
    ("SELECT 'abc' OPERATOR(pg_catalog.~~) 'abc'", "00000"),
    ("SELECT (ss.a).to_json FROM (SELECT information_schema._pg_expandarray(array[1,2]) AS a) ss", "00000"),
    ("SELECT (ss.a).x FROM (SELECT information_schema._pg_expandarray(array[1,2]) AS a) ss", "00000"),
    ("SELECT ARRAY['{}'::json]=ARRAY[1]", "42883"),
    ("SELECT no_handler(k => missing) FROM (VALUES (42)) AS t(x)", "42703"),
    ("SELECT (ss.a).n AS n FROM (SELECT information_schema._pg_expandarray(array[1,2]) AS a) ss", "00000"),
    ("SELECT (ss.a).to_jsonb FROM (SELECT information_schema._pg_expandarray(array[1,2]) AS a) ss", "00000"),
    ("SELECT (ss.a).x FROM (SELECT information_schema._pg_expandarray(array['abc']) AS a) ss", "00000"),
    ("SELECT missing(a=>$1,b=>1,b=>2)", "42601"),
    ("SELECT amvalidate('0x000000000')", "00000"),
    ("SELECT amvalidate('0x100000000')", "22003"),
    ("SELECT ARRAY[1] = ARRAY['null'::json]", "42883"),
]

DECIMAL_OID = "SELECT pg_catalog.amvalidate('0')"
GUARDS = [
    "SELECT current_schema(1)",
    "SELECT current_database(1)",
    "SELECT current_schemas()",
    "SELECT current_schemas(1)",
    "SELECT current_schemas(TRUE,FALSE)",
    "SELECT lower(1)",
    "SELECT abs(true)",
    "SELECT substr('a')",
    "SELECT SUBSTRING()",
    "SELECT SUBSTRING('abc')",
    "SELECT substr('abc','b'::TEXT)",
    "SELECT pg_catalog.lcm(1::smallint, 4::bigint) AS l",
    "SELECT * FROM (SELECT not_installed() OVER ()) t",
    "SELECT gcd(1,2)",
    "SELECT lower('hello')",
    "SELECT array_to_string(ARRAY[1], ',')",
    "SELECT lead(1) OVER ()",
    "SELECT pg_relation_size('no_such_relation')",
    "SELECT pg_relation_size('pg_class','bad'::int)",
    DECIMAL_OID,
    "SELECT pg_catalog.to_jsonb(nosuch.x) FROM (VALUES(1)) t(x)",
    "SELECT left(a=>missing, a=>2)",
    "SELECT left('a',2)",
    "SELECT unnest(ARRAY[1]) WHERE TRUE",
    "SELECT OPERATOR(pg_catalog.?|) '[(0,0),(1,1)]'::lseg",
    "SELECT '[]'::json = '{}'::json",
    "SELECT ARRAY['no'::json] = ARRAY['{}'::json]",
    "SELECT DISTINCT ARRAY['{}'::jsonb]",
    "SELECT '<r>&amp;</r>' IS DOCUMENT",
    "SELECT '<r xmlns:a=\"urn:i\" xmlns:b=\"urn:k\"/>' IS DOCUMENT",
    "SELECT '<r a=\"a\" b=\"b\"/>' IS DOCUMENT",
    "SELECT '<r></r>' IS DOCUMENT",
    "SELECT 'content'::TEXT IS DOCUMENT",
    "SELECT ~ 42",
    "SELECT row_to_json(t) FROM (VALUES(1)) t(x)",
    "SELECT (ss.a).x FROM (SELECT information_schema._pg_expandarray(array[1]) AS a) ss WHERE missing_field",
    "SELECT missing(a=>missing,b=>1,b=>2)",
    "SELECT pg_notify('abc'::text COLLATE \"C\", 'x'::text COLLATE \"POSIX\")=pg_notify('a','b')",
    "SELECT DISTINCT ARRAY['{}'::json] WHERE unknown_call()",
]

# Four guard outcomes gained independent paired coverage in
# check_initial_extended_queries_cli. Preserve the original ordering
# for the native and explicit receipts and keep all remaining guards.
RESOLVED = {GUARDS[24]: "00000", GUARDS[29]: "00000", GUARDS[35]: "42703", GUARDS[37]: "42883"}

# The explicit catalog now reports open application obligations on 60
# unsupported queries. Retain the complete earlier snapshot as a check on
# all other fields, including the existing pg_relation_size refutation.
PREVIOUS_EXPLICIT_SHA256 = "2a765d18ea71c405ef876e56641f5b92c1fab0199ddb4b9a7cc6eae31c71466e"
APPLICATIONS_SHA256 = "6774532d573083bf1f66f48f8bd017bbe2215dcf4a91323083b618fbcabcc9d5"
EXPLICIT_SHA256 = "f945220593ff787393a31c0bcda345a808081897197cc6d6bc3516ceade2d0a7"
GUARD_SHA256 = "f710d8a5ef8a6d82beadf1d9a1fb675e72d231dff5346b0c0061dbe472091427"
DIRECT_GUARD_SHA256 = "a182c3198e06201c39a00a12318a9181d6967f01724974740a09e42edcc52704"
ARRAY_GUARD_SHA256 = "ab36a161b4ca601402c1e18ad7b48b34ee160fa7d34e840b8be0ba4b224aed68"
GCD_GUARD_SHA256 = "aefaf55a5a6748705e7692dd26868ce6f820dd8c1c5d4054bb98b515a2036ef4"


def digest(values):
    return hashlib.sha256(json.dumps(values, sort_keys=True).encode()).hexdigest()


def metadata(db):
    procs = db.execute("""
        SELECT CASE WHEN n.nspname = 'pg_catalog' THEN p.oid END, n.nspname, proname, proargtypes::text, prorettype, prokind, proretset,
               proargnames, pronargdefaults, provariadic, proallargtypes
        FROM pg_catalog.pg_proc p JOIN pg_catalog.pg_namespace n ON n.oid = p.pronamespace
        WHERE proname=ANY(%s) ORDER BY p.oid
    """, (FUNCTIONS,)).fetchall()
    ops = db.execute("""
        SELECT oid, oprname, oprleft, oprright, oprresult
        FROM pg_catalog.pg_operator
        WHERE oprname=ANY(%s) ORDER BY oid
    """, (OPERATORS,)).fetchall()
    casts = db.execute("""
        SELECT castsource, casttarget, castcontext, castmethod
        FROM pg_catalog.pg_cast
        WHERE castsource IN (16,20,21,23,25,26,142,1700,3802,1007,1009)
          AND casttarget IN (20,21,23,25,26,600,601,628,1700,3802)
        ORDER BY castsource, casttarget
    """).fetchall()
    require(db.execute("SHOW xmloption").fetchone() == ("content",), "xmloption=CONTENT")
    return procs, ops, casts


def direct(binary, tier, sql):
    p = subprocess.run([binary, "--assurance", tier], input=sql, text=True, capture_output=True, timeout=60)
    doc = strict_json(p.stdout)
    require(not p.stderr and EXIT_CODES[doc["status"]] == p.returncode, (sql, p))
    return doc


def compare(text, doc, native, tier):
    checked = tier == "checked"
    require(doc["profile"] == PROFILE and doc["externalConditions"] and
            doc["assurance"] == ("executable" if checked else "declarative"), (text, doc))
    if native["status"] == "prepare_error":
        require(doc["status"] == ("rejected" if checked else "invalid")
                and doc["diagnostic"]["code"] == "postgresql." + native["sqlstate"]
                and doc["refutation"] == "initial-call-context" and doc["evidence"] == "none",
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
    require(doc["outputCollations"] == ["default" if col["type"] == "text" else None for col in columns],
            (text, doc))


def previous_scalar_failure(binary, prior, explicit, text, canonical, native, current, checked, snapshot):
    """Verify the exact lookup failure before replaying the two earlier rejections."""
    failure = dict(assurance="declarative", status="invalid", evidence="none",
                   profile="sqlean-basic-select-v0.37", diagnostic=dict(
                       code="postgresql.42883", message="No stock text or numeric function accepts these arguments"))
    rejection = dict(failure, assurance="executable", status="rejected")
    require(native == dict(status="prepare_error", sqlstate="42883")
            and current == snapshot == assurance(binary, text, "contract", explicit) == failure
            and checked == assurance(binary, text, "checked", explicit) == rejection,
            (text, native, current, snapshot, checked))
    previous = dict(failure, diagnostic=dict(
        code="function_signature", message="Built-in function has no unique applicable overload for these arguments"))
    expanded = dict(assurance="executable", status="rejected", profile="sqlean-expanded-v0", evidence="none",
                    diagnostic=dict(code="expanded.rejected", message="unsupported scalar function/conditional signature"))
    if prior:
        for schema in (None, explicit):
            require(typed(prior, text, schema) == (previous, canonical)
                    and assurance(prior, text, "contract", schema) == previous
                    and assurance(prior, text, "checked", schema) == expanded,
                    ("prior scalar failure changed", text, schema))
    return [native, previous, expanded, previous]


def check(conn, binary, explicit, before_calls=False, prior_binary=None):
    require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
    facts = metadata(conn)
    signatures = [p[:7] for p in facts[0] if p[2] == "amvalidate"]
    require(signatures == [(338, "pg_catalog", "amvalidate", "26", 16, "f", False)], signatures)
    explicit.write_text('{"tables":[]}')
    richer = explicit.with_name("application.json")
    richer.write_text('{"tables":[],"rawModeVariables":["v"]}')
    cases = INPUTS + VARIANTS + [(q, RESOLVED.get(q)) for q in GUARDS]
    require(len(INPUTS) == 52 and len(VARIANTS) == 55 and len(GUARDS) == 39
            and set(GUARDS[5:11]) == SCALAR_NO_MATCH and
            len(set(q for q, _ in cases)) == len(cases), "case inventory changed")
    snapshots, records, guards, counts, cache = [], [], [], Counter(), {}
    prior_guards, direct_guards, array_guards = [], [], []
    for sql, code in cases:
        first, canonical = typed(binary, sql)
        paired = []
        for text in (sql, canonical):
            native = observe(conn, text, cache)
            require(native["status"] in ("described", "prepare_error"), (text, native))
            current, rendered = typed(binary, text)
            snapshot, scoped = typed(binary, text, explicit)
            require(first == current and rendered == scoped == canonical and
                    snapshot["profile"] != PROFILE, (text, current, snapshot))
            tier = direct(binary, "contract", text)
            checked = direct(binary, "checked", text)
            require(tier == first, (text, tier, first))
            if sql in SCALAR_NO_MATCH:
                paired.append(previous_scalar_failure(binary, prior_binary, explicit, text, canonical,
                                                      native, current, checked, snapshot))
                continue
            if (sql in GCD_CALLS or sql == GUARDS[13]) and not before_calls:
                require(native.get("sqlstate", "00000") == (code or "00000"), (sql, native))
                check_direct_gcd(sql, current, native, tier, checked)
                check_direct_gcd(sql, snapshot, native, assurance(binary, text, "contract", explicit),
                                 assurance(binary, text, "checked", explicit))
                paired.append([native, current, checked, previous_gcd(sql) if sql in GCD_CALLS else snapshot])
                continue
            if sql in JSON_CALLS:
                require(code == "00000" and native["status"] == "described" and current == snapshot,
                        (text, current, snapshot, native))
                check_direct_json(current, native, tier, checked)
                check_direct_json(snapshot, native, assurance(binary, text, "contract", explicit),
                                  assurance(binary, text, "checked", explicit))
                paired.append([native, current, checked, previous_json(sql)])
                continue
            # Replay the original open-obligation receipts only after
            # checking each specialization against the same Parse/Describe.
            if code and sql != "SELECT pg_relation_size('missing',true)":
                require("standaloneCalls" in snapshot, (text, snapshot))
            if sql == GUARDS[38]:
                # Lookup of the WHERE function precedes the DISTINCT
                # operator check. Preserve the latter without stock facts.
                from check_stock_query_analysis_cli import compare as compare_query
                require(native == {"status": "prepare_error", "sqlstate": "42883"}, (sql, native))
                compare_query(snapshot, "array_element_operator",
                        dict(occurrence=sql, sqlstate=native["sqlstate"], fields=[]))
                earlier, spelling = typed(binary, text, richer)
                require(spelling == canonical and earlier["status"] == "unsupported"
                        and earlier["diagnostic"] == snapshot["priorDiagnostic"]
                        and "queryAnalysis" not in earlier, (text, earlier))
                snapshot = earlier
            snapshot = previous_call(snapshot, native)
            paired.append([native, current, checked, snapshot])
            if code is None:
                require(PROFILE not in (current["profile"], checked["profile"]), (text, current, checked))
                if sql == GUARDS[15]:
                    # array_to_string now reaches exact element inference in both tiers.
                    require(native == dict(status="described", parameters=[], columns=[["array_to_string", "text"]])
                            and current["status"] == "valid" and current["typePrecision"] == "exact"
                            and checked == dict(current, assurance="executable", status="checked",
                                                evidence="checker-acceptance", typePrecision="family")
                            and assurance(binary, text, "checked", explicit) == checked, (text, native, current, checked))
                if sql == GUARDS[20]:
                    # Resolve nosuch.x before applying to_jsonb. The earlier
                    # executable checker rejected VALUES before checking x.
                    require(native == dict(status="prepare_error", sqlstate="42P01")
                            and current == snapshot and current["status"] == "invalid"
                            and current["diagnostic"]["code"] == "relation_reference"
                            and checked == dict(current, assurance="executable", status="rejected")
                            and assurance(binary, text, "contract", explicit) == current
                            and assurance(binary, text, "checked", explicit) == checked,
                            (text, native, current, snapshot, checked))
                if sql == "SELECT pg_relation_size('no_such_relation')" and not before_calls:
                    from check_call_actions_cli import inspect
                    plan, _, _ = inspect(snapshot, invalid=True)
                    require(plan["missingRelation"] == ["no_such_relation"] and
                            native == {"status": "prepare_error", "sqlstate": "42P01"}, (text, native, plan))
                if sql == DECIMAL_OID:
                    require(native == {"status": "described", "parameters": [], "columns": [["amvalidate", "boolean"]]}
                            and snapshot["status"] == "valid" and snapshot["evidence"] == "declarative-derivation"
                            and snapshot["profile"] == "sqlean-pg16-supplied-analysis-v0.1"
                            and snapshot["procedureOid"] == 338 and snapshot["returnsSet"] is False
                            and snapshot["outputColumns"] == [{"name": "amvalidate", "type": "bool", "nullable": True}]
                            and snapshot["outputCollations"] == [None], (text, native, snapshot))
                continue
            if code == "00000":
                require(native["status"] == "described", (text, native))
            else:
                require(native == {"status": "prepare_error", "sqlstate": code}, (text, native))
            if sql == "SELECT pg_relation_size('missing',true)":
                # PostgreSQL reports the Boolean argument mismatch first.
                # Under the closed relation inventory the first argument
                # also fails a prerequisite of the sole two-argument call.
                plan = snapshot["staticContract"]
                candidates = [p[:7] for p in facts[0] if p[2] == "pg_relation_size"
                              and len(p[3].split()) == 2]
                require(candidates == [(2332, "pg_catalog", "pg_relation_size", "2205 25", 20, "f", False)]
                        and code == "42883" and snapshot["status"] == "invalid"
                        and snapshot["diagnostic"]["code"] == "select.missing_call_relation"
                        and plan["procedureOid"] == 2332 and plan["argumentOids"] == [2205, 25]
                        and plan["missingRelation"] == ["missing"], (text, candidates, snapshot))
            else:
                require(snapshot["status"] == "unsupported", (text, snapshot))
            compare(text, current, native, "contract")
            compare(text, checked, native, "checked")
        require(paired[0] == paired[1], (sql, canonical, paired))
        native, current, checked, snapshot = paired[0]
        if code is None:
            guards.append([current, checked])
            if sql == GUARDS[13] and not before_calls:
                # The old executable family checker only recorded int, without a collation vector.
                checked = dict(assurance="executable", profile="sqlean-expanded-v0", status="checked",
                               evidence="checker-acceptance", catalogUnchanged=True, typePrecision="family",
                               outputColumns=[dict(name="gcd", type="int", nullable=True)])
            array_guards.append([current, checked])
            if sql == GUARDS[15]:
                checked = dict(assurance="executable", status="rejected", profile="sqlean-expanded-v0",
                               evidence="none", diagnostic=dict(code="expanded.rejected", message=(
                                   "array constructors require exact contextual element typing; "
                                   "use the independent contract tier")))
            direct_guards.append([current, checked])
            if sql == GUARDS[20]:
                checked = dict(checked, profile="sqlean-expanded-v0", diagnostic=dict(
                    code="expanded.rejected", message="VALUES requires the independent query contract"))
            prior_guards.append([current, checked])
        else:
            counts[current["status"]] += 1
        records.append([sql, canonical, native])
        if sql == GUARDS[12] and not before_calls:
            from check_expression_resolution_cli import previous as before_expression
            require(snapshot["status"] == "invalid" and snapshot["externalConditions"] and
                    snapshot["diagnostic"]["code"] == "postgresql.42883" and
                    snapshot["expressionResolution"]["name"] == "not_installed" and
                    native == {"status": "prepare_error", "sqlstate": "42883"}, (sql, snapshot))
            snapshot = before_expression(snapshot)
        snapshots.append(snapshot)
    actual = digest(snapshots)
    if not before_calls:
        require(actual == "3879719fe13ae4314324a4e1e1c26371d8ec01ef52e018080e283f726363e164",
                ("changed conditional call", actual))
        # Recover the historical obligation for this extra guard, outside
        # the upstream corpus. The two-argument refutation stays unchanged.
        i = cases.index(("SELECT pg_relation_size('no_such_relation')", None))
        snapshots[i] = dict(
            assurance="declarative", evidence="none", profile="sqlean-basic-select-v0.37", status="unsupported",
            staticContract=snapshots[i]["application"],
            diagnostic=dict(code="function_signature",
                            message="User-defined functions and other built-ins require a separate signature profile"))
    previous, applications = [], []
    for (sql, _), snapshot in zip(cases, snapshots, strict=True):
        original = snapshot.copy()
        if snapshot.get("staticContract", {}).get("kind") == "select-application":
            applications.append([sql, inspect_pending(snapshot)])
            del original["staticContract"]
        previous.append(original)
    require(Counter(item["site"] for _, item in applications) == {"target": 47, "operand": 13}
            and digest(applications) == APPLICATIONS_SHA256,
            ("explicit application obligations changed", len(applications), digest(applications)))
    require(digest(previous) == PREVIOUS_EXPLICIT_SHA256,
            ("unrelated explicit schema behavior changed", digest(previous)))
    require(digest(snapshots) == EXPLICIT_SHA256, ("explicit schema behavior changed", digest(snapshots)))
    if not before_calls:
        require(digest(guards) == GCD_GUARD_SHA256, ("guard behavior changed", digest(guards)))
    require(digest(array_guards) == ARRAY_GUARD_SHA256, ("pre-gcd guards changed", digest(array_guards)))
    require(digest(direct_guards) == DIRECT_GUARD_SHA256, ("direct guard behavior changed", digest(direct_guards)))
    require(digest(prior_guards) == GUARD_SHA256, ("prior guard behavior changed", digest(prior_guards)))
    require(counts == {"valid": 40, "invalid": 71}, counts)
    require(digest(facts) == "2d0495ddcd41ae09829eefb8e9a45b542742e1acbf0c63bfffcb3aed13926954",
            ("stock signatures changed", digest(facts)))
    require(digest(records) == "1cd2a8a02c50f63814c16f96d300d83ca73d0d6966623ad59feaf5f692192278",
            ("native outcomes or renderings changed", digest(records)))
    return dict(inputs=len(INPUTS), variants=len(VARIANTS), guards=len(guards), statuses=dict(counts),
                spellings=len(cases) * 2, signatures=len(facts[0]), operators=len(facts[1]),
                casts=len(facts[2]), catalog_sha256=digest(facts), observations_sha256=digest(records),
                explicit_sha256=actual, guard_sha256=digest(guards))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path, help="verify the six earlier scalar diagnostics")
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--before-calls", action="store_true", help="before conditional regclass binding")
    args = parser.parse_args()
    binary_sha = hashlib.sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, connection(args, utc=True) as pg, psycopg.connect(
            host=pg[pg.index("-h") + 1], user=pg[pg.index("-U") + 1], dbname="postgres",
            autocommit=True, options="-c default_transaction_read_only=on") as conn:
        report = check(conn, args.binary, Path(tmp) / "empty.json", args.before_calls, args.prior_binary)
    require(binary_sha == hashlib.sha256(args.binary.read_bytes()).hexdigest(), "Binary changed")
    print(json.dumps(dict(binary_sha256=binary_sha, **report), sort_keys=True))


if __name__ == "__main__":
    main()
