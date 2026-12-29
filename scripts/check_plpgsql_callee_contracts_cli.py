#!/usr/bin/env python3
"""Exercise open PL/pgSQL lookup contracts and concrete calls on private PostgreSQL 16.15."""
import argparse
from collections import Counter
from copy import deepcopy
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_concrete_entry_cli import absence, registry
from check_plpgsql_trigger_bodies_cli import TRIGGER_BINDING
from check_procedure_call_cli import canonical
from check_vendored_postgresql_cli import source_spans, vendored_sources

# Original direct-body ordinals, locations and the two pinned spellings.
PINS = {
    32: ("contrib/postgres_fdw/sql/postgres_fdw.sql", 4212,
        "ddb958ba6d93d9ea4bb24e45a3a11684e421e97424f9e24e02d2939b31c427df",
        "27d4ccedf4236e9299d7fbe3883b3bc29ef998eae5541c8baa0cdcb68f00f1c3"),
    387: ("src/test/regress/sql/plpgsql.sql", 3587,
        "88eb2bc3cce7d3cd8742ebbf654df223c18eea65534c806b9a702dc948fd4e51",
        "bd1e7d2a39c911c52cc2e4347e57819e8b5d71dca8cb8f161c6e47706dcc4ee9"),
    1: ("contrib/dblink/sql/dblink.sql", 144,
        "a6a7c1dbda7ac0075f590b188c6f32ebc2e7bb0dcc2baf5590ca16a343cc4599",
        "2e2bc3d2a5b397572429ba3a0a16076f35f838ea5571aefa780f440678b5e401"),
    114: ("src/test/regress/sql/encoding.sql", 100,
        "92ba4b7b4ac59582300192383d50caee85b9f9be4d5a50a6969becfe5cccacc0",
        "820ce7d2e1237373060512004b19f0d397040df4cbacea4cee3d2164e918842c"),
    162: ("src/test/regress/sql/incremental_sort.sql", 69,
        "dfd9a49add15d069d8cfe8fa273f70763d63f82f9b96593ecf8c367f310866b2",
        "1e2f018da392fcb1878bec437be2704a0673282c9ba3f04a11017c7525956b96"),
    163: ("src/test/regress/sql/incremental_sort.sql", 92,
        "4da7edbf43c5b22d56a319412d9b6c1eed8131dc83251ec03b344883d8f3ff80",
        "62492c77cf62a5118d60a280e237bd01483bb8e15e13169974a5042e1b58e04e"),
    172: ("src/test/regress/sql/join_hash.sql", 15,
        "3db480c55f0d889167c05fbaec3a8b3e68041beca30cd005f8106859040979cd",
        "4184ed30e2cf0d779a3226b2c4452303a8434bb60a38042b47d7dd448fdabf49"),
    233: ("src/test/regress/sql/plpgsql.sql", 1429,
        "0b9f056e92c4116db530b3bb90a49d6578a3e08fe69744ad3b35d929a3953d29",
        "5111e0f2f925c8dccadbb87329291602666bd07d4c1b10041e822cde81d3a6ef"),
    262: ("src/test/regress/sql/plpgsql.sql", 1834,
        "8b164b080a4628c672b0ee98ff3ebdb34727157cbd6ce2cc3ff8df6953dfa006",
        "5ca104bb5bacb86d048966ddaa214e1ec757e0bb3aeddec2e406976cd2c0fb85"),
    264: ("src/test/regress/sql/plpgsql.sql", 1877,
        "eb2a8a799e1b960d7d6293543c355d6d0ac6ff8b4314b080311d286d3f5e8522",
        "f70bc0c8db9b911b10f9e362a6459cd054fa41fbccd7310b4e64198ed5f5b1d3"),
    266: ("src/test/regress/sql/plpgsql.sql", 1897,
        "f6dee42a6efb315302f724550e8577c4a651ae25645ecd439b7963d9e19588fa",
        "9192b31ca6c4c3ce0e7d2f2d2539ff70b9c4459dd456ec3f4f72106dcfcdf306"),
    359: ("src/test/regress/sql/plpgsql.sql", 3211,
        "f500922254535a28e24167b86b938b858b364ae6e8cb7b70635cceb384f11d49",
        "2a19f6b222e8e68379f89c3277af4e971bc3965bb09f3e0ca520c6848f7e712f"),
    374: ("src/test/regress/sql/plpgsql.sql", 3367,
        "3bb7ffcb43dacb6321259f3ab9e18e7ccc33aa2bb23aa6dd00b371717b2d8f14",
        "5b1034fc2bce50507eeed86a226eb26ea534eb4a200aa939501db5e57d39eee5"),
    375: ("src/test/regress/sql/plpgsql.sql", 3385,
        "b0a98f5645f6e8d747919257994aae4412559b68b191beb54b83d75196a27066",
        "183ba53823d76f54ebfe40d5863bd6f7b0068d7cd4399fb99f856ae6c5a632d0"),
    391: ("src/test/regress/sql/plpgsql.sql", 3664,
        "1621fa5f353f5b5a850be5a6aeefe31ee9f1847e5f6b0a5058de92214480f595",
        "47c1f1fe243e4b3829ca283411625eaf7eabf8dd01d1133eaf60b157b82a56da"),
    392: ("src/test/regress/sql/plpgsql.sql", 3684,
        "960fa70e41a7f4e0bb97f022071c0f849b348cd9e347a6efb740b4aa7603e096",
        "c44a8277e03a4cdf8cf4567456c929a260d1b61ef9b3e5984820586a036fe0bc"),
    428: ("src/test/regress/sql/plpgsql.sql", 4182,
        "10766739aaffdd884893ca180d33d0bb4d4ee7ab3554c283ec4f5b664dace35c",
        "bbb6513d94b96b148a4e25188bc5646332ae86110751bf38c9e348f5d8aee57a"),
    429: ("src/test/regress/sql/plpgsql.sql", 4194,
        "669996bb94c4f6ac75290146891671ba3b657c4ac5e01d05819e629dd4eab94a",
        "c134d4c6c780c2c83fdcce96424ec46767b994bce12477f8174a1752adcf1152"),
    43: ("src/test/modules/test_extensions/sql/test_extensions.sql", 79,
        "29810b9e5569b49ed72c64818dee93058d19f1a7c3fc9c0af64df5ac393b90c2",
        "93c7c1eff5f0696d0223d56481f84ddb1559363a59c9dcceddb338aa80849081"),
    431: ("src/test/regress/sql/plpgsql.sql", 4237,
        "10766739aaffdd884893ca180d33d0bb4d4ee7ab3554c283ec4f5b664dace35c",
        "bbb6513d94b96b148a4e25188bc5646332ae86110751bf38c9e348f5d8aee57a"),
    432: ("src/test/regress/sql/plpgsql.sql", 4249,
        "669996bb94c4f6ac75290146891671ba3b657c4ac5e01d05819e629dd4eab94a",
        "c134d4c6c780c2c83fdcce96424ec46767b994bce12477f8174a1752adcf1152"),
    463: ("src/test/regress/sql/privileges.sql", 1288,
        "3c0c4d8fe02925cd69a49cb4b5fa1e9ab4f5d6b3cfd6ae21c67219d087f79100",
        "4b4260473db0c492891c48cda17e371323d8683cf497f8d8dba846b0fed96108"),
    494: ("src/test/regress/sql/stats.sql", 779,
        "cfe80781cf26d097e8e825e5f079e22584b0fa1b297a5253a934186664bfde42",
        "550567303ba0e54e6ffd9e27f38df7005c68a03fc19af7f289e7164c6ccdc209"),
    5: ("contrib/intarray/sql/_int.sql", 80,
        "e04cdab3a402a5ec3cad418276a9d5964d8aa7fb52524726c1cb5a3cea737f15",
        "8a92897ee93fdd212cd9f134f7c87953aedf4e123cd3275aadd3810802159ee6"),
    6: ("contrib/ltree/sql/ltree.sql", 257,
        "72c04dadc0f18624d283585dfc1fec57c450d801ab843f57a164a04c760fb9bb",
        "10775a5701ae450e4ac23f812add05361336f185a70d0afdc85095558e14bdf3"),
    87: ("src/test/regress/sql/conversion.sql", 60,
        "f60abd5163dd25d2c04c67880dccb2522cb12aa0db2e9a636c49c1a3bdec8b35",
        "0852b569ff0fbcd696af3db0021446331a4c78a4b55ef6894418936480347f4e"),
}
CASES = Counter()
INLINE = {1, 5, 6}
LOOKUPS = {
    114: ("test_encoding('UTF8','case',NULL::bytea)", ["UTF8", "case", None], "test_valid_server_encoding"),
    162: ("explain_analyze_inc_sort_nodes_without_memory('SELECT 1')", ["SELECT 1"], "explain_analyze_inc_sort_nodes"),
    163: ("explain_analyze_inc_sort_nodes_verify_invariants('SELECT 1')", ["SELECT 1"], "explain_analyze_inc_sort_nodes"),
    262: ("sp_add_user('sample')", ["sample"], "sp_id_user"),
    264: ("use_refcursor('abc'::refcursor)", ["abc"], "return_unnamed_refcursor"),
    266: ("refcursor_test1(NULL::refcursor)", [None], "return_refcursor"),
    374: ("stacked_diagnostics_test()", [], "zero_divide"),
    375: ("stacked_diagnostics_test()", [], "raise_test"),
    392: ("error2('table_name')", ["table_name"], "error1"),
    428: ("outer_func(42)", [42], "inner_func"),
    429: ("outer_outer_func(42)", [42], "outer_func"),
    431: ("outer_func(42)", [42], "inner_func"),
    432: ("outer_outer_func(42)", [42], "outer_func"),
}
KINDS = {
    **dict.fromkeys(LOOKUPS, "callee-lookup"),
    32: "backend-polling", 387: "callee-lookup",
    1: "range-argument", 5: "query-type-limit", 6: "query-type-limit", 43: "type-resolution",
    87: "conversion-retry", 172: "recursive-invocation", 233: "recursive-invocation",
    359: "type-resolution", 391: "guarded-callee", 463: "trigger-callee", 494: "type-resolution",
}


HELPERS = {
    3600: ("src/test/regress/sql/plpgsql.sql", 3600,
        "2c363be1fd7a6afeb435bfb0f97814b230d46b3f2f952e2ff5e8f7c89dd81bfd",
        "d8c9c8ec77b3961aea6c3733364c6c727a50600c618990f5f61e687be397f1f0"),
    3352: ("src/test/regress/sql/plpgsql.sql", 3352,
        "9fc8d25db22c811cc38f26e697b002b8172ddc22bf35ff8d27ae97eed31a4a2a",
        "e9a300584a3463ea654c2b12d94317ca5555bea0a03dee6e05cc7faa68c8e34d"),
    3359: ("src/test/regress/sql/plpgsql.sql", 3359,
        "df1431d293305d622d8263add4f01cbe380492c62207a61ba6c6d266b846b584",
        "2cb1e28cbc042db81e3e61d8f63e7cef23e2009844f86e6375f373f70c74d13b"),
    4168: ("src/test/regress/sql/plpgsql.sql", 4168,
        "9fafc50e5dd706cc9dbb6852eb7772e28d5c4b28882ab996cc512e138a2acb3c",
        "983bbebb8a2c38db521148bb73053dbf9e671eb0fe67f2c58c53adda09f36951"),
    4215: ("src/test/regress/sql/plpgsql.sql", 4215,
        "f5bb2b0dd51e84a7a9a15884c94a71bbd10c40d3e2df89939f493e8bc9a7ff46",
        "a9fd055f833249893d9685903d134e17db3e651b5de2e0641d24891441342ad4"),
}


def forms(pins=PINS):
    paths = {source: path for source, path, _ in vendored_sources()}
    assert PINS.keys() == KINDS.keys()
    for k, (source, line, digest, printed) in pins.items():
        text = paths[source].read_text()
        sql, = (text[a:b] for tag, a, b in source_spans(text)
                if tag == "sql" and text.count("\n", 0, a) + 1 == line)
        pair = sql, canonical(sql)
        assert tuple(hashlib.sha256(s.encode()).hexdigest() for s in pair) == (digest, printed), k
        yield k, pair


def verify(path, k, sql, schema, state, field=None, expected=None):
    from check_plpgsql_creation_actions_cli import check_registration
    CASES[state] += 1
    path.write_text(json.dumps(schema))
    flags = ["--schema", str(path)]
    for tier, good, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
        proc = invoke(["--assurance", tier, *flags], stdin=sql)
        doc = json.loads(proc.stdout)
        assert proc.returncode == EXIT_CODES[doc["status"]], (k, doc)
        if k not in INLINE:
            creation = doc.pop("creationAssurance")
            check_registration(EXE, schema, sql, creation)
            assert doc["stage"] == "plpgsql-body"
        if state == "open":
            if k in INLINE:
                assert doc["status"] == bad and doc["externalConditions"]
                assert doc["diagnostic"]["code"] == ("postgresql.42883" if k == 1 else "postgresql.42704")
                assert doc["bodyLookup"]["stage"] == "plpgsql-first-use"
            else:
                from check_initial_pl_bodies_cli import ALL
                from plpgsql_body_context import symbolic_body
                initial = ALL[PINS[k][2]][2]
                assert doc["bodyContext"]["site"] == ("trigger" if k == 463 else "call")
                assert doc["status"] == (good if initial == "00000" else bad), (k, doc)
                if initial != "00000":
                    assert doc["diagnostic"]["code"] == "postgresql." + initial, (k, doc)
                assert symbolic_body(doc)["status"] == "unsupported", (k, doc)
            prior = ("plpgsql_expression" if k in (32, 387) else
                     "cast_type" if k in (5, 6, 43, 359, 494) else
                     "table_function_descriptor" if k == 87 else "function_signature")
            diagnostic = doc["bodyLookup" if k in INLINE else "bodyContext"]["priorDiagnostic"]
            assert diagnostic["code"] == prior
            claim = doc["staticContract"]
            assert claim["kind"] == KINDS[k] and claim["conditions"] and claim["obligations"]
            if k == 387:
                assert claim["callee"] == "leaker_2" and claim["caughtIfMissing"]
            if k in LOOKUPS:
                assert claim["callee"] == LOOKUPS[k][2] and claim["caughtIfMissing"] == (k in (374, 375))
        elif state == "outside":
            assert doc["status"] == "unsupported" and field not in doc and "staticContract" not in doc, (k, doc)
        else:
            assert doc["status"] == (good if state == "00000" else bad) and doc["externalConditions"], (k, doc)
            if state != "00000":
                assert doc["diagnostic"]["code"] == "postgresql." + state, (k, doc)
            assert doc[field] == expected, (k, field, doc[field], expected)
            assert "staticContract" not in doc
        if tier == "contract":
            contract = doc
            if k not in INLINE:
                registration = creation
    typed = invoke(["--postgres-typed", *flags], stdin=sql)
    assert typed.returncode == 0
    item, = json.loads(typed.stdout)["statements"]
    if k in INLINE:
        comp = item["static"]["inlineCompilation"]
        assert comp["stage"] == "plpgsql-inline-compilation" and comp["status"] == "valid"
        assert item["static"] == {**contract, "inlineCompilation": comp}
    else:
        assert item["static"] == {**registration, "bodyAssurance": contract}


def execute(db, cmd, state="00000", params=None, required=None, context=None):
    try:
        with db.transaction():
            out = db.execute(cmd, params)
            rows = out.fetchall() if out.description else []
    except psycopg.Error as e:
        assert e.sqlstate == state, (e, state)
        assert required is None or required in e.diag.message_primary, (e, required)
        assert context is None or context in e.diag.context, (e, context)
        return []
    assert state == "00000", (state, cmd, rows)
    return rows


def missing(db, name):
    assert db.execute("""SELECT has_schema_privilege('public','USAGE')
      AND NOT EXISTS (SELECT FROM pg_proc WHERE proname=%s)
      AND NOT EXISTS (SELECT FROM pg_type WHERE typname=%s)""", (name, name)).fetchone() == (True,)
    return absence(name)


def absent_call(db, path, k, sql, original):
    call, args, fn = LOOKUPS[k]
    state = "00000" if k in (374, 375) else "42883"
    schema = dict(tables=[], routineInvocationArguments=args, routineRegistry=registry(original),
                  plpgsqlRoutineAbsence=missing(db, fn))
    result = dict(stage="function-invocation", rule="closed-callee-lookup", selfRegistry=True,
                  callee=fn, sqlstate="42883", caught=state == "00000")
    notes = []

    def receive(diag):
        notes.append(diag.message_primary)
    db.add_notice_handler(receive)
    try:
        out = execute(db, "SELECT " + call, state, required=fn)
    finally:
        db.remove_notice_handler(receive)
    if state == "00000":
        result["diagnosticCount"] = 3
        assert out == [("",)] and len(notes) == 1 and f"function {fn}() does not exist" in notes[0]
    verify(path, k, sql, schema, state, "concreteInvocation", result)
    bad = deepcopy(schema)
    bad["plpgsqlRoutineAbsence"]["visibleType"] = True
    verify(path, k, sql, bad, "outside", "concreteInvocation")


def recursive(db, path, k, sql, original):
    def check(args, command, result, state, expected, registered):
        schema = dict(tables=[], routineInvocationArguments=args)
        if registered:
            schema["routineRegistry"] = registry(original)
        output = execute(db, command, state, args)
        if state == "00000":
            assert output == [(result,)], (k, output, result)
        report = dict(stage="function-invocation", selfRegistry=registered, **expected)
        verify(path, k, sql, schema, state, "concreteInvocation", report)
    if k == 233:
        for n, tail in [(-1, 4), (2, None), (3, 0), (32, -1)]:
            value = None if tail is None else ",".join(map(str, [*range(n, 0, -1), tail]))
            check([n, tail], "SELECT recursion_test(%s::int,%s::int)", value, "00000",
                  dict(rule="countdown", steps=max(0, n), value=value), n > 0)
        verify(path, k, sql, dict(tables=[], routineInvocationArguments=[1, 2]), "outside", "concreteInvocation")
    elif k == 172:
        hit = {"Node Type": "Hash"}
        bad = {"Plans": None}
        for x, value in [({}, None), (hit, hit), ({"Plans": [{}, hit, bad]}, hit), ({"Plans": [bad, hit]}, False)]:
            raw = json.dumps(x, separators=(",", ":"), sort_keys=True)
            expected = dict(rule="json-descent")
            if value is not False:
                expected["value"] = value
            check([raw], "SELECT find_hash(%s::json)", value, "22023" if value is False else "00000",
                  expected, "Plans" in x)
    else:
        fn = "sql_recurse"
        for n in (0, None, 2):
            schema = dict(tables=[], routineInvocationArguments=[n])
            report = dict(stage="function-invocation", rule="float8-branch", selfRegistry=n == 2)
            if n == 2:
                schema.update(routineRegistry=registry(original), plpgsqlRoutineAbsence=missing(db, fn))
                report.update(callee=fn, calleeArgument=n - 1)
                execute(db, "SELECT recurse(%s::float8)", "42883", (n,), fn)
            else:
                report["value"] = n
                assert execute(db, "SELECT recurse(%s::float8)", params=(n,)) == [(n,)]
            verify(path, k, sql, schema, "42883" if n == 2 else "00000", "concreteInvocation", report)


def triggering(db, path, sql):
    fn = "unwanted_grant"
    db.execute("CREATE TABLE probe(i int)")
    db.execute("CREATE TRIGGER tg BEFORE INSERT ON probe FOR EACH ROW EXECUTE FUNCTION sro_trojan()")
    binding, = db.execute(TRIGGER_BINDING).fetchone()
    assert binding["nargs"] == 0 and binding["bytes"] == []
    schema = dict(tables=[dict(schema="public", name="probe", exposeUnqualified=True,
                               columns=[dict(name="i", type="int", nullable=True)])],
                  triggerInvocation=dict(schema="public", table="probe", operation="insert",
                                         timing="before", rowLevel=True),
                  triggerDepth=1, triggerBinding={**binding, "arguments": []},
                  plpgsqlRoutineAbsence=missing(db, fn))
    execute(db, "INSERT INTO probe VALUES(1)", "42883", required=fn, context="at PERFORM")
    assert db.execute("TABLE probe").fetchall() == []
    verify(path, 463, sql, schema, "42883", "triggerCallee",
           dict(stage="trigger-firing", triggerOid=binding["triggerOid"], callee=fn, sqlstate="42883"))
    for bad in ({**schema, "triggerDepth": 2},
                {**schema, "triggerBinding": {**binding, "arguments": [], "typeBits": 6}},
                {**schema, "plpgsqlRoutineAbsence": absence("wrong")}):
        verify(path, 463, sql, bad, "outside", "triggerCallee")


def inline_missing(db, path, sql):
    fn = "connection_parameters"
    schema = dict(tables=[], plpgsqlRoutineAbsence=missing(db, fn))
    # The first argument cannot resolve. No dblink call is executed.
    assert db.execute("SELECT NOT EXISTS (SELECT FROM pg_proc WHERE proname='dblink')").fetchone() == (True,)
    execute(db, sql, "42883", required=fn, context="at PERFORM")
    verify(path, 1, sql, schema, "42883", "rangeArgument",
           dict(callee=fn, outer="dblink", sqlstate="42883", detail="", rethrown=True))
    bad = deepcopy(schema)
    bad["plpgsqlRoutineAbsence"]["complete"] = False
    verify(path, 1, sql, bad, "outside", "rangeArgument")


TYPE = """
SELECT json_build_object('oid',t.oid::bigint,'schema',n.nspname,'kind',t.typtype,'extension',e.extname,
 'version',e.extversion,'inputOid',p.oid::bigint,'input',p.proname,'library',p.probin,
 'symbol',p.prosrc,'language',l.lanname)
FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace JOIN pg_proc p ON p.oid=t.typinput
 JOIN pg_language l ON l.oid=p.prolang JOIN pg_depend d ON d.classid='pg_type'::regclass AND
 d.objid=t.oid AND d.deptype='e' AND d.refclassid='pg_extension'::regclass
 JOIN pg_extension e ON e.oid=d.refobjid WHERE t.oid=to_regtype(%s)
"""


def extension_limits(db, path, k, sql):
    name, ext, n = ("query_int", "intarray", 15) if k == 5 else ("ltxtquery", "ltree", 14)
    schema = dict(tables=[], plpgsqlQueryType=dict(name=name, complete=True, target=None,
                  searchPath=db.execute("SELECT current_schemas(true)").fetchone()[0]))

    def run(form, amount, state):
        execute(db, form, state, context="at PERFORM" if state != "00000" else None)
        row = schema["plpgsqlQueryType"]["target"]
        expected = dict(stage="inline-execution", type=name, typeOid=row["oid"] if row else None,
                        iterations=amount, bytes=2 ** (amount+2) - 1, items=2 ** (amount+1) + 1,
                        offset=(-1 if k == 5 else 1) * 2 ** (amount+1))
        verify(path, k, form, deepcopy(schema), state, "queryTypeLimit", expected)
    assert db.execute("SELECT to_regtype(%s)", (name,)).fetchone() == (None,)
    run(sql, n, "42704")
    db.execute("CREATE EXTENSION " + ext)
    target, = db.execute(TYPE, (name,)).fetchone()
    schema["plpgsqlQueryType"]["target"] = target
    run(sql, n, "54000")
    for amount in (0, n-1):
        variant = sql.replace(str(n) + " LOOP", str(amount) + " LOOP")
        assert variant != sql
        run(variant, amount, "00000")
    for field, value in [("version", "0.0"), ("symbol", "other"), ("inputOid", 0)]:
        bad = deepcopy(schema)
        bad["plpgsqlQueryType"]["target"][field] = value
        verify(path, k, sql, bad, "outside", "queryTypeLimit")


def type_entry(path, k, form, op, name, target, state, **fields):
    schema = dict(tables=[], routineInvocationArguments=[],
                  plpgsqlTypeResolution=dict(operation=op, name=name, target=target, complete=True))
    report = dict(stage="function-invocation", operation=op, name=name, **fields)
    if state != "00000":
        report["sqlstate"] = state
    verify(path, k, form, schema, state, "typeResolution", report)
    bad = deepcopy(schema)
    bad["plpgsqlTypeResolution"]["complete"] = False
    verify(path, k, form, bad, "outside", "typeResolution")


COMPOSITE = """
SELECT json_build_object('oid',t.oid::bigint,'relationOid',t.typrelid::bigint,'schema',n.nspname,
 'kind',t.typtype,'fields',(SELECT json_agg(json_build_array(attname,atttypid::bigint) ORDER BY attnum)
 FROM pg_attribute WHERE attrelid=t.typrelid AND attnum>0 AND NOT attisdropped))
FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace WHERE t.oid='compostype'::regtype
"""


def composite(db, path, sql):
    assert db.execute("SELECT to_regtype('compostype')").fetchone() == (None,)
    execute(db, "SELECT compos()", "42704", required="compostype")
    type_entry(path, 359, sql, "composite", "compostype", None, "42704")
    for columns, state, step, message in [
        ("x int", "42846", "arity", "cannot cast type record"), ("x int,y text,z int", "42846", "arity", "cannot cast type record"),
        ("x int,y int", "22P02", "second-field", '"hello"'), ("x int,y text", "22P02", "return", '"(1,hello)"')
    ]:
        with db.transaction(force_rollback=True):
            db.execute(f"CREATE TYPE compostype AS ({columns})")
            meta, = db.execute(COMPOSITE).fetchone()
            execute(db, "SELECT compos()", state, required=message)
            type_entry(path, 359, sql, "composite", "compostype", meta, state, typeOid=meta["oid"], failedAt=step)


def temporary(db, path, sql):
    for active, state in ((False, "42601"), (True, "0A000")):
        if active:
            db.execute("CREATE TEMP TABLE unused(i int)")
        meta, = db.execute("""SELECT json_build_object(
         'oid',pg_my_temp_schema()::bigint,'display',pg_my_temp_schema()::regnamespace::text,
         'installed',EXISTS(SELECT FROM pg_extension WHERE extname='test_ext4'),
         'available',EXISTS(SELECT FROM pg_available_extensions WHERE name='test_ext4'),
         'superuser',current_setting('is_superuser')::bool)""").fetchone()
        assert not meta["available"] and not meta["installed"] and (meta["oid"] > 0) == active
        observed = []

        def receive(diag):
            observed.append(diag.message_primary)
        db.add_notice_handler(receive)
        try:
            execute(db, "SELECT create_extension_with_temp_schema()", state, context="at EXECUTE")
        finally:
            db.remove_notice_handler(receive)
        cmd = "CREATE EXTENSION test_ext4 SCHEMA " + meta["display"] + " CASCADE;"
        assert observed == ["query " + cmd]
        type_entry(path, 43, sql, "extension", "test_ext4", meta, state, sql=cmd)


def hot_stats(db, path, pair):
    # Keep the populated branch out of the 30-second timeout path.
    db.execute("CREATE TABLE brin_hot(i int)")
    db.execute("INSERT INTO brin_hot VALUES (1)")
    db.execute("UPDATE brin_hot SET i=i+1")
    db.execute("SELECT pg_stat_force_next_flush()")
    db.execute("SELECT pg_stat_clear_snapshot()")
    for sql in pair:
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL search_path=public")
            db.execute("SET LOCAL statement_timeout='2s'")
            db.execute(sql)
            oid, count = db.execute("""SELECT oid::bigint,pg_stat_get_tuples_hot_updated(oid)
                                      FROM pg_class WHERE oid='brin_hot'::regclass""").fetchone()
            assert count > 0
            meta = dict(oid=oid, schema="public", kind="r", hotUpdates=[count])
            execute(db, "SELECT wait_for_hot_stats()")
            type_entry(path, 494, sql, "statistics", "brin_hot", meta, "00000",
                       relationOid=oid, attempts=1, sleeps=0)
            for counts in [[], [0], [count, count], [0]*301]:
                bad = dict(tables=[], routineInvocationArguments=[], plpgsqlTypeResolution=dict(
                    operation="statistics", name="brin_hot", complete=True, target={**meta, "hotUpdates": counts}))
                verify(path, 494, sql, bad, "outside", "typeResolution")


CONVERTER = """
CREATE FUNCTION test_enc_conversion(data bytea, src text, dst text, retry bool, OUT n int, OUT value bytea)
LANGUAGE plpgsql AS $$
BEGIN
  IF src='broken' AND NOT retry THEN
    RAISE EXCEPTION USING ERRCODE='22021', MESSAGE='invalid byte';
  END IF;
  IF retry AND dst='fail' THEN
    RAISE EXCEPTION USING ERRCODE='22P05', MESSAGE='no representation';
  END IF;
  n := CASE WHEN retry THEN 1 ELSE length(data) END;
  value := substr(data,1,n);
END$$
"""


def attempt(db, args, flag):
    step = dict(retry=flag, message=None, validLength=None, output=None)
    try:
        with db.transaction():
            n, out = db.execute("SELECT * FROM test_enc_conversion(%s,%s,%s,%s)", (*args, flag)).fetchone()
        return {**step, "sqlstate": "00000", "validLength": n, "output": list(out)}
    except psycopg.Error as e:
        return {**step, "sqlstate": e.sqlstate, "message": e.diag.message_primary}


def conversions(db, path, sql):
    fn = "test_enc_conversion"
    missing(db, fn)
    args = [bytes([0, 127, 255]), "UTF8", "UTF8"]
    call = "SELECT * FROM test_conv(%s,%s,%s)"
    meta = dict(name=fn, complete=True, visibleType=False, oid=None, arguments=[], columns=[], attempts=[])
    schema = dict(tables=[], routineInvocationArguments=[list(args[0]), *args[1:]], plpgsqlConversionAttempts=meta)
    execute(db, call, "42883", args, fn, "at SQL statement")
    result = dict(first="42883", state="42883", output=None, errorAt=None, message=None)
    verify(path, 87, sql, deepcopy(schema), "42883", "conversionRetry", dict(callee=fn, oid=None, result=result))
    db.execute(CONVERTER)
    oid, inputs, columns = db.execute("""SELECT oid,proargtypes::oid[]::bigint[],proallargtypes[5:6]::bigint[]
        FROM pg_proc WHERE proname='test_enc_conversion' AND NOT proretset AND prorettype='record'::regtype""").fetchone()
    meta.update(oid=oid, arguments=inputs, columns=columns)
    for src, dst, state in [("UTF8", "UTF8", "00000"), ("broken", "UTF8", "00000"), ("broken", "fail", "22P05")]:
        args[1:] = src, dst
        schema["routineInvocationArguments"][1:] = args[1:]
        first = attempt(db, args, False)
        meta["attempts"] = [first]
        if first["sqlstate"] != "00000":
            meta["attempts"].append(attempt(db, args, True))
        rows = execute(db, call, state, args)
        result = dict(first=first["sqlstate"], state=state, output=None, errorAt=None, message=None)
        if rows:
            (output, tail, msg), = rows
            result.update(output=list(output), errorAt=list(tail) if tail is not None else None, message=msg)
        verify(path, 87, sql, deepcopy(schema), state, "conversionRetry", dict(callee=fn, oid=oid, result=result))
        for key, value in [("columns", [17, 23]), ("complete", False), ("attempts", []),
                           ("attempts", [{**first, "retry": True}])]:
            bad = deepcopy(schema)
            bad["plpgsqlConversionAttempts"][key] = deepcopy(value)
            verify(path, 87, sql, bad, "outside", "conversionRetry")


def call_stack(db, path, k, i, pairs, helpers):
    protected = k >= 431
    leaf = helpers[4215 if protected else 4168]
    sources = [pairs[k]]
    names = ["outer_func", "inner_func"]
    if k in (429, 432):
        sources.append(pairs[k-1])
        names.insert(0, "outer_outer_func")
        db.execute(pairs[k-1][i])
    sources.append(leaf)
    db.execute(leaf[i])
    reg = registry(sources[0][0])
    reg["definitions"] = [registry(src[0])["definitions"][0] for src in sources]
    notes = []

    def receive(diag):
        notes.append(diag.message_primary)
    inputs = [None, -1073741824, 1073741823, 1073741824]
    for n in inputs:
        notes.clear()
        state = "22003" if n == 1073741824 else "00000"
        db.add_notice_handler(receive)
        try:
            rows = execute(db, f"SELECT {names[0]}(%s::integer)", state, (n,))
        finally:
            db.remove_notice_handler(receive)
        if state == "00000":
            assert rows == [(None if n is None else 2*n,)]
        entered = [f"calling down into {name}()" for name in names[1:]]
        returned = [f"{name}() done" for name in names[:0:-1]] if rows else []
        final = "lets make sure we didnt break anything"
        split = len(entered)
        assert notes[:split] == entered and notes[split+2:] == [final, *returned], notes
        for context in notes[split:split+2]:
            assert "GET DIAGNOSTICS" in context and all(name+"(integer)" in context for name in names), context
        schema = dict(tables=[], routineInvocationArguments=[n], plpgsqlCallStack=reg)
        result = dict(stack=names, entered=entered, caughtDivisionByZero=protected,
                      contextReads=2, lastNotice=final, returned=returned, value=rows[0][0] if rows else None)
        verify(path, k, pairs[k][i], schema, state, "stackCall", result)
    for tail in [[], [reg["definitions"][0]], [reg["definitions"][-1].replace("2 * $1", "3 * $1")]]:
        bad = {**reg, "definitions": reg["definitions"][:-1] + tail}
        assert bad != reg
        verify(path, k, pairs[k][i], {**schema, "plpgsqlCallStack": bad}, "outside", "stackCall")


def stacked(db, path, k, i, pairs, helpers):
    helper = helpers[3352 if k == 374 else 3359]
    db.execute(helper[i])
    reg = registry(pairs[k][0])
    reg["definitions"] += registry(helper[0])["definitions"]
    schema = dict(tables=[], routineInvocationArguments=[], plpgsqlCallStack=reg)
    notes = []

    def receive(diag):
        notes.append(diag.message_primary)
    db.add_notice_handler(receive)
    try:
        rows = execute(db, "SELECT stacked_diagnostics_test()")
    finally:
        db.remove_notice_handler(receive)
    assert rows == [("",)] and len(notes) == 1
    if k == 374:
        assert notes[0].startswith("sqlstate: 22012, message: division by zero, context: [") and "zero_divide()" in notes[0]
        expected = dict(callee="zero_divide", caught="22012", message="division by zero", exceptionContext=True,
                        diagnostics=["returned_sqlstate", "message_text", "pg_exception_context"])
        change = (":= 0", ":= 1")
    else:
        assert notes == ["message: custom exception, detail: some detail of custom exception, hint: some hint related to custom exception"]
        expected = dict(callee="raise_test", caught="P0001", message="custom exception",
                        detail="some detail of custom exception", hint="some hint related to custom exception",
                        diagnostics=["message_text", "pg_exception_detail", "pg_exception_hint"])
        change = ("raise exception", "raise notice")
    verify(path, k, pairs[k][i], schema, "00000", "stackedCall", expected)
    bad = deepcopy(schema)
    bad["plpgsqlCallStack"]["definitions"][1] = reg["definitions"][1].replace(*change)
    assert bad != schema, helper
    verify(path, k, pairs[k][i], bad, "outside", "stackedCall")


def backend(db, path, sql):
    db.execute("SET LOCAL statement_timeout='2s'")
    for pid in (None, -1, 0, 2147483647):
        schema = dict(tables=[], routineInvocationArguments=[pid])
        if pid and pid > 0:
            count, = db.execute("SELECT count(*) FROM pg_stat_activity WHERE pid = %s", (pid,)).fetchone()
            assert count == 0
            schema["plpgsqlBackendCounts"] = [count]
        assert execute(db, "SELECT wait_for_backend_termination(%s::int)", params=(pid,)) == [("",)]
        verify(path, 32, sql, schema, "00000", "backendPolling", dict(pid=pid, snapshotClears=0, queries=1))
    for counts in [[], [1], [0, 1], [2, 0], [1]*1024 + [0]]:
        verify(path, 32, sql, {**schema, "plpgsqlBackendCounts": counts}, "outside", "backendPolling")


def handled_field(db, path, sql, original, helper, i):
    reg = registry(original)
    schema = dict(tables=[], routineInvocationArguments=[True], routineRegistry=reg,
                  plpgsqlRoutineAbsence=missing(db, "leaker_2"))
    assert execute(db, "SELECT leaker_1(true)") == [(0,)]
    verify(path, 387, sql, schema, "00000", "concreteInvocation",
           dict(stage="function-invocation", rule="closed-callee-lookup", selfRegistry=True,
                callee="leaker_2", sqlstate="42883", caught=True, value=0))
    db.execute(helper[i])
    chain = registry(original)
    chain["definitions"] += registry(helper[0])["definitions"]
    for flag in (False, None, True):
        schema = dict(tables=[], routineInvocationArguments=[flag], plpgsqlCallStack=chain)
        if flag:
            execute(db, "SELECT leaker_2(true)", "P0001", required="fail ...")
        else:
            assert execute(db, "SELECT * FROM leaker_2(%s)", params=(flag,)) == [(1, 1)]
        expected = 0 if flag else 1
        assert execute(db, "SELECT leaker_1(%s)", params=(flag,)) == [(expected,)]
        verify(path, 387, sql, schema, "00000", "handledField",
               dict(callee="leaker_2", caught="P0001" if flag else None,
                    selected=None if flag else 1, value=expected))
    bad = deepcopy(schema)
    bad["plpgsqlCallStack"]["definitions"][1] = chain["definitions"][1].replace("error_code", "wrong_field")
    assert bad != schema
    verify(path, 387, sql, bad, "outside", "handledField")


def exercise(db, path):
    pairs = dict(forms())
    helpers = dict(forms(HELPERS))
    for k, pair in pairs.items():
        for i, sql in enumerate(pair):
            verify(path, k, sql, dict(tables=[]), "open")
            with db.transaction(force_rollback=True):
                db.execute("SET LOCAL search_path=public")
                if k not in INLINE:
                    db.execute(sql)
                if k in LOOKUPS:
                    absent_call(db, path, k, sql, pair[0])
                    if k in (428, 429, 431, 432):
                        call_stack(db, path, k, i, pairs, helpers)
                    elif k in (374, 375):
                        stacked(db, path, k, i, pairs, helpers)
                elif k in (172, 233, 391):
                    recursive(db, path, k, sql, pair[0])
                elif k == 1:
                    inline_missing(db, path, sql)
                elif k in (5, 6):
                    extension_limits(db, path, k, sql)
                elif k == 32:
                    backend(db, path, sql)
                elif k == 387:
                    handled_field(db, path, sql, pair[0], helpers[3600], i)
                elif k == 43:
                    temporary(db, path, sql)
                elif k == 87:
                    conversions(db, path, sql)
                elif k == 359:
                    composite(db, path, sql)
                elif k == 463:
                    triggering(db, path, sql)
                elif k == 494:
                    execute(db, "SELECT wait_for_hot_stats()", "42P01", required="brin_hot")
                    type_entry(path, k, sql, "statistics", "brin_hot", None, "42P01")
                else:
                    raise AssertionError(k)
    hot_stats(db, path, pairs[494])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        exercise(db, Path(tmp) / "schema.json")
    assert CASES == Counter({
        "outside": 138, "open": 52, "00000": 80, "42883": 30, "22003": 8, "42704": 6,
        "42846": 4, "22P02": 4, "54000": 4, "22023": 2, "42601": 2, "0A000": 2,
        "42P01": 2, "22P05": 2,
    }), CASES
    print("PL/pgSQL lookup contracts and supplied executions", dict(CASES))


if __name__ == "__main__":
    main()
