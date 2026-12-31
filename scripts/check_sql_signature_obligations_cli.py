#!/usr/bin/env python3
"""SQL type obligations and composite row arguments under supplied table metadata."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_sql_polymorphic_projection_cli import check_body, SUPPORTED_BODIES
from check_assurance_cli import EXIT_CODES, invoke
from check_initial_database_transitions_cli import local_cluster
from check_language_routines_cli import SNAPSHOT_SQL
from check_vendored_postgresql_cli import source_spans, vendored_sources
from sql_family_context import invocation

CASES = Counter()
# Each source line is keyed by its zero-based index in the SQL source replay.
# Nominal type obligations and previously conditional polymorphic bodies are disjoint.
SITES = {
    "contrib/citext/sql/create_index_acl.sql": (
        (1, 29), (2, 31), (3, 33), (4, 42),
    ),
    "contrib/dblink/sql/dblink.sql": (
        (6, 434), (432, 23),
    ),
    "contrib/pg_stat_statements/sql/level_tracking.sql": (
        (7, 37),
    ),
    "contrib/postgres_fdw/sql/postgres_fdw.sql": (
        (11, 926),
    ),
    "contrib/sepgsql/sql/label.sql": (
        (13, 12), (14, 16), (15, 30), (16, 36),
    ),
    "src/test/modules/test_ddl_deparse/sql/opfamily.sql": (
        (25, 45),
    ),
    "src/test/regress/sql/alter_table.sql": (
        (43, 1898),
    ),
    "src/test/regress/sql/arrays.sql": (
        (45, 549), (46, 554),
    ),
    "src/test/regress/sql/case.sql": (
        (47, 209),
    ),
    "src/test/regress/sql/collate.icu.utf8.sql": (
        (50, 324),
    ),
    "src/test/regress/sql/collate.linux.utf8.sql": (
        (53, 335),
    ),
    "src/test/regress/sql/collate.sql": (
        (55, 193),
    ),
    "src/test/regress/sql/compression.sql": (
        (56, 50),
    ),
    "src/test/regress/sql/create_aggregate.sql": (
        (58, 57), (59, 61), (61, 85), (62, 100), (63, 108),
    ),
    "src/test/regress/sql/create_cast.sql": (
        (67, 25), (68, 50),
    ),
    "src/test/regress/sql/create_function_sql.sql": (
        (94, 192), (103, 272), (104, 275), (105, 280), (109, 326), (114, 365),
        (118, 394), (119, 403), (123, 415),
    ),
    "src/test/regress/sql/create_operator.sql": (
        (125, 145), (126, 163), (128, 199),
    ),
    "src/test/regress/sql/create_procedure.sql": (
        (134, 65), (136, 87), (137, 94), (139, 126), (140, 134), (141, 143),
        (142, 152), (149, 239),
    ),
    "src/test/regress/sql/create_type.sql": (
        (158, 169),
    ),
    "src/test/regress/sql/domain.sql": (
        (159, 176), (160, 775),
    ),
    "src/test/regress/sql/guc.sql": (
        (168, 304), (169, 310),
    ),
    "src/test/regress/sql/inherit.sql": (
        (170, 273),
    ),
    "src/test/regress/sql/join.sql": (
        (171, 1591), (172, 1594), (173, 1610),
    ),
    "src/test/regress/sql/misc.sql": (
        (174, 134), (175, 139), (176, 144), (178, 154), (179, 159), (180, 164),
        (181, 169), (182, 174), (183, 179), (184, 184),
    ),
    "src/test/regress/sql/multirangetypes.sql": (
        (185, 723), (188, 741), (189, 747), (190, 754), (191, 766), (193, 833),
        (194, 839), (195, 845), (196, 850), (197, 856), (198, 862),
    ),
    "src/test/regress/sql/object_address.sql": (
        (203, 50),
    ),
    "src/test/regress/sql/plpgsql.sql": (
        (204, 3676),
    ),
    "src/test/regress/sql/polymorphism.sql": (
        (207, 6), (208, 15), (209, 23), (210, 33), (212, 48), (213, 56),
        (214, 64), (215, 74), (217, 89), (219, 102), (220, 110), (221, 129),
        (222, 137), (223, 145), (224, 153), (225, 161), (226, 169), (227, 216),
        (229, 223), (231, 230), (232, 233), (233, 237), (234, 241), (236, 561),
        (237, 623), (238, 626), (239, 661), (240, 678), (241, 690), (250, 791),
        (268, 934), (269, 1005), (270, 1017), (271, 1028), (272, 1042), (273, 1055),
        (275, 1071), (276, 1084), (278, 1100), (279, 1111), (280, 1125),
    ),
    "src/test/regress/sql/privileges.sql": (
        (290, 937), (291, 944), (292, 945), (293, 946), (294, 989), (295, 994),
        (296, 995), (297, 996), (298, 1275), (299, 1277), (301, 1324),
    ),
    "src/test/regress/sql/rangefuncs.sql": (
        (310, 6), (314, 124), (315, 135), (318, 235), (323, 361), (326, 386),
        (327, 394), (328, 400), (330, 410), (331, 419), (340, 532), (341, 550),
        (344, 586), (345, 597), (346, 610), (347, 621), (348, 632), (349, 659),
        (350, 666), (355, 764), (356, 773), (357, 784),
    ),
    "src/test/regress/sql/rangetypes.sql": (
        (358, 501), (361, 519), (362, 525), (363, 532), (365, 605), (366, 610),
        (367, 617), (368, 623), (369, 628),
    ),
    "src/test/regress/sql/returning.sql": (
        (373, 142), (374, 151),
    ),
    "src/test/regress/sql/rowsecurity.sql": (
        (375, 2228), (376, 2239), (377, 2250), (378, 2261), (379, 2272), (380, 2285),
    ),
    "src/test/regress/sql/rowtypes.sql": (
        (381, 344), (382, 348), (383, 370), (384, 374), (385, 378), (386, 382),
        (387, 414),
    ),
    "src/test/regress/sql/select_parallel.sql": (
        (395, 469), (396, 473),
    ),
    "src/test/regress/sql/subscription.sql": (
        (399, 243),
    ),
    "src/test/regress/sql/transactions.sql": (
        (411, 54),
    ),
    "src/test/regress/sql/typed_table.sql": (
        (414, 9), (415, 60),
    ),
    "src/test/regress/sql/updatable_views.sql": (
        (416, 413),
    ),
    "src/test/regress/sql/vacuum.sql": (
        (417, 49), (418, 51),
    ),
    "src/test/regress/sql/window.sql": (
        (424, 1551), (425, 1555), (426, 1559), (427, 1583), (428, 1587), (429, 1591),
        (431, 1890),
    ),
}
NOMINAL = {
    3, 4, 25, 43, 47, 58, 59, 67, 68, 125, 126, 128, 137, 158, 159,
    170, 171, 172, 173, 174, 175, 176, 178, 179, 180, 181, 182, 183, 184, 290,
    291, 292, 294, 295, 296, 310, 314, 315, 318, 344, 345, 346, 347, 348, 349,
    350, 355, 356, 357, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383,
    384, 385, 386, 387, 414, 415, 416,
}
RAW = "c1469e63e9d6ce603134512ead7943d5e56ebe0b53574a201a486d220f02fdcc"
# Definition 46 (unnest2) preserves the comma between range functions.
# The other 193 printed declarations are unchanged.
PRINTED = "501629a60c14c0b046f3a367ba5dc07931bdc295b1916d7dc0f82191bd376392"


EXTRA = {
    1: ("00000", "set-search-path"),
    7: ("00000", "show"),
    94: ("42P13", "as-and-inline"),
    104: ("42P01", "regclass-input"),
    105: ("42P01", "regclass-input"),
    109: ("00000", "window"),
    123: ("42P13", "two-as-strings"),
    134: ("42883", "procedure-inputs"),
    136: ("42883", "procedure-inputs"),
    149: ("42P13", "window"),
    168: ("22023", "setting"),
    169: ("22023", "setting"),
    203: ("42704", "transform"),
    293: ("42704", "composite-default"),
    297: ("42704", "composite-default"),
    298: ("00000", "grant"),
    301: ("00000", "grant"),
    395: ("22023", "setting"),
    396: ("22023", "setting"),
    399: ("00000", "subscription"),
    411: ("0A000", "setting"),
    417: ("00000", "analyze"),
    431: ("00000", "window-projection"),
}


def snapshot(db, name, register=True):
    state = db.execute(SNAPSHOT_SQL.format(existing="n.nspname='public'")).fetchone()[0]
    state.update(registerSql=register, closedLanguages=["sql"], closedRoutines=[name], absentInternal=[],
                 absentLibraries=[], libraries=state["libraries"] or [])
    return dict(tables=[], languageRoutineState=state)


def special_input(db, path, k, sql, decl):
    if k in {293, 297}:
        for fields, state in [({"a": "int", "b": "int"}, "00000"), ({"a": "int"}, "22P02"),
                              ({"a": "int", "b": "int", "c": "int"}, "22P02")]:
            with db.transaction(force_rollback=True):
                t = table(db, "priv_testtype1", **fields)
                creation(db, sql, state)
                verify(path, k, sql, dict(tables=[t]), state, "boundInput", dict(name="priv_testtype1", field="a"))
    elif k in {104, 105}:
        for ddl in [None, "CREATE SEQUENCE functest1", "CREATE TABLE functest1 (id integer)"]:
            with db.transaction(force_rollback=True):
                if ddl:
                    db.execute(ddl)
                schema = snapshot(db, decl["name"], register=False)
                state = "00000" if ddl else "42P01"
                creation(db, sql, state)
                verify(path, k, sql, schema, state, "boundInput", {"name": "functest1", "default": k == 104})
                if not ddl:
                    partial = dict(schema["languageRoutineState"], visibleRelations=None)
                    verify(path, k, sql, dict(tables=[], languageRoutineState=partial), "outside")
    elif k in {134, 136}:
        stub = ("CREATE PROCEDURE public.ptest1(x text) LANGUAGE SQL AS 'SELECT 1'" if k == 134 else
                "CREATE PROCEDURE public.ptest4a(INOUT a int,INOUT b int) LANGUAGE SQL AS 'SELECT $1,$2'")
        for defs, state in [([], "42883"), ([stub], "00000" if k == 134 else "0A000")]:
            with db.transaction(force_rollback=True):
                for definition in defs:
                    db.execute(definition)
                creation(db, sql, state)
                schema = dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=defs))
                verify(path, k, sql, schema, state)
    elif k == 431:
        verify(path, k, sql, {"tables": []}, "00000", "windowProjection", True)
    else:
        verify(path, k, sql, snapshot(db, decl["name"]), EXTRA[k][0])
        if k in {168, 169}:
            with db.transaction(force_rollback=True):
                db.execute("CREATE TEXT SEARCH CONFIGURATION no_such_config (COPY=pg_catalog.simple)")
                creation(db, sql, "00000")
                verify(path, k, sql, snapshot(db, decl["name"]), "00000")


# The stubs exercise declaration-time lookup only, including the dblink
# expansion. No extension handler, body or external call is executed.
CALLEES = {
    2: ("setter", "", "boolean", "projection"),
    13: ("sepgsql_getcon", "", "text", "projection"),
    14: ("sepgsql_getcon", "", "text", "projection"),
    15: ("sepgsql_getcon", "", "text", "projection"),
    16: ("sepgsql_setcon", "text", "boolean", "projection"),
    56: ("fipshash", "text", "text", "array-aggregate"),
    103: ("functest_is_4a", "", "integer", "parameter-default"),
    114: ("voidtest1", "integer", "integer", "projection"),
    204: ("recurse", "float8", "float8", "projection"),
    299: ("unwanted_grant", "", "integer", "held-cursor"),
    418: ("do_analyze", "", "integer", "from-function"),
    432: ("setenv", "text,text", "integer", "projection"),
}


def callee(k, path, db, sql):
    name, args, output, site = CALLEES[k]
    stub = f"CREATE FUNCTION public.{name}({args}) RETURNS {output} LANGUAGE sql AS 'SELECT NULL::{output}'"
    for definitions, state in [([], "42883"), ([stub], "00000")]:
        with db.transaction(force_rollback=True):
            if k == 2:
                db.execute("CREATE SCHEMA s")
            for definition in definitions:
                db.execute(definition)
            creation(db, sql, state)
            schema = dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=definitions))
            existing = k in {13, 14, 15} or (state == "00000" and k in {2, 16, 204})
            verify(path, k, sql, schema, state, None if existing else "sqlCallee", [name, site])
    if k in {16, 56, 103, 114, 299, 418, 432}:
        # The same empty registry closes both usable schemas.
        # check_sql_callee_paths_cli.py compares this result with PostgreSQL.
        verify(path, k, sql, dict(tables=[], routineRegistry=dict(searchPath=["alt", "public"], definitions=[])),
               "42883", "sqlCallee", [name, site])
        # A temporary namespace cannot stand in for a usable application schema.
        verify(path, k, sql, dict(tables=[], routineRegistry=dict(searchPath=["pg_temp", "public"], definitions=[])),
               "outside")


def pinned():
    paths = {source: path for source, path, _ in vendored_sources()}
    selected = {}
    for source, entries in SITES.items():
        text = paths[source].read_text()
        wanted = dict((line, k) for k, line in entries)
        for tag, begin, end in source_spans(text):
            k = wanted.get(text.count("\n", 0, begin) + 1)
            if k == 432 and tag == "psql-variable":
                # The fixed psql expansion from check_sql_source_bodies.client_bodies.
                body = "'SELECT setenv(''PGSERVICEFILE'', ''/fixture/dblink/'' || $1)'"
                selected[k] = text[begin:end].replace(":'fnbody'", body)
            if tag == "sql" and k is not None:
                assert k not in selected
                selected[k] = text[begin:end]
    keys = sorted(selected)
    assert len(keys) == 194 and len(NOMINAL) == 67 and NOMINAL.issubset(keys)
    raw = [selected[k] for k in keys]
    assert digest(raw) == RAW
    return keys, raw


def digest(rows):
    return hashlib.sha256(json.dumps(rows).encode()).hexdigest()


def expected_slots(d):
    slots = []

    def slot(t, site, position=None, label=None, mode=None):
        name = t["name"]
        array = isinstance(name, dict) and "array" in name
        if array:
            name = name["array"]["element"]
        if isinstance(name, dict):
            ref = name["named"]
            if ref["identifier"] not in {"bool", "int4", "int8", "float8"}:
                slots.append(dict(site=site, position=position, label=label, mode=mode,
                                  name=ref["identifier"], schema=ref["schema"], array=array))
    for i, a in enumerate(d["arguments"], 1):
        slot(a["type"], "argument", i, a["name"], {"input": "in", "inout": "inout"}[a["mode"]])
    r = d["result"]
    if "scalar" in r:
        slot(r["scalar"]["type"], "result")
    if "setOf" in r:
        slot(r["setOf"]["element"], "result")
    if "table" in r:
        for i, (name, t) in enumerate(r["table"]["columns"], 1):
            slot(t, "table-column", i, name)
    assert slots
    return slots


def initial_state(k):
    if k in EXTRA:
        return EXTRA[k][0]
    if k in CALLEES:
        return "3F000" if k == 2 else "42883"
    if k in {119, 323}:
        return "42P13"
    return ("3F000" if k in {3, 4, 43} else "42704") if k in NOMINAL else "00000"


def nominal_request(k, doc):
    """Check the selected type completion before comparing the open request."""
    from check_sql_signature_actions_cli import INDICES, inspect, prior
    inspect(INDICES[sorted(NOMINAL).index(k)], doc)
    return prior(doc)


def table_request(doc):
    from check_table_source_lookup_cli import previous
    assert doc["status"] == "invalid" and doc["externalConditions"]
    assert doc["diagnostic"]["code"] == "postgresql.42883"
    assert doc["tableSourceLookup"] == dict(name="do_analyze", rule="sql-body", sqlstate="42883",
                                           priorReason="table_function_descriptor")
    return previous(doc)


BODY_LOOKUPS = (set(EXTRA) | set(CALLEES)) - {1, 94, 134, 136, 149, 417, 418, 431}


def body_request(k, doc):
    """Compare both the registration and any distinct first-use error."""
    from check_body_lookup_cli import previous
    assert k in BODY_LOOKUPS and doc["externalConditions"], (k, doc)
    invocation = k in {7, 298, 301, 399}
    state = "42704" if invocation else initial_state(k)
    assert doc["stage"] == ("sql-invocation" if invocation else "sql-creation")
    if k in {123, 203}:
        assert doc["standaloneRoutine"]["rule"] == "registration"
        assert doc["staticContract"]["rule"] == EXTRA[k][1]
        assert doc["diagnostic"]["code"] == "postgresql." + state
        return previous(doc)
    assert doc["bodyLookup"]["stage"] == doc["stage"]
    if state == "00000":
        assert doc["status"] in ("valid", "checked") and doc["outputColumns"] == [], (k, doc)
    else:
        assert doc["status"] in ("invalid", "rejected") and doc["diagnostic"]["code"] == "postgresql." + state, (k, doc)
    if doc["staticContract"]["kind"] == "sql-installation":
        assert doc["bodyLookup"]["registration"] == doc["staticContract"]["freshRegistration"]
    return previous(doc)


def compare(k, doc, d):
    if k in BODY_LOOKUPS:
        doc = body_request(k, doc)
    elif k in NOMINAL:
        doc = nominal_request(k, doc)
    elif k in {134, 136}:
        from check_procedure_transitions_cli import body_request as procedure_request
        doc = procedure_request(k, doc)
    elif k == 418:
        doc = table_request(doc)
    elif k == 417:
        from check_catalog_maintenance_cli import body_request as maintenance_request
        doc = maintenance_request(doc)
    assert doc["status"] == "unsupported", (k, doc)
    claim = doc["staticContract"]
    assert claim["conditions"] and claim["obligations"]
    if k in EXTRA:
        state, rule = EXTRA[k]
        if k in {104, 105, 134, 136, 293, 297}:
            assert claim["kind"] == rule and claim["stage"] == "conditional-sql-body"
            if k in {134, 136}:
                assert claim["detail"]["inputSlots"] == ([[1], [1]] if k == 134 else [[2, 1]])
                assert claim["detail"]["inoutPositions"] == ([] if k == 134 else [1, 2])
        else:
            assert claim["kind"] == "sql-installation" and claim["rule"] == rule, (k, claim)
            assert claim["routine"] == d["name"] and "languageRoutineState" in claim["obligations"]
            registration = claim["freshRegistration"]
            if state == "00000":
                assert registration["status"] == "valid" and registration["languageOid"] == 14
            else:
                assert registration == {"status": "invalid", "diagnostic": "postgresql." + state}
    elif k in CALLEES:
        name, _, _, site = CALLEES[k]
        assert claim["kind"] == "sql-callee" and claim["stage"] == "conditional-sql-body"
        assert (claim["lookup"]["callee"], claim["lookup"]["site"]) == (name, site)
        assert "routineRegistry" in claim["obligations"]
    elif k in NOMINAL:
        assert doc["diagnostic"]["code"] == "routine_signature"
        assert claim["kind"] == "sql-signature" and claim["stage"] == "conditional-sql-creation"
        assert claim["freshRegistration"]["status"] == "invalid"
        assert claim["freshRegistration"]["sqlstate"] == initial_state(k)
        assert (claim["routine"], claim["schema"], claim["replace"]) == (d["name"], d["schema"], d["replace"])
        assert claim["routineKind"] == ("procedure" if d["result"] == "procedure" else "function")
        assert claim["requiredTypes"] == expected_slots(d), (k, claim["requiredTypes"], expected_slots(d))
        assert ("array-type-identity" in claim["obligations"]) == any(s["array"] for s in expected_slots(d))
    else:
        assert doc["diagnostic"]["code"] == "routine_polymorphic_invocation"
        assert claim["kind"] == "polymorphic" and claim["stage"] == "conditional-sql-body"
        assert claim["specialization"]["callerSupplied"] is False
        assert "resolved-input-types" in claim["obligations"]
        assert len(claim["inputs"]) == sum(a["mode"] != "output" for a in d["arguments"])


def typed(path, batch):
    proc = invoke(["--postgres-typed", "--schema", str(path)], stdin="\n".join(batch))
    assert proc.returncode == 0 and not proc.stderr, (proc.returncode, proc.stderr)
    rows = json.loads(proc.stdout)["statements"]
    assert len(rows) == len(batch)
    return rows


def statements(path, forms):
    return [item for i in range(0, len(forms), 24) for item in typed(path, forms[i:i+24])]


def verify(path, k, sql, schema, state, field=None, expected=None):
    CASES[state] += 1
    path.write_text(json.dumps(schema))
    for tier, good, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
        proc = invoke(["--assurance", tier, "--schema", str(path)], stdin=sql)
        doc = json.loads(proc.stdout)
        assert proc.returncode == EXIT_CODES[doc["status"]] and not proc.stderr, (k, doc)
        if state == "open":
            compare(k, check_body(doc, tier, SUPPORTED_BODIES[k]) if k in SUPPORTED_BODIES else doc, expected)
        elif state == "outside":
            assert doc["status"] == "unsupported" and "staticContract" not in doc, (k, doc)
        else:
            assert doc["status"] == (good if state == "00000" else bad), (k, doc)
            if field:
                assert doc["stage"] == "sql-body" and doc["externalConditions"]
            if state != "00000":
                assert doc["diagnostic"]["code"] == "postgresql." + state, (k, doc)
            assert "staticContract" not in doc
            if field == "sqlCallee":
                assert [doc[field]["callee"], doc[field]["site"]] == expected, (k, doc)
            elif field:
                assert doc[field] == expected, (k, doc, expected)
        if tier == "contract":
            contract = doc
    assert typed(path, [sql])[0]["static"] == contract


def creation(db, sql, expected):
    # CREATE only. No installed source body is invoked.
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql)
        except psycopg.Error as error:
            assert error.sqlstate == expected, (sql, error, expected)
            return
        assert expected == "00000", (sql, expected)


def table(db, relation, **columns):
    db.execute(f"CREATE TABLE {relation}(" + ",".join(f"{col} {t}" for col, t in columns.items()) + ")")
    return dict(schema="public", name=relation, exposeUnqualified=True,
                columns=[dict(name=n, type=t, nullable=True) for n, t in columns.items()])


def specialize(db, path, k, sql):
    if k in {174, 178, 179, 180, 181, 182}:
        src, dest, column = ("person", "hobbies_r", "person") if k == 174 else ("hobbies_r", "equipment_r", "hobby")
        origin = "positional" if k in {174, 178} else "routine" if k in {179, 180} else "argument"
        expected = dict(table=dest, column=column, field="name", binding=origin, output=[column, "payload"])
        for left, right, state in (("int", "int", "00000"), ("text", "text", "00000"),
                                   ("text", "int", "42883"), ("int", "text", "42883")):
            with db.transaction(force_rollback=True):
                tables = [table(db, src, name=right), table(db, dest, **{column: left, "payload": "int"})]
                creation(db, sql, state)
                verify(path, k, sql, dict(tables=tables), state, "filteredRow", expected)
                if left == right == "int":
                    verify(path, k, sql, dict(tables=tables[:1]), "outside")
    if k in {173, 355}:
        src, col = ("onek", "unique2") if k == 173 else ("int8_tbl", "q2")
        for t, state in (("int", "00000"), ("text", "42P13")):
            with db.transaction(force_rollback=True):
                tables = [table(db, src, **{col: t})]
                creation(db, sql, state)
                verify(path, k, sql, dict(tables=tables), state, "projectionVolatility", "immutable")


def fresh(k, sql, supplied):
    # Supplying even an empty table list changes the lookup assumptions.
    proc = invoke(["--postgres-typed"], stdin=sql)
    assert proc.returncode == 0 and not proc.stderr
    item, = json.loads(proc.stdout)["statements"]
    result = item["static"]
    if k == 6:
        assert result["status"] == "valid" and result["stage"] == "sql-creation"
        # The public overload shares a name and input OID with pg_catalog.unnest.
        proc = result["outputRoutine"]
        assert (proc["schema"], proc["name"], proc["args"]) == ("public", "unnest", [2277])
        body = result["bodyAssurance"]
        assert body["status"] == "valid" and body["familyContext"]["schema"] == "public"
        assert body["polymorphicContainers"] == supplied["polymorphicContainers"]
        assert "familyContext" not in supplied
        assert invocation(body)["staticContract"] == supplied["invocationAssurance"]["staticContract"]
    elif k == 431:
        assert result["status"] == "valid" and result["stage"] == "sql-body"
    else:
        assert result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + initial_state(k)


def exercise(db, path):
    keys, raw = pinned()
    path.write_text('{"tables":[]}')
    original = statements(path, raw)
    printed = [row["canonical"] for row in original]
    assert digest(printed) == PRINTED
    second = statements(path, printed)
    assert Counter(item["static"]["status"] for item in original) == {
        "valid": 132, "invalid": 62}
    counts = Counter()
    for i, k in enumerate(keys):
        for sql, item in [(raw[i], original[i]), (printed[i], second[i])]:
            decl = next(iter(item["ast"].values()))["definition"]
            creation(db, sql, initial_state(k))
            counts[initial_state(k)] += 1
            if k in {3, 6, 58, 94, 104, 119, 134, 149, 168, 293, 323, 431}:
                fresh(k, sql, item["static"])
            if k in {119, 323}:
                failure = "column-assignment" if k == 119 else "projection-width"
                verify(path, k, sql, {"tables": []}, "42P13", "parameterResultFailure", failure)
                continue
            if k in EXTRA:
                special_input(db, path, k, sql, decl)
                if k == 431:
                    continue
            if k in {94, 149}:
                # The supplied snapshot and the initial-catalog check now
                # agree. Keep the separate language inventory check above.
                verify(path, k, sql, {"tables": []}, "42P13")
                doc = item["static"]
                assert doc["stage"] == "sql-creation" and doc["externalConditions"]
                assert doc["declarationExclusion"]["routine"] == decl["name"]
                assert doc["declarationExclusion"]["rule"] == (
                    "conflicting-bodies" if k == 94 else "procedure-option")
                continue
            if k == 1:
                doc = item["static"]
                assert doc["status"] == "valid" and doc["stage"] == "sql-body" and doc["externalConditions"]
                assert doc["settingPlan"] == [dict(command="SET", key="search_path", local=False,
                                                  action=dict(kind="identifier", name="s"))]
                claim = doc["sqlInstallation"]
                assert claim["kind"] == "sql-installation" and claim["rule"] == EXTRA[k][1]
                assert claim["routine"] == decl["name"] and "languageRoutineState" in claim["obligations"]
                assert claim["freshRegistration"] == dict(status="valid", languageOid=14, argumentOids=[], resultOid=16)
                continue
            if k in SUPPORTED_BODIES:
                pending = check_body(item["static"], "contract", SUPPORTED_BODIES[k])
                compare(k, pending, decl)
                if k in {6, 429}:
                    verify(path, k, sql, {"tables": []}, "open", expected=decl)
                continue
            compare(k, item["static"], decl)
            if k in {3, 58, 104, 134, 137, 174, 299, 355, 356, 386, 411}:
                verify(path, k, sql, {"tables": []}, "open", expected=decl)
            specialize(db, path, k, sql)
            if k in CALLEES:
                callee(k, path, db, sql)
        if k in BODY_LOOKUPS or k in {1, 134, 136, 417, 418} or k in SUPPORTED_BODIES or k in NOMINAL:
            assert original[i]["static"] == second[i]["static"]
            continue
        if k in {119, 323, 431}:
            continue
        field = "declarationExclusion" if k in {94, 149} else "staticContract"
        assert original[i]["static"][field] == second[i]["static"][field]
    assert counts == {"00000": 196, "3F000": 8, "42883": 26, "42704": 134, "42P13": 10, "42P01": 4, "22023": 8, "0A000": 2}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        exercise(db, Path(tmp) / "schema.json")
    assert CASES == {
        "open": 26, "outside": 30, "00000": 86, "42883": 66, "42P13": 18,
        "42P01": 4, "0A000": 4, "22023": 8, "42704": 2, "22P02": 8,
    }, CASES
    print("194 supplied-table SQL definitions, 132 valid and 62 invalid, both forms. Additional controls", dict(CASES))


if __name__ == "__main__":
    main()
