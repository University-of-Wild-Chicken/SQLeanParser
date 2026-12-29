#!/usr/bin/env python3
"""Replay temporary DDL, partition triggers, file snapshots and stored DROP INDEX on private PostgreSQL 16.15."""
import argparse
from collections import Counter
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_initial_database_transitions_cli import local_cluster
from check_object_owner_cli import ROLES, catalog_row as owner_row
from check_plpgsql_trigger_bodies_cli import TRIGGER_BINDING
from check_plpgsql_trigger_transfer_cli import catalog_columns, catalog_row
from check_procedure_call_cli import canonical
from check_vendored_postgresql_cli import source_spans, vendored_sources

PINS = {
    ("transactions", 413): (
        "1abbb13cddf5217481f4618019110f29018db78ca5fda3143ee1e2ea3abe6e90",
        "68c8778e4504c1789e431736a1a597252a97e577979435559ffd80eb34dc4f51"),
    ("transactions", 416): (
        "31ad2f18df0c06be238f038afd9a0fe63ec98cd80736eec849ae7e007e7f23c9",
        "00ce44c44512dd1dc995d94b09f8fe9a03e463a08dbfe409030eb74bf79ec28c"),
    ("temp", 106): (
        "f1c7de64a40604dd497ddedaa7ec7548b45d198b9b46e140ea71653471318e70",
        "d5d482c5d90bff0aa6170543bb871279ef4cdb0a36d858122ae74f1b3855efb0"),
    ("plancache", 59): (
        "daf1a8a331d71197b30a849059153e8ba243f85b261e627312703e229f1a75e7",
        "19f22a1950dbfd476221b739667747d79adb28824f7d52bc055c2d2bfb03dcdc"),
    ("plancache", 146): (
        "19e4bebc757a6f2fc42b09faf547fbc7e0f0539a4327e476fe9d4b1ac06098f2",
        "2a5d8e5791432548e71e8330aab16dfc2430dc7fa3b49d3acb68be295d770cdb"),
    ("matview", 236): (
        "d6f05d537dae56406cbb55954b78258ee23648cf166245a6ac53551fe949ac6e",
        "8898580afc6839eb04bbc020a516017b0cbf64e3e23f6ee3a07c671eefaf62f6"),
    ("alter_table", 2958): (
        "a9ef566bb61d77833e2805466a3458849621438abe0c1b58a81e9cf331cccae2",
        "bc52e47cc6272d18edfcb383f19084b8a1dc363536eb2c7ede89a089674d225d"),
    ("create_table", 690): (
        "5a1909e0a69089ffffd04662237ded9bdaf05f29cae36b7a4d58b503f2935d93",
        "b7d0c5ca6009f0afb873cfb2db292acd605650d0e5a3eb2ed23cfc4ce92ff2e1"),
    ("create_index", 1005): (
        "90856b71749ba7d58d3dfed51cb108d235a287c42f7c4f06088701c1e845ac15",
        "00831173881f1efccba4ffffa95bf070870e2d170c644559b9faacade373d96b"),
    ("create_index", 1018): (
        "d3b1a4aac5eb03e6804051ce3f9670a2d7135570cfa5154b170a49a7fc21a28f",
        "95a4c1def32cf8ca651f3cc6c504fe76d99d9bb9e9573d18ae8e5d6de1cac4a7"),
}


def sources():
    paths = {source: path for source, path, _ in vendored_sources()}
    for (name, line), pins in PINS.items():
        text = paths[f"src/test/regress/sql/{name}.sql"].read_text()
        raw, = (text[a:b] for tag, a, b in source_spans(text)
                if tag == "sql" and text.count("\n", 0, a) + 1 == line)
        pair = raw, canonical(raw)
        assert tuple(hashlib.sha256(s.encode()).hexdigest() for s in pair) == pins
        yield line, pair


PARENT = """
SELECT json_build_object(
  'relationOid',c.oid::bigint,'strategy',p.partstrat,'partattrs',p.partattrs::text,
  'opclass',n.nspname || '.' || o.opcname,'column',a.attname,'attributeCount',c.relnatts,
  'partitionCount',(SELECT count(*) FROM pg_inherits WHERE inhparent=c.oid),
  'permanent',c.relpersistence='p','owner',c.relowner=current_user::regrole,
  'superuser',current_setting('is_superuser')::bool,'rls',c.relrowsecurity,
  'searchPath',current_schemas(true))
FROM pg_partitioned_table p JOIN pg_class c ON p.partrelid=c.oid
 JOIN pg_opclass o ON p.partclass[0]=o.oid JOIN pg_namespace n ON o.opcnamespace=n.oid
 JOIN pg_attribute a ON a.attrelid=c.oid AND a.attnum=p.partattrs[0]
WHERE c.oid=%s::regclass
"""

NAMESPACE = """
SELECT json_build_object('creationSchema',current_schema,'namespaces',current_schemas(false),
  'searchPath',current_schemas(false),'createSchemas',current_schemas(false),
  'relations',(SELECT json_agg(ARRAY['public',relname] ORDER BY relname)
               FROM pg_class WHERE relnamespace='public'::regnamespace),
  'types',(SELECT json_agg(ARRAY['public',typname] ORDER BY typname)
           FROM pg_type WHERE typnamespace='public'::regnamespace))
"""


def firing(db, sql, attach, duplicate, zero):
    tag = "attach" if attach else "create"
    parent = "tab_part_" + tag
    child = parent + "_1"
    db.execute("SET LOCAL search_path=public")
    db.execute(f"CREATE TABLE {parent} (a int) PARTITION BY LIST(a)")
    if duplicate:
        db.execute(f"CREATE TABLE {child} (a int)")
    db.execute(sql)
    db.execute(f"CREATE TRIGGER tg BEFORE INSERT ON {parent} FOR EACH STATEMENT "
               f"EXECUTE FUNCTION func_part_{tag}()")
    binding, = db.execute(TRIGGER_BINDING.replace("public.probe", "public." + parent)).fetchone()
    assert binding["nargs"] == 0 and binding["bytes"] == [] and binding["typeBits"] == 6
    cols = catalog_columns(json.dumps(db.execute(catalog_row(parent)).fetchone()[0]), [("a", "int")])
    schema = dict(tables=[dict(name=parent, schema="public", exposeUnqualified=True, columns=cols)],
                  triggerInvocation=dict(schema="public", table=parent, timing="before",
                                         operation="insert", rowLevel=False),
                  triggerBinding={**binding, "arguments": []}, triggerDepth=1,
                  triggerPartition=db.execute(PARENT, (parent,)).fetchone()[0],
                  tableNamespace=db.execute(NAMESPACE).fetchone()[0])
    state = "42P07" if duplicate and attach else "55006"
    failed = ("CREATE TABLE" if duplicate else "ALTER TABLE ATTACH PARTITION") if attach else (
        "CREATE TABLE PARTITION OF")
    try:
        with db.transaction():
            db.execute(f"INSERT INTO {parent} " + ("SELECT 1 WHERE false" if zero else "VALUES (1)"))
    except psycopg.Error as e:
        assert e.sqlstate == state and "at EXECUTE" in e.diag.context
        command = e.diag.context.split('"')[1]
        assert command.startswith("alter table" if attach and not duplicate else "create table")
        assert ("partition of" in command) == (not attach)
    else:
        raise AssertionError("The trigger should fail before tuple routing")
    assert db.execute(NAMESPACE).fetchone()[0] == schema["tableNamespace"]
    return schema, state, dict(stage="trigger-firing", parent=parent, child=child, bound=1,
                               triggerOid=binding["triggerOid"], failedCommand=failed,
                               position=2 if attach and not duplicate else 1, sqlstate=state)


def trigger_controls(schema):
    for key, field, value in [
        ("triggerBinding", "functionName", "wrong"), ("triggerBinding", "typeBits", 7),
        ("triggerBinding", "kind", "r"), ("triggerBinding", "enabled", "D"),
        ("triggerPartition", "strategy", "r"), ("triggerPartition", "relationOid", 1),
        ("triggerPartition", "opclass", "pg_catalog.int8_ops"), ("triggerPartition", "rls", True),
        ("triggerPartition", "searchPath", ["public"]), ("triggerPartition", "partitionCount", 1),
        ("tableNamespace", "relations", []), ("tableNamespace", "types", []),
        ("tableNamespace", "createSchemas", []),
    ]:
        bad = deepcopy(schema)
        bad[key][field] = value
        yield bad
    yield {**schema, "triggerDepth": 2}
    yield {**schema, "triggerImages": {}}


SETUP = """
SET LOCAL search_path=public;
CREATE TABLE root(a int, b text) PARTITION BY LIST(a);
CREATE TABLE branch PARTITION OF root FOR VALUES IN (1) PARTITION BY LIST(b);
CREATE TABLE leaf PARTITION OF branch FOR VALUES IN ('a');
CREATE TABLE other PARTITION OF root DEFAULT;
CREATE INDEX ix ON root(a);
CREATE TABLE plain (a int);
CREATE TABLE "select" (a int) PARTITION BY LIST(a);
"""

LIVE = """
SELECT json_build_object(
 'complete',bool_and(c.relpersistence='p' AND NOT c.relrowsecurity AND
                     COALESCE(NOT h.inhdetachpending,true) AND c.relispartition=(h.inhparent IS NOT NULL)),
 'searchPath',current_schemas(true),'superuser',current_setting('is_superuser')::bool,
 'log',NULL,
 'nodes',json_agg(json_build_object('parentOid',coalesce(h.inhparent::bigint,0),
  'row',json_build_object('oid',c.oid::bigint,'relname',c.relname,'relfilenode',c.relfilenode::bigint,
        'relkind',c.relkind,'reltoastrelid',c.reltoastrelid::bigint)) ORDER BY c.oid))
FROM pg_class c LEFT JOIN pg_inherits h ON c.oid=h.inhrelid
WHERE c.relnamespace='public'::regnamespace
"""

LOG = """
SELECT json_build_object('name','snap',
  'columns',(SELECT json_agg(json_build_array(attname,format_type(atttypid,atttypmod)) ORDER BY attnum)
             FROM pg_attribute WHERE attrelid='public.snap'::regclass AND attnum>0 AND NOT attisdropped),
  'rows',(SELECT coalesce(json_agg(row_to_json(s) ORDER BY s.oid),'[]') FROM (SELECT oid::bigint,relname,relfilenode::bigint,relkind,reltoastrelid::bigint FROM snap) s))
"""


def template(sql):
    match = re.search(r"format\s*\(\s*'(.*?)',\s*\w+", sql, re.S)
    assert match
    return match[1].replace("''", "'")


def observe(db, args, fmt, state, relation=None, supplied=None):
    capture = len(args) == 2
    live = db.execute(LIVE).fetchone()[0]
    live["log"] = supplied
    schema = dict(tables=[], routineInvocationArguments=args, plpgsqlPartitionTree=live)
    params = ",".join(["%s::text"] * len(args))
    sql = None if None in args else db.execute(f"SELECT format(%s,{params})", (fmt, *args)).fetchone()[0]
    result = dict(stage="invocation", operation="capture" if capture else "compare", sql=sql)
    func = "create_relfilenode_part" if capture else "compare_relfilenode_part"
    try:
        with db.transaction():
            output = db.execute(f"SELECT * FROM {func}({params})", args).fetchall()
    except psycopg.Error as e:
        assert e.sqlstate == state and ("EXECUTE" if capture else "RETURN QUERY") in e.diag.context, (state, args, e)
        if relation is not None:
            assert f'"{relation}"' in e.diag.message_primary
            result["relation"] = relation
    else:
        assert state == "00000", (args, output)
        if capture:
            result["log"] = db.execute(LOG).fetchone()[0]
        else:
            result["rows"] = [dict(relname=n, relkind=k, state=v) for n, k, v in output]
    return schema, state, result


def tree_controls(schema):
    for field, value in [("complete", False), ("searchPath", ["public"]), ("superuser", False)]:
        bad = deepcopy(schema)
        bad["plpgsqlPartitionTree"][field] = value
        yield bad
    for field, value in [("relkind", "v"), ("oid", 0), ("relfilenode", 4), ("relname", "pg_class")]:
        bad = deepcopy(schema)
        bad["plpgsqlPartitionTree"]["nodes"][0]["row"][field] = value
        yield bad
    for modify in ("duplicate", "dangling", "reverse", "mismatch"):
        bad = deepcopy(schema)
        rows = bad["plpgsqlPartitionTree"]["nodes"]
        if modify == "duplicate":
            rows.append(rows[0])
        elif modify == "dangling":
            rows[0]["parentOid"] = 999999
        elif modify == "reverse":
            rows.reverse()
        else:
            leaf = next(r for r in rows if r["row"]["relkind"] == "i")
            leaf["parentOid"] = rows[0]["row"]["oid"]
        yield bad
    args = schema["routineInvocationArguments"]
    for values in ([], ["other.name", *args[1:]], ["pg_class", *args[1:]]):
        yield {**schema, "routineInvocationArguments": values}
    yield {**schema, "routineInvocationNulls": [True] * len(args)}
    if schema["plpgsqlPartitionTree"]["log"]:
        for k, value in [("name", "other"), ("columns", []), ("rows", [{}])]:
            bad = deepcopy(schema)
            bad["plpgsqlPartitionTree"]["log"][k] = value
            yield bad
        bad = deepcopy(schema)
        bad["plpgsqlPartitionTree"]["log"] = None
        yield bad


CASES = Counter()


def verify(path, sql, schema, field, state, expected=None):
    from check_plpgsql_creation_actions_cli import check_registration
    CASES[state] += 1
    path.write_text(json.dumps(schema))
    flags = ["--schema", str(path)]
    trigger = field == "partitionBlock"
    kind = {"partitionBlock": "partition-block", "partitionTree": "partition-tree",
            "storedIndexDrop": "stored-index-drop", "temporaryPlan": "temporary-plan",
            "temporaryCheck": "temporary-check", "temporaryInsert": "temporary-insert"}[field]
    for tier, good, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
        proc = invoke(["--assurance", tier, *flags], stdin=sql)
        model = json.loads(proc.stdout)
        assert proc.returncode == EXIT_CODES[model["status"]]
        if field == "temporaryCheck":
            creation = None
            assert "creationAssurance" not in model and "catalogUnchanged" not in model
        else:
            creation = model.pop("creationAssurance")
            check_registration(EXE, schema, sql, creation)
            assert model["stage"] == "plpgsql-body"
        if state == "open" and field == "temporaryCheck":
            action = model["inlineTransition"]
            info = action["requirements"]
            assert model["status"] == good and model["externalConditions"] and action["sqlstate"] is None
            assert info["stage"] == "inline-execution" and info["kind"] == kind and info["count"] == 100
            assert info["conditions"] and info["obligations"] and action["temporary"]["dropAtCommit"]
        elif state in ("open", "guard", "control"):
            from plpgsql_body_context import symbolic_body
            if state == "open":
                first = "42P01" if trigger else "42883" if field == "temporaryInsert" else None
                assert model["bodyContext"]["site"] == ("trigger" if trigger else "call")
                assert model["status"] == (bad if first else good), model
                if first:
                    assert model["diagnostic"]["code"] == "postgresql." + first
            else:
                assert "bodyContext" not in model
            obligation = symbolic_body(model)
            assert obligation["status"] == "unsupported" and field not in model, model
            failure = "plpgsql_" + kind.replace("-", "_")
            prior = "ddl_shape" if field in ("temporaryPlan", "temporaryInsert") else "plpgsql_dynamic_sql"
            assert obligation["diagnostic"]["code"] == (failure if state == "guard" else prior), model
            if state == "open":
                info = model["staticContract"]
                assert info["kind"] == kind
                assert info["conditions"] and info["obligations"]
                if trigger:
                    assert info["stage"] == "trigger-firing"
                    assert all(k in info for k in ("parent", "child", "bound", "commands"))
                elif field == "temporaryInsert":
                    assert info["stage"] == "invocation" and info["callee"] == "invert"
                elif field == "storedIndexDrop":
                    assert info["stage"] == "invocation" and info["index"] == TARGET and info["guarded"]
                else:
                    assert info["stage"] == "invocation" and info["operation"] == expected
            else:
                assert "staticContract" not in model
        else:
            assert model["status"] == (good if state == "00000" else bad) and model["externalConditions"], model
            assert model[field] == expected, (model, expected)
            if state != "00000":
                assert model["diagnostic"]["code"] == "postgresql." + state
            if trigger:
                assert model["triggerInvocationChecked"]
        if tier == "contract":
            contract, registration = model, creation
    typed = invoke(["--postgres-typed", *flags], stdin=sql)
    assert typed.returncode == 0, typed.stderr
    statement, = json.loads(typed.stdout)["statements"]
    if field == "temporaryCheck":
        comp = statement["static"]["inlineCompilation"]
        assert comp["stage"] == "plpgsql-inline-compilation" and comp["status"] == "valid"
        assert statement["static"] == {**contract, "inlineCompilation": comp}
    else:
        assert statement["static"] == {**registration, "bodyAssurance": contract}


TARGET = "mvtest_drop_idx"
DIRECT = "CREATE TABLE t(i int); CREATE INDEX mvtest_drop_idx ON t(i)"
MATERIALIZED = """
CREATE MATERIALIZED VIEW drop_idx_matview AS SELECT 1 AS i WHERE mvtest_drop_the_index();
CREATE UNIQUE INDEX mvtest_drop_idx ON drop_idx_matview(i)
"""


def drop_catalog(db):
    owners, = db.execute("""SELECT json_build_object('database',current_database(),'actor',current_user,
      'sessionUser',session_user,'roles',(""" + ROLES.replace("ACTOR", "current_user") + """),
      'searchPath',current_schemas(true),'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace
      WHERE has_schema_privilege(current_user,oid,'USAGE')))""").fetchone()
    owners["objects"] = [o for o, in db.execute(owner_row(
        "pg_class", "o.relname", "relowner", "o.relname='mvtest_drop_idx'",
        ns="relnamespace", kind="o.relkind")).fetchall()]
    assert len(owners["objects"]) <= 1
    names = dict(owners=owners, signatures=[], relations=[], members=[])
    graph = dict(names=names, columns=[], temporarySchema=None, additional=[], dependencies=[],
                 closed=[], pinned=[])
    if owners["objects"]:
        oid = owners["objects"][0]["oid"]
        obj = dict(catalog="pg_class", oid=oid, subId=0)
        graph["closed"] = [obj]
        for a, b, c, x, y, z, kind in db.execute("""
          SELECT classid::regclass::text,objid,objsubid,refclassid::regclass::text,refobjid,refobjsubid,deptype
          FROM pg_depend WHERE (classid='pg_class'::regclass AND objid=%s)
                            OR (refclassid='pg_class'::regclass AND refobjid=%s)""", (oid, oid)):
            left = dict(catalog=a, oid=b, subId=c)
            right = dict(catalog=x, oid=y, subId=z)
            graph["dependencies"].append(dict(dependent=left, referenced=right, kind=kind))
            for address in (left, right):
                if address != obj and address not in graph["additional"]:
                    graph["additional"].append(address)
    return dict(tables=[], routineInvocationArguments=[], objectDropState=dict(
        graph=graph, closedNames=[["pg_class", TARGET]], inTransactionBlock=True))


def drop_cases(db, path, pair):
    for sql in pair:
        verify(path, sql, dict(tables=[]), "storedIndexDrop", "open")
        for setup, state in [("", "00000"), (DIRECT, "00000"), (MATERIALIZED, "00000"),
                             ("CREATE TABLE mvtest_drop_idx (i int)", "42809"),
                             ("CREATE TABLE t(i int CONSTRAINT mvtest_drop_idx PRIMARY KEY)", "2BP01")]:
            with db.transaction(force_rollback=True):
                db.execute("SET LOCAL search_path=public")
                db.execute(sql)
                if setup:
                    db.execute(setup)
                schema = drop_catalog(db)
                result = dict(stage="invocation", index=TARGET, sql="DROP INDEX IF EXISTS " + TARGET)
                try:
                    with db.transaction():
                        value, = db.execute("SELECT mvtest_drop_the_index()").fetchone()
                except psycopg.Error as e:
                    assert e.sqlstate == state and result["sql"] in e.diag.context, (state, e)
                    assert schema == drop_catalog(db)
                    result["sqlstate"] = state
                else:
                    assert state == "00000" and value is True
                    assert db.execute("SELECT to_regclass('mvtest_drop_idx')").fetchone() == (None,)
                    result.update(removed=schema["objectDropState"]["graph"]["closed"], result=value)
                verify(path, sql, schema, "storedIndexDrop", state, result)
                if setup == DIRECT:
                    for key, value in (("closedNames", []), ("inTransactionBlock", False)):
                        bad = deepcopy(schema)
                        bad["objectDropState"][key] = value
                        verify(path, sql, bad, "storedIndexDrop", "guard")
                    for key, value in (("closed", []), ("temporarySchema", "pg_temp_3")):
                        bad = deepcopy(schema)
                        bad["objectDropState"]["graph"][key] = value
                        verify(path, sql, bad, "storedIndexDrop", "guard")
        # In the upstream reproducer, the call succeeds but the caller
        # can no longer find its required unique index. Rollback restores it.
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL search_path=public")
            db.execute(sql)
            db.execute(MATERIALIZED)
            before = drop_catalog(db)
            try:
                with db.transaction():
                    db.execute("REFRESH MATERIALIZED VIEW CONCURRENTLY drop_idx_matview")
            except psycopg.Error as e:
                assert e.sqlstate == "XX000" and "suitable unique index" in e.diag.message_primary
                assert before == drop_catalog(db)
            else:
                raise AssertionError("Concurrent refresh should lose its required unique index")
    other = pair[0].replace("mvtest_drop_idx'", "mvtest_drop_idx CASCADE'")
    assert other != pair[0]
    verify(path, other, dict(tables=[]), "storedIndexDrop", "control")


TEMPORARY = """
SELECT json_build_object(
  'complete', NOT EXISTS (SELECT FROM pg_class WHERE relnamespace=pg_my_temp_schema()
                           AND relkind NOT IN ('r','v')),
  'publicEmpty', NOT EXISTS (SELECT FROM pg_class WHERE relnamespace='public'::regnamespace),
  'canCreate', has_database_privilege(current_database(),'TEMP'),
  'relations',COALESCE((SELECT json_agg(json_build_object(
    'name',c.relname,'kind',c.relkind,'source',(
       SELECT DISTINCT base.relname
       FROM pg_rewrite rw JOIN pg_depend d ON d.classid='pg_rewrite'::regclass AND d.objid=rw.oid
         JOIN pg_class base ON d.refclassid='pg_class'::regclass AND d.refobjid=base.oid
       WHERE rw.ev_class=c.oid AND base.oid<>c.oid))
    ORDER BY c.oid) FROM pg_class c WHERE c.relnamespace=pg_my_temp_schema()),'[]'))
"""


def temporary_call(db, path, sql, args, notices, failure=None, guard=False):
    snapshot = db.execute(TEMPORARY).fetchone()[0]
    schema = dict(tables=[], routineInvocationArguments=args, plpgsqlTemporary=snapshot)
    cmd = "SELECT cache_test(%s::int4)" if args else "SELECT cachebug()"
    operation, target = ("sum", "t1") if args else ("series", "temptable")
    result = dict(stage="invocation", operation=operation, table=target)
    notices.clear()
    try:
        with db.transaction():
            value, = db.execute(cmd, args).fetchone()
    except psycopg.Error as e:
        state, command = failure
        assert e.sqlstate == state and "at SQL statement" in e.diag.context, (state, e)
        assert db.execute(TEMPORARY).fetchone()[0] == snapshot
        result.update(sqlstate=state, failedCommand=command)
    else:
        assert not failure
        state = "00000"
        after = db.execute(TEMPORARY).fetchone()[0]
        result["relations"] = after["relations"]
        if args:
            assert value == (args[0] or 0) + 36 and after == snapshot
            result["result"] = value
        else:
            table = db.execute("SELECT * FROM temptable ORDER BY f1")
            col, = table.description
            rows = [v for v, in table.fetchall()]
            assert rows == [1, 2, 3] and col.name == "f1" and col.type_code == 23
            assert rows == [v for v, in db.execute("SELECT * FROM vv ORDER BY f1")]
            assert all(code == "00000" for code, _ in notices)
            values = sorted(msg for _, msg in notices if msg.isdecimal())
            assert values == ["1", "2", "3"]
            result.update(view="vv", column=col.name, rows=rows, noticeValues=values)
    verify(path, sql, schema, "temporaryPlan", state, result)
    if guard:
        for k in ("complete", "publicEmpty", "canCreate"):
            verify(path, sql, {**schema, "plpgsqlTemporary": {**snapshot, k: False}}, "temporaryPlan", "guard")
        wrong = [2147483648] if args else [None]
        verify(path, sql, {**schema, "routineInvocationArguments": wrong}, "temporaryPlan", "guard")
        malformed = dict(name="extra", kind="v", source="missing")
        verify(path, sql, {**schema, "plpgsqlTemporary": {**snapshot, "relations": [malformed]}},
               "temporaryPlan", "guard")


def temporary_cases(db, path, pairs):
    notices = []

    def receive(diag):
        notices.append((diag.sqlstate, diag.message_primary))
    db.add_notice_handler(receive)
    try:
        for sql in pairs[59]:
            verify(path, sql, dict(tables=[]), "temporaryPlan", "open", "sum")
            with db.transaction(force_rollback=True):
                db.execute("SET LOCAL search_path=public")
                db.execute(sql)
                for arg in (4, None, -2147483648, 2147483611, 2147483612, 2147483647):
                    failure = ("22003", "SELECT INTO") if (arg or 0) > 2147483611 else None
                    temporary_call(db, path, sql, [arg], notices, failure, guard=arg == 4)
                db.execute("CREATE TEMP TABLE t1(f1 int)")
                temporary_call(db, path, sql, [2147483647], notices, ("42P07", "CREATE TEMP TABLE"))
        for sql in pairs[146]:
            verify(path, sql, dict(tables=[]), "temporaryPlan", "open", "series")
            for setup, failure in [
                ("", None), ("CREATE TEMP TABLE temptable(f1 int)", None),
                ("CREATE TEMP TABLE vv(f1 int)", ("42P07", "CREATE TEMP VIEW")),
                ("CREATE TEMP VIEW temptable AS SELECT 1 AS f1", ("42809", "DROP TABLE")),
            ]:
                with db.transaction(force_rollback=True):
                    db.execute("SET LOCAL search_path=public")
                    db.execute(sql)
                    if setup:
                        db.execute(setup)
                    temporary_call(db, path, sql, [], notices, failure, guard=not setup)
                    if not failure:
                        temporary_call(db, path, sql, [], notices)
                        assert ("00000", "drop cascades to view vv") in notices
        for raw, find, replace in [(pairs[59][0], "sum(f1)", "avg(f1)"),
                                    (pairs[146][0], "notice '%'", "notice 'n %'")]:
            other = raw.replace(find, replace)
            assert other != raw
            verify(path, other, dict(tables=[]), "temporaryPlan", "control")
    finally:
        db.remove_notice_handler(receive)


def generated_cases(db, path, pair):
    raw, printed = pair
    fmt = raw.split("$cmd$")[1]
    for sql in (raw, printed):
        verify(path, sql, dict(tables=[]), "temporaryCheck", "open")
        for seed, duplicate in [(0.25, False), (-0.75, True)]:
            # Measure the aggregate once and rewind the private generator.
            # Compare the actual stored CHECK expression before commit.
            with db.transaction(force_rollback=duplicate):
                db.execute("SET LOCAL search_path=public")
                if duplicate:
                    db.execute("CREATE TEMP TABLE temptest (col int)")
                state = db.execute(TEMPORARY).fetchone()[0]
                db.execute("SELECT setseed(%s)", (seed,))
                text, = db.execute("""SELECT string_agg(g.i::text || ':' || random()::text, '|')
                                        FROM generate_series(1,100) g(i)""").fetchone()
                cmd, = db.execute("SELECT format(%s,%s::text)", (fmt, text)).fetchone()
                db.execute("SELECT setseed(%s)", (seed,))
                try:
                    with db.transaction():
                        db.execute(sql)
                except psycopg.Error as e:
                    assert duplicate and e.sqlstate == "42P07" and "at EXECUTE" in e.diag.context
                else:
                    assert not duplicate
                    stored, = db.execute("""SELECT pg_get_expr(conbin,conrelid)
                        FROM pg_constraint WHERE conrelid='temptest'::regclass AND contype='c'""").fetchone()
                    assert stored == f"(col < '{text}'::text)"
                    assert db.execute("TABLE temptest").fetchall() == []
            assert db.execute("SELECT to_regclass('temptest')").fetchone() == (None,)
            schema = dict(tables=[], plpgsqlTemporary=state, plpgsqlGeneratedCheck=text)
            expected = dict(stage="inline-execution", table="temptest", column="col", sql=cmd,
                            created=not duplicate, dropAtCommit=not duplicate)
            verify(path, sql, schema, "temporaryCheck", "42P07" if duplicate else "00000", expected)
            if not duplicate:
                for value in (None, "1:0.5", text.replace("|2:", "|1:", 1), text + "'"):
                    bad = {**schema, "plpgsqlGeneratedCheck": value}
                    verify(path, sql, bad, "temporaryCheck", "control")
    for other in (raw.replace("col < %L", "col > %L"), raw.replace("ON COMMIT DROP", "")):
        assert other != raw
        verify(path, other, dict(tables=[]), "temporaryCheck", "control")


CALLEE = """
SELECT json_build_object('name','invert','complete',true,'typeMatch',to_regtype('invert') IS NOT NULL,
 'candidates',coalesce(json_agg(json_build_object(
   'oid',p.oid::bigint,'schema',n.nspname,'language',l.lanname,'kind',p.prokind,
   'input',p.proargtypes::oid[]::bigint[],'output',p.prorettype::bigint,'argNames',p.proargnames,
   'plain',NOT p.proretset AND NOT p.prosecdef AND p.proargmodes IS NULL AND
           p.proconfig IS NULL AND p.provolatile='v' AND NOT p.proisstrict AND p.pronargdefaults=0,
   'source',p.prosrc)),'[]'))
FROM pg_proc p JOIN pg_language l ON p.prolang=l.oid JOIN pg_namespace n ON n.oid=p.pronamespace
WHERE p.proname='invert' AND n.nspname=ANY(current_schemas(true))
"""


def insertion_cases(db, path, pairs):
    for sql, reciprocal in zip(pairs[416], pairs[413], strict=True):
        verify(path, sql, dict(tables=[]), "temporaryInsert", "open")
        for installed, duplicate, state in [(False, False, "42883"), (True, False, "22012"),
                                            (False, True, "42P07"), (True, True, "42P07")]:
            with db.transaction(force_rollback=True):
                db.execute("SET LOCAL search_path=public")
                if installed:
                    db.execute(reciprocal)
                if duplicate:
                    db.execute("CREATE TEMP TABLE new_table(f1 float8)")
                db.execute(sql)
                temp = db.execute(TEMPORARY).fetchone()[0]
                lookup = db.execute(CALLEE).fetchone()[0]
                assert len(lookup["candidates"]) == int(installed)
                schema = dict(tables=[], routineInvocationArguments=[], plpgsqlTemporary=temp,
                              plpgsqlTemporaryCallee=lookup)
                db.execute("DECLARE ok CURSOR FOR SELECT i FROM generate_series(1,2) AS g(i)")
                db.execute("DECLARE ctt CURSOR FOR SELECT create_temp_tab()")
                assert db.execute("FETCH ok").fetchone() == (1,)
                try:
                    with db.transaction():
                        db.execute("FETCH ctt")
                except psycopg.Error as e:
                    assert e.sqlstate == state and "at SQL statement" in e.diag.context
                    assert ("at RETURN" in e.diag.context) == (state == "22012")
                else:
                    raise AssertionError("The input must fail before the outer RETURN")
                assert db.execute(TEMPORARY).fetchone()[0] == temp
                assert db.execute("FETCH ok").fetchone() == (2,)
                try:
                    with db.transaction():
                        db.execute("FETCH ctt")
                except psycopg.Error as e:
                    assert e.sqlstate == "55000"
                else:
                    raise AssertionError("The failed portal should stay invalid after rollback")
                result = dict(stage="invocation", table="new_table", callee="invert", sqlstate=state,
                              functionOid=lookup["candidates"][0]["oid"] if state == "22012" else None,
                              failedCommand="CREATE TEMP TABLE" if duplicate else "INSERT")
                verify(path, sql, schema, "temporaryInsert", state, result)
                if state == "22012":
                    for k, value in (("name", "absent"), ("complete", False), ("typeMatch", True),
                                     ("candidates", lookup["candidates"] * 2)):
                        bad = {**schema, "plpgsqlTemporaryCallee": {**lookup, k: value}}
                        verify(path, sql, bad, "temporaryInsert", "guard")
                    for k, value in (("source", "begin return 2/x; end"), ("input", [23]), ("plain", False)):
                        bad = deepcopy(schema)
                        bad["plpgsqlTemporaryCallee"]["candidates"][0][k] = value
                        verify(path, sql, bad, "temporaryInsert", "guard")
    other = pairs[416][0].replace("invert(0.0)", "invert(1.0)")
    assert other != pairs[416][0]
    verify(path, other, dict(tables=[]), "temporaryInsert", "control")


def exercise(db, path):
    pairs = dict(sources())
    insertion_cases(db, path, pairs)
    temporary_cases(db, path, pairs)
    drop_cases(db, path, pairs[236])
    for line in (2958, 690):
        for sql in pairs[line]:
            verify(path, sql, dict(tables=[]), "partitionBlock", "open")
            for duplicate in (False, True):
                for zero in (False, True):
                    with db.transaction(force_rollback=True):
                        schema, state, expected = firing(db, sql, line == 2958, duplicate, zero)
                    verify(path, sql, schema, "partitionBlock", state, expected)
            if sql == pairs[line][0]:
                for bad in trigger_controls(schema):
                    verify(path, sql, bad, "partitionBlock", "guard")
                mutated = sql.replace("for values in (1)", "for values in (1,2)")
                assert mutated != sql
                verify(path, mutated, dict(tables=[]), "partitionBlock", "control")

    create, compare = pairs[1005], pairs[1018]
    forms = template(create[0]), template(compare[0])
    for i in (0, 1):
        for sql, op in [(create[i], "capture"), (compare[i], "compare")]:
            verify(path, sql, dict(tables=[]), "partitionTree", "open", op)
        with db.transaction(force_rollback=True):
            db.execute(SETUP)
            db.execute(create[i])
            db.execute(compare[i])
            for args, state, name in [
                (["snap", "absent"], "42P01", "absent"), (["plain", "root"], "42P07", "plain"),
                (["plain", "absent"], "42P01", "absent"), (["plain", None], "22004", None),
                ([None, "root"], "22004", None), (["absent"], "42P01", "absent"), ([None], "22004", None)
            ]:
                schema, code, result = observe(db, args, forms[0 if len(args) == 2 else 1], state, name)
                verify(path, (create if len(args) == 2 else compare)[i], schema, "partitionTree", code, result)
            for source, count in [("root", 4), ("branch", 2), ("leaf", 1), ("ix", 4), ("plain", 0), ("select", 1)]:
                with db.transaction(force_rollback=True):
                    schema, state, result = observe(db, ["snap", source], forms[0], "00000")
                    log = result["log"]
                    assert len(log["rows"]) == count
                    verify(path, create[i], schema, "partitionTree", state, result)
                    if i == 0 and source == "root":
                        for bad in tree_controls(schema):
                            verify(path, create[i], bad, "partitionTree", "guard")
                    for step in ("before", "truncate", "replace", "rename"):
                        if step == "truncate":
                            db.execute("TRUNCATE root")
                        elif step == "replace":
                            if source != "ix":
                                continue
                            db.execute("DROP INDEX ix; CREATE INDEX ix ON root(a)")
                        elif step == "rename":
                            if source != "root":
                                continue
                            db.execute("ALTER TABLE leaf RENAME TO moved")
                        schema, state, result = observe(db, ["snap"], forms[1], "00000", supplied=log)
                        rows = result["rows"]
                        assert len(rows) == count - (step == "rename")
                        if step == "before":
                            assert all(r["state"] == "relfilenode is unchanged" for r in rows)
                        if step == "truncate" and source == "root":
                            assert any(r["state"] == "relfilenode has changed" for r in rows)
                        if step == "replace":
                            old = {r["oid"] for r in log["rows"]}
                            new = {n["row"]["oid"] for n in schema["plpgsqlPartitionTree"]["nodes"]}
                            assert old.isdisjoint(new)
                        verify(path, compare[i], schema, "partitionTree", state, result)
                        if i == 0 and source == "root" and step == "before":
                            for bad in tree_controls(schema):
                                verify(path, compare[i], bad, "partitionTree", "guard")
    for raw, find, replace in [(create[0], "WHERE oid IN", "WHERE oid NOT IN"),
                                (compare[0], "b.relname = a.relname", "b.oid = a.oid"),
                                (compare[0], "ORDER BY 1", "ORDER BY 1 DESC")]:
        other = raw.replace(find, replace)
        assert other != raw
        verify(path, other, dict(tables=[]), "partitionTree", "control")


    generated_cases(db, path, pairs[106])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as temp:
        exercise(db, Path(temp) / "schema.json")
    assert CASES == {"open": 18, "guard": 106, "control": 19, "00000": 64, "42P07": 16,
                     "55006": 12, "42P01": 6, "22004": 6, "22003": 4, "42809": 4,
                     "42883": 2, "22012": 2, "2BP01": 2}, CASES
    print("Checked 118 native PL/pgSQL outcomes, 18 conditional contracts and 125 controls on PostgreSQL 16.15.")


if __name__ == "__main__":
    main()
