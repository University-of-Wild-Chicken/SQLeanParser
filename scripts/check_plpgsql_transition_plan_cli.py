#!/usr/bin/env python3
"""Test PostgreSQL 16.15 transition-relation EXPLAIN loops at registration and firing."""
import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_plpgsql_trigger_bodies_cli import TRIGGER_BINDING, trigger_output
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native
from check_trigger_cli import FUNCS, TARGETS
from check_vendored_postgresql_cli import source_spans, vendored_sources

PINS = {
    4393: ("4eca082901d048a6a8d3bfe36f3cb160ad4c41c91b6172ec2b84cc7345d8b871",
           "c48803246fbb5a457582dfb14c4d4db63acdd35119f872f9f9b2f264d1fe58d3"),
    4415: ("4f9a61fb59b3c7ecf5d407cfbd5b9de753f710cbcc4b18e60b507d7923ed7a9c",
           "29dfb4a908a44203678d9b5333fe0ef6ebea87601991566ddcead7c730fc5175"),
    4421: ("dfa32770224b185833540589c2055a9f83ad656afa9fa4af38425d91b2334555",
           "9d3dacb6e7a90e2894b4fdbbb3835865198f54d9b40e5b4b55a64de36e7d2b43"),
    4430: ("38d6cc77a658e8bd2e2a56146c994b2824e95f7e756bb7b7308f0a79b600182f",
           "401dce25569769793af08f7849ebe7c64873fa0ed19dfe42ae7ff2fdd3d63bc3"),
    4452: ("587b73de903e75415da03b2faf9afca2921cea6b2013f1e4e7eef26a34bf11af",
           "c1952a9451c76929f73d4b9ba8d6ae1c054977354452e6c1498ccb94443d60dd"),
}
TABLE = "transition_table_base"
RELATIONS = {4393: ["newtable"], 4430: ["oldtable", "newtable"]}
NAMES = {4393: TABLE + "_ins_func", 4430: TABLE + "_upd_func"}


def programs():
    paths = {source: path for source, path, _ in vendored_sources()}
    text = paths["src/test/regress/sql/plpgsql.sql"].read_text()
    records = {text.count("\n", 0, a) + 1: text[a:b] for kind, a, b in source_spans(text)
               if kind == "sql" and text.count("\n", 0, a) + 1 in PINS}
    assert records.keys() == PINS.keys()
    for line, sql in records.items():
        assert hashlib.sha256(sql.encode()).hexdigest() == PINS[line][0]
    printed = {n: canonical(sql) for n, sql in records.items()}
    for line, sql in printed.items():
        assert hashlib.sha256(sql.encode()).hexdigest() == PINS[line][1]
    return records, printed


BINDING = TRIGGER_BINDING.replace("public.probe", "public." + TABLE).replace(
    "t.tgname='tg'", "NOT t.tgisinternal").replace(
    "'typeBits'", "'oldTable',t.tgoldtable,'newTable',t.tgnewtable,'typeBits'")
COLS = f"""
SELECT jsonb_agg(jsonb_build_object('name',attname,'type',format_type(atttypid,atttypmod),
  'nullable',NOT attnotnull) ORDER BY attnum)
FROM pg_attribute WHERE attrelid='public.{TABLE}'::regclass AND attnum>0
  AND attgenerated='' AND attidentity='' AND NOT attisdropped;
"""


def setup(program, key="id"):
    return f"""BEGIN; SET LOCAL statement_timeout='4s'; SET LOCAL search_path TO public;
CREATE TABLE {TABLE} ({key} int PRIMARY KEY, val text);
INSERT INTO {TABLE} VALUES (1,'one'),(2,'two');
{program.rstrip(';')};
{COLS}
"""


def table(row):
    return dict(name=TABLE, schema="public", exposeUnqualified=True, columns=json.loads(row))


def creation(pg, pair, line):
    body = 4430 if line == 4452 else 4393
    target_sql = TARGETS.split("WHERE n.nspname='app'")[0]
    proc_sql = FUNCS.split("WHERE (n.nspname='app'")[0]
    inputs = f"""
SELECT jsonb_build_object('database',current_database(),'searchPath',current_schemas(true),
  'usableSchemas',current_schemas(true),'triggers',jsonb_build_array(),
  'targets',({target_sql} WHERE n.nspname='public' AND c.relname='{TABLE}'),
  'functions',({proc_sql} WHERE n.nspname='public' AND p.proname='{NAMES[body]}'),
  'closedFunctions',ARRAY['{NAMES[body]}']);
"""
    sql = pair[line]
    state = "42P17" if line == 4415 else None
    rows, diagnostic = trigger_output(pg, setup(pair[body]) + inputs + sql.rstrip(";") + ";"
                                      + BINDING + "ROLLBACK;", state)
    context = dict(tables=[table(rows[0])], triggerState=json.loads(rows[1]))
    if state:
        assert len(rows) == 2 and "OLD TABLE" in diagnostic
        return context, None
    row = json.loads(rows[2])
    return context, dict(schema="public", relation=TABLE, name=row["triggerName"], handler=row["functionOid"],
                         mask=row["typeBits"], arguments=[], attributes=[], oldTable=row["oldTable"],
                         newTable=row["newTable"], constraint=False, fromRelation=None,
                         deferrable=False, initiallyDeferred=False, hasCondition=False, replaced=False)


def trials(line):
    yield "normal", None
    yield "zero", None
    yield "missing", "42P01"
    if line == 4430:
        yield "merge", None
        yield "missing-right", "42P01"
        yield "missing-left", "42P01"
        yield "missing-key", "42703"
        yield "missing-both", "42P01"


def observe(pg, pair, line, variant, state):
    insert = line == 4393
    ddl = pair[4421 if insert else 4452].rstrip(";")
    if variant in {"missing", "missing-both"}:
        ddl = ddl.replace("newtable", "othernew").replace("oldtable", "otherold")
    elif variant == "missing-left":
        ddl = ddl.replace("oldtable", "otherold")
    elif variant == "missing-right":
        ddl = ddl.replace("newtable", "othernew")
    key = "other_id" if variant in {"missing-key", "missing-both"} else "id"
    head = setup(pair[line], key)
    if variant == "merge":
        head += "SET LOCAL enable_hashjoin TO off;"
    if insert:
        change = f"INSERT INTO {TABLE} SELECT 3,'three' WHERE " + ("false" if variant == "zero" else "true")
    else:
        change = f"UPDATE {TABLE} SET val='updated' WHERE " + ("false" if variant == "zero" else "true")
    head += ddl + ";" + BINDING
    output, diagnostic = trigger_output(pg, head + change + ";ROLLBACK;", state)
    columns, row = output
    binding = {**json.loads(row), "arguments": []}
    assert binding["typeBits"] == (4 if insert else 16) and binding["bytes"] == []
    site = dict(schema="public", table=TABLE, operation="insert" if insert else "update",
                timing="after", rowLevel=False)
    for field in ("oldTable", "newTable"):
        if binding[field] is not None:
            site[field] = binding[field]
    absent = [n for n in RELATIONS[line] if n not in [binding["oldTable"], binding["newTable"]]]
    message = None
    if state:
        assert "INFO:" not in diagnostic
        if state == "42P01":
            assert f'relation "{absent[0]}" does not exist' in diagnostic
        else:
            assert state == "42703" and 'column "id"' in diagnostic
    else:
        message, = re.findall(r"(?s)INFO:  00000: (.*?)\nLOCATION:  exec_stmt_raise", diagnostic)
        assert message.endswith("\n") and "Named Tuplestore Scan" in message
        if not insert:
            assert "Full Join" in message
        if variant == "merge":
            assert "Merge Full Join" in message
    schema = dict(tables=[table(columns)], triggerInvocation=site, triggerDepth=1,
                  triggerBinding=binding,
                  triggerTransition=dict(absent=absent, planLines=message.splitlines() if message else None))
    return schema, message


def verify(path, sql, schema, kind, expected=None):
    from check_plpgsql_creation_actions_cli import check_registration

    path.write_text(json.dumps(schema))
    flags = ["--schema", str(path)]
    for tier, good, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
        proc = invoke(["--assurance", tier, *flags], stdin=sql)
        model = json.loads(proc.stdout)
        assert proc.returncode == EXIT_CODES[model["status"]]
        if kind == "registration":
            assert model["status"] == (good if expected else bad)
            assert model.get("triggerDescriptor") == expected
            if not expected:
                assert model["diagnostic"]["code"] == "postgresql.42P17"
            if tier == "contract":
                static = model
            continue
        install = model.pop("creationAssurance")
        check_registration(EXE, schema, sql, install)
        assert model["stage"] == "plpgsql-body"
        if kind in {"firing", "descriptor"}:
            state = expected.get("sqlstate")
            assert model["status"] == (bad if state else good), model
            assert model["triggerInvocationChecked"] and model["externalConditions"]
            assert model["transitionPlan"] == expected, (model, expected)
            if state:
                assert model["diagnostic"]["code"] == "postgresql." + state
        else:
            from plpgsql_body_context import stock_obligation
            pending = stock_obligation(sql, model, "trigger") if kind == "open" else model
            assert pending["status"] == "unsupported" and "transitionPlan" not in model, model
            code = "plpgsql_transition_plan" if kind == "guard" else "plpgsql_dynamic_sql"
            assert pending["diagnostic"]["code"] == code, model
            if kind == "open":
                contract = model["staticContract"]
                assert (contract["kind"], contract["stage"]) == ("transition-plan", "trigger-descriptor")
                assert contract["conditions"] and contract["obligations"]
                assert all(contract[k] == v for k, v in expected.items())
            else:
                assert "staticContract" not in model
        if tier == "contract":
            static = {**install, "bodyAssurance": model}
    typed = invoke(["--postgres-typed", *flags], stdin=sql)
    assert typed.returncode == 0
    statement, = json.loads(typed.stdout)["statements"]
    assert statement["static"] == static


def guards(schema):
    for section, field, value in [
        ("triggerBinding", "bytes", [0]), ("triggerBinding", "functionName", "other"),
        ("triggerBinding", "typeBits", 32), ("triggerBinding", "enabled", "D"),
        ("triggerBinding", "newTable", "other"), ("triggerBinding", "oldTable", "other"),
        ("triggerTransition", "absent", ["newtable"]), ("triggerTransition", "planLines", []),
        ("triggerTransition", "planLines", ["embedded\nnewline"]),
        ("triggerTransition", "planLines", ["bad\0byte"]),
    ]:
        bad = deepcopy(schema)
        bad[section][field] = value
        yield bad
    yield {**schema, "triggerDepth": 2}
    yield {**schema, "triggerDepth": 0}
    yield {**schema, "triggerImages": {}}
    mismatch = deepcopy(schema)
    mismatch["triggerInvocation"] = dict(schema="public", table=TABLE, operation="truncate", timing="after",
                                         rowLevel=False)
    mismatch["triggerBinding"].update(oldTable=None, newTable=None, typeBits=8)
    mismatch["triggerTransition"].update(absent=["oldtable", "newtable"] if "oldTable" in
                                          schema["triggerInvocation"] else ["newtable"], planLines=None)
    yield mismatch


def exercise(pg, path):
    assert native(pg, "SHOW server_version_num") == "160015"
    raw, printed = programs()
    calls = controls = 0
    for pair in (raw, printed):
        for line in (4415, 4421, 4452):
            schema, descriptor = creation(pg, pair, line)
            verify(path, pair[line], schema, "registration", descriptor)
            calls += 1
        for line, names in RELATIONS.items():
            sql = pair[line]
            source = dict(relations=names, usingKey="id" if line == 4430 else None)
            verify(path, sql, {"tables": []}, "open", source)
            controls += 1
            for variant, state in trials(line):
                schema, message = observe(pg, pair, line, variant, state)
                facts = dict(sqlstate=state) if state else dict(
                    planColumn=dict(name="QUERY PLAN", type="text", nullable=False), messageLevel="INFO")
                descriptor = dict(stage="trigger-descriptor", **source, **facts)
                firing = {**descriptor, "stage": "trigger-firing", "triggerOid": schema["triggerBinding"]["triggerOid"]}
                expected = {**firing, "message": message} if message else firing
                verify(path, sql, schema, "firing", expected)
                calls += 1
                bare = {k: schema[k] for k in ("tables", "triggerInvocation")}
                if state == "42P01":
                    verify(path, sql, bare, "defer")
                    bad = deepcopy(schema)
                    bad["triggerTransition"]["absent"] = []
                    verify(path, sql, bad, "guard")
                    controls += 2
                else:
                    verify(path, sql, bare, "descriptor", descriptor)
                    controls += 1
                lean = deepcopy(schema)
                lean["triggerTransition"]["planLines"] = ["unreachable"] if state else None
                verify(path, sql, lean, "guard" if state else "firing", firing)
                controls += 1
                if variant == "normal":
                    for k in ("triggerBinding", "triggerDepth", "triggerTransition"):
                        verify(path, sql, {a: b for a, b in schema.items() if a != k}, "defer")
                        controls += 1
                    for bad in guards(schema):
                        verify(path, sql, bad, "guard")
                        controls += 1
                    if line == 4430:
                        good = schema
    for start, end in [("VERBOSE on", "VERBOSE off"), ("t = t || l", "t = l || t"),
                       ("FULL JOIN", "LEFT JOIN"), ("VERBOSE on", "ANALYZE on"),
                       ("USING (id)", "USING (id) WHERE true"), ("SELECT *", "SELECT 1")]:
        mutation = raw[4430].replace(start, end)
        assert mutation != raw[4430]
        for sql in (mutation, canonical(mutation)):
            verify(path, sql, good, "defer")
            controls += 1
    assert calls == 28
    return calls, controls


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as directory:
        calls, controls = exercise(pg, Path(directory) / "schema.json")
    print(f"Checked two transition loops with {calls} native outcomes and {controls} controls.")


if __name__ == "__main__":
    main()
