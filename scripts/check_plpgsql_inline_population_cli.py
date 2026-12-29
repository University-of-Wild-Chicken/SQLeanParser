#!/usr/bin/env python3
"""Compare row bags and physical placement across inline EXPLAIN ANALYZE calls."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native
from check_vendored_postgresql_cli import source_spans, vendored_sources

FIRST = "EXPLAIN ANALYZE SELECT * INTO TABLE easi FROM int8_tbl"
SECOND = "EXPLAIN ANALYZE CREATE TABLE easi2 AS SELECT * FROM int8_tbl WITH NO DATA"
COMMANDS = [dict(source="int8_tbl", target="easi", command="select-into", withData=True),
            dict(source="int8_tbl", target="easi2", command="create-table-as", withData=False)]


def source():
    paths = {source: path for source, path, _ in vendored_sources()}
    text = paths["src/test/regress/sql/select_into.sql"].read_text()
    raw, = (text[a:b] for kind, a, b in source_spans(text)
            if kind == "sql" and text.count("\n", 0, a) + 1 == 101)
    assert hashlib.sha256(raw.encode()).hexdigest() == "cdd03790743153ae6ca804f0fc2310195e70bf565a3ccbcc66c17f680368eca4"
    assert FIRST in raw and SECOND in raw
    return raw


SITE = """
SELECT jsonb_build_object('database',current_database(),'otherPrepared',ARRAY(SELECT name FROM pg_prepared_statements),
  'temporarySchema',(SELECT nspname FROM pg_namespace WHERE oid=pg_my_temp_schema()),
  'temporaryPrivilege',has_database_privilege(current_user,current_database(),'TEMP'),
  'databaseSpace',dattablespace::bigint,'permanentSpace',dattablespace::bigint,'temporarySpace',dattablespace::bigint,
  'accessMethods',(SELECT json_agg(json_build_array(amname,amtype='t') ORDER BY amname) FROM pg_am),
  'defaultMethod',current_setting('default_table_access_method'),
  'tablespaces',(SELECT json_agg(json_build_object('name',spcname,'oid',oid::bigint,
    'create',has_tablespace_privilege(current_user,oid,'CREATE')) ORDER BY oid) FROM pg_tablespace))
FROM pg_database WHERE datname=current_database();
"""
INVENTORY = """
SELECT jsonb_build_object('actor',current_user,'superuser',(SELECT rolsuper FROM pg_roles WHERE rolname=current_user),
  'ownedRoles',ARRAY(SELECT rolname FROM pg_roles WHERE pg_has_role(oid,'USAGE') ORDER BY rolname),
  'schemas',current_schemas(true),
  'usableSchemas',ARRAY(SELECT n FROM unnest(current_schemas(true)) n WHERE has_schema_privilege(n,'USAGE')),
  'createSchemas',ARRAY(SELECT n FROM unnest(current_schemas(true)) n WHERE has_schema_privilege(n,'CREATE')),
  'creationSchema',current_schema,'searchPath',current_schemas(true),
  'closedNames',ARRAY['int8_tbl','easi','easi2'],'otherRelations',json_build_array(),
  'types',ARRAY(SELECT json_build_object('schema','public','name',typname) FROM pg_type
    WHERE typnamespace='public'::regnamespace ORDER BY oid));
"""


def snapshot(names):
    tables = ""
    for name in names:
        tables += f"""
SELECT jsonb_build_object(
  'store',json_build_object('id',json_build_object('schema','public','name',relname),
    'owner',pg_get_userbyid(relowner),'readers',json_build_array(),
    'columns',(SELECT json_agg(json_build_object('name',attname,'type',upper(format_type(atttypid,atttypmod)),
      'nullable',NOT attnotnull,'collation',NULL) ORDER BY attnum)
      FROM pg_attribute WHERE attrelid=c.oid AND attnum>0 AND NOT attisdropped),
    'rows',(SELECT coalesce(json_agg(ARRAY[q1::text,q2::text] ORDER BY q1,q2),'[]') FROM public.{name}),
    'definition',NULL,'aliases',json_build_array(),'populated',relispopulated,'indexes',json_build_array()),
  'physical',json_build_object('schema','public','name',relname,'persistence',relpersistence,
    'accessMethod',amname,'tablespace',reltablespace::bigint,
    'options',coalesce(reloptions,ARRAY[]::text[]),'onCommit',NULL))
FROM pg_class c JOIN pg_am ON c.relam=pg_am.oid WHERE c.oid='public.{name}'::regclass;
"""
    return INVENTORY + tables


def unpack(rows, names):
    inventory = next(rows)
    tables = [next(rows) for _ in names]
    inventory["stores"] = [t["store"] for t in tables]
    return inventory, [t["physical"] for t in tables]


def observe(pg, sql, names, rows, state=None, index=None, chained=False):
    setup = "".join(f"CREATE TABLE public.{n}(q1 bigint NOT NULL,q2 bigint);" for n in names)
    if rows:
        setup += ("INSERT INTO int8_tbl VALUES (-9223372036854775808,9223372036854775807),"
                  "(1,NULL),(4,3),(1,NULL);")
    after_names = names if state else names + ["easi", "easi2"]
    rollback = "ROLLBACK TO SAVEPOINT commands;" if state else ""
    text = f"""BEGIN; SET LOCAL search_path TO public;
{setup}
{SITE}
{snapshot(names)}
SAVEPOINT commands;
{sql.rstrip(';')};
{rollback}
{snapshot(after_names)}
ROLLBACK;
"""
    result = subprocess.run([*pg, "-XAtq", "-v", "ON_ERROR_STOP=0", "-v", "VERBOSITY=verbose"],
                            input=text, text=True, capture_output=True, timeout=30)
    assert not result.returncode, result
    errors = re.findall(r"(?m)^ERROR:  ([A-Z0-9]{5}):", result.stderr)
    assert errors == ([state] if state else []), result
    records = map(json.loads, result.stdout.splitlines())
    site = next(records)
    before, physical = unpack(records, names)
    after, placements = unpack(records, after_names)
    assert list(records) == []
    schema = dict(tables=[], materializationState=before, executeIntoState=site)
    if state:
        assert before == after and physical == placements
        command = [FIRST, SECOND][index-1]
        assert (f'CONTEXT:  SQL statement "{command}"' in result.stderr or
                f'QUERY:  {command}' in result.stderr), result.stderr
        return schema, (state, index)
    src, populated, last = after["stores"]
    assert src["rows"] == populated["rows"]
    assert last["rows"] == (populated["rows"] if chained else [])
    assert not src["columns"][0]["nullable"] and populated["columns"][0]["nullable"]
    return schema, (after, placements[1:])


TRIALS = [
    (["int8_tbl"], True, None, None),
    (["int8_tbl"], False, None, None),
    ([], False, "42P01", 1),
    (["easi"], False, "42P01", 1),
    (["int8_tbl", "easi"], True, "42P07", 1),
    (["int8_tbl", "easi2"], True, "42P07", 2),
]


def normalized(state):
    return {**state, "types": sorted(state["types"], key=lambda item: item["name"])}


def guards(good):
    state = good["materializationState"]
    site = good["executeIntoState"]
    yield dict(tables=[], materializationState=state)
    yield dict(tables=[], executeIntoState=site)
    yield {**good, "executeIntoState": {**site, "defaultMethod": "missing"}}
    for delta in (dict(closedNames=["int8_tbl", "easi"]), dict(searchPath=["public"]),
                  dict(createSchemas=[]), dict(superuser=False),
                  dict(otherRelations=[dict(schema="public", name="easi")])):
        yield {**good, "materializationState": {**state, **delta}}
    source, = state["stores"]
    for value in (None, "9223372036854775808", "bad", "-0"):
        changed = dict(source, rows=[[value, None]])
        yield {**good, "materializationState": {**state, "stores": [changed]}}
    yield {**good, "unexpected": True}


def verify(path, sql, schema, kind, expected):
    path.write_text(json.dumps(schema))
    flags = ["--schema", str(path)]
    for tier in ("contract", "checked"):
        result = invoke(["--assurance", tier, *flags], stdin=sql)
        value = json.loads(result.stdout)
        assert "catalogUnchanged" not in value, value
        if kind == "open":
            status = "invalid" if tier == "contract" else "rejected"
            assert value["diagnostic"]["code"] == "postgresql.42P01", value
            assert value["externalConditions"] and "staticContract" not in value
        elif kind in {"success", "chain"}:
            status = "valid" if tier == "contract" else "checked"
            assert normalized(value["outputMaterializationState"]) == normalized(expected[0]), value
            assert value["outputTablePlacements"] == expected[1] and value["outputColumns"] == []
        else:
            assert "outputMaterializationState" not in value and "outputTablePlacements" not in value
            if kind == "failure":
                status = "invalid" if tier == "contract" else "rejected"
                assert value["diagnostic"]["code"] == "postgresql." + expected[0], value
            else:
                status = "unsupported"
                assert value["diagnostic"]["code"] == "plpgsql_dynamic_sql", value
        assert (value["status"], result.returncode) == (status, EXIT_CODES[status]), value
        if kind == "open":
            contract = value["inlineTransition"]["requirements"]
            assert (contract["kind"], contract["stage"], contract["commands"]) == (
                "explained-population", "inline-execution", COMMANDS)
            assert contract["conditions"] and contract["obligations"]
        else:
            assert "staticContract" not in value
        if kind in {"failure", "success", "chain"}:
            failure = expected[1] if kind == "failure" else None
            commands = COMMANDS if kind != "chain" else [
                COMMANDS[0], dict(COMMANDS[1], source="easi", withData=True)]
            assert value["explainedPopulation"] == dict(stage="inline-execution", commands=commands,
                failedAt=failure, completed=(failure - 1 if failure else len(COMMANDS)))
            assert value["externalConditions"]
        else:
            assert "explainedPopulation" not in value
        if tier == "contract":
            body = value
    typed = invoke(["--postgres-typed", *flags], stdin=sql)
    assert typed.returncode == 0
    entry, = json.loads(typed.stdout)["statements"]
    compilation = entry["static"]["inlineCompilation"]
    assert (compilation["stage"], compilation["status"]) == ("plpgsql-inline-compilation", "valid")
    assert entry["static"] == {**body, "inlineCompilation": compilation}, entry


def exercise(pg, path):
    assert native(pg, "SHOW server_version_num") == "160015"
    assert native(pg, "SHOW default_tablespace") == native(pg, "SHOW temp_tablespaces") == ""
    raw = source()
    printed = canonical(raw)
    assert hashlib.sha256(printed.encode()).hexdigest() == "8c590ecc42729becd76556b7291a547f905e7542ac6934e05605013b6596d250"
    calls = controls = 0
    for sql in (raw, printed):
        verify(path, sql, {"tables": []}, "open", None)
        controls += 1
        for trial in TRIALS:
            schema, expected = observe(pg, sql, *trial)
            verify(path, sql, schema, "failure" if trial[2] else "success", expected)
            calls += 1
            if trial == TRIALS[0]:
                good = schema
                for context in guards(schema):
                    verify(path, sql, context, "guard", None)
                    controls += 1
    for changed in (raw.replace("EXPLAIN ANALYZE", "EXPLAIN"), raw.replace("SELECT *", "SELECT q1")):
        assert changed != raw
        for sql in (changed, canonical(changed)):
            for context in (good, {"tables": []}):
                verify(path, sql, context, "guard", None)
                controls += 1
    # Make the second command read the relation just created by the first.
    # The initial catalog alone cannot justify the second population.
    chained = raw.replace("easi2 AS SELECT * FROM int8_tbl WITH NO DATA",
                          "easi2 AS SELECT * FROM easi WITH DATA")
    digests = ("bdae58f2dc29f032b0fcc38b43d00d0041a2fbd0cafce3d4087a68cec8a874c4",
               "5a898e48a4e64457346327fd1caa60c14c79e50e185bddfffedec13b22eb9b24")
    for sql, digest in zip((chained, canonical(chained)), digests, strict=True):
        assert hashlib.sha256(sql.encode()).hexdigest() == digest
        schema, expected = observe(pg, sql, *TRIALS[0], chained=True)
        verify(path, sql, schema, "chain", expected)
        calls += 1
    assert calls == 14
    return calls, controls


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as directory:
        calls, controls = exercise(pg, Path(directory) / "schema.json")
    print(f"Checked one paired inline population block, {calls} native outcomes and {controls} controls.")


if __name__ == "__main__":
    main()
