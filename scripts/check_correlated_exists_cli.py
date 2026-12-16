#!/usr/bin/env python3
"""Replay lexically scoped EXISTS predicates and the complete BenchBase Q4/Q21 statements on PostgreSQL 16."""
import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT, invoke
from check_create_schema_cli import canonical, native
from check_pg_system_catalog_cli import describe
from check_postgresql_cli import connection

AGGREGATE = "sqlean-pg16-aggregate-v0.1"
CORRELATED = "sqlean-pg16-correlated-select-v0.1"
COLS = """SELECT json_agg(json_build_object('schema',n.nspname,'name',c.relname,
    'exposeUnqualified',pg_table_is_visible(c.oid),'columns',
    (SELECT json_agg(json_build_object('name',a.attname,'type',format_type(a.atttypid,a.atttypmod),
      'nullable',NOT a.attnotnull) ORDER BY a.attnum)
     FROM pg_attribute a WHERE a.attrelid=c.oid AND a.attnum>0 AND NOT a.attisdropped))
    ORDER BY c.relname) FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
    WHERE c.relkind='r' AND n.oid=current_schema()::regnamespace"""


def report(path, sql, status="valid", params="", expected=None, profile=None, fuel=1024):
    flags = ["--assurance", "contract", "--schema", str(path), "--max-depth", str(fuel)]
    if params:
        flags += ["--param-types", params]
    result = invoke(flags, stdin=sql)
    doc = json.loads(result.stdout)
    assert (result.returncode, doc["status"]) == (EXIT_CODES[status], status), (sql, doc, status)
    if profile:
        assert doc["profile"] == profile, (sql, doc)
    if expected is not None:
        got = [(c["name"], c["type"], c["nullable"]) for c in doc["outputColumns"]]
        assert got == expected and doc["evidence"] == "declarative-derivation", (sql, doc)
    return doc


def snapshot(psql, path, setup=""):
    tables = json.loads(native(psql, setup + COLS))
    path.write_text(json.dumps({"tables": tables}))


def benchbase(psql, path):
    fixtures = ROOT / "fixtures/external_postgresql"
    [pinned] = json.loads((fixtures / "contract_schemas.json").read_text())["tpch"]
    ddl = (fixtures / "sources/benchbase/src/main/resources/benchmarks/tpch/ddl-postgres.sql").read_bytes()
    assert hashlib.sha256(ddl).hexdigest() == pinned["sha256"]
    native(psql, "CREATE SCHEMA app_tpch")
    setup = "SET search_path TO app_tpch, pg_catalog; "
    native(psql, setup + ddl.decode())
    snapshot(psql, path, setup)
    assert len(json.loads(path.read_text())["tables"]) == 8
    cases = {
        "benchbase:tpch:Q4:query_stmt": (["date","date"], [("o_orderpriority","char(15)",False),("order_count","bigint",False)]),
        "benchbase:tpch:Q21:query_stmt": (["character"], [("s_name","char(25)",False),("numwait","bigint",False)]),
    }
    seen = set()
    for line in (fixtures / "benchbase.jsonl").read_text().splitlines():
        row = json.loads(line)
        if row["id"] not in cases:
            continue
        seen.add(row["id"])
        params, output = cases[row["id"]]
        sql = row["sql"]
        for text in (sql, canonical(sql)):
            report(path, text, params=",".join(p+"?" for p in params), expected=output, profile=AGGREGATE)
            expected = [(name, typ.replace("char(", "character(")) for name,typ,_ in output]
            describe(psql, text, params, expected, setup=setup)
    assert seen == cases.keys()


def checked(path, sql, status, profile, state=None):
    result = invoke(["--assurance", "checked", "--schema", str(path)], stdin=sql)
    doc = json.loads(result.stdout)
    assert (result.returncode, doc["status"], doc["profile"]) == (EXIT_CODES[status], status, profile), (sql, doc)
    if state:
        assert doc["diagnostic"]["code"] == "postgresql." + state, (sql, doc)
    else:
        assert doc["outputColumns"] == [dict(name="id",type="int32",nullable=False)], (sql,doc)


def nested_targets(psql, path, root):
    # OFFSET is analyzed before LIMIT even when the SQL text gives LIMIT first.
    rows = [
        ("EXISTS(SELECT o.id FROM bb i WHERE i.fk=o.id)","2"),
        ("EXISTS(SELECT 1 FROM bb i WHERE i.fk=o.id LIMIT 2)","2"),
        ("EXISTS(SELECT o.outer_value + i.fk AS total FROM bb i WHERE i.fk=o.id LIMIT 1 OFFSET 0)","2"),
        ("EXISTS(SELECT o.id, i.* FROM bb i WHERE i.fk=o.id OFFSET 0 LIMIT 1)","2"),
        ("EXISTS(SELECT outer_value FROM bb i WHERE i.fk=o.id LIMIT 0)",""),
        ("NOT EXISTS(SELECT outer_value FROM bb i WHERE i.fk=o.id OFFSET 1)","1,2,3"),
        ("EXISTS(SELECT o.id FROM bb i WHERE EXISTS (SELECT o.id FROM cc j WHERE j.k=i.fk AND j.second=o.id))","2"),
        ("EXISTS(SELECT o.id FROM bb i WHERE i.fk=o.id LIMIT o.id)","2"),
        ("EXISTS(SELECT o.id FROM bb i WHERE i.fk=o.id OFFSET o.id)",""),
        ("EXISTS(SELECT o.id FROM bb i WHERE i.fk=o.id LIMIT NULL)","2"),
        ("EXISTS(SELECT o.id FROM bb i WHERE i.fk=o.id LIMIT 1.5)","2"),
    ]
    errors = [
        ("EXISTS(SELECT 1 FROM bb i WHERE i.fk=o.id LIMIT i.fk)","42P10"),
        ("EXISTS(SELECT 1 FROM bb i WHERE i.fk=o.id LIMIT false)","42804"),
        ("EXISTS(SELECT 1 FROM bb i WHERE i.fk=o.id LIMIT false OFFSET i.fk)","42P10"),
        ("EXISTS(SELECT 1 FROM bb i WHERE i.fk=o.id OFFSET false LIMIT i.fk)","42804"),
        ("EXISTS(SELECT 1 FROM bb i WHERE i.fk=o.id LIMIT i.flag)","42804"),
    ]
    fields = [
        "EXISTS(SELECT 1 FROM bb AS o WHERE o.outer_value > 0)",
        "EXISTS(SELECT 1 FROM bb AS o WHERE 0 < o.outer_value)",
        "EXISTS(SELECT o.outer_value FROM bb AS o WHERE o.fk>1)",
        "EXISTS(SELECT o.outer_value FROM bb AS o)",
    ]
    for predicate, expected in rows:
        source = root + predicate
        for text in (source, canonical(source)):
            report(path, text, expected=[("id","int32",False)], profile=CORRELATED)
            checked(path, text, "checked", CORRELATED)
            describe(psql, text, [], [("id","int32")])
            actual = native(psql, "SELECT string_agg(id::text,',' ORDER BY id) FROM (" + text.rstrip(";") + ") AS r")
            assert actual == expected, (text, expected, actual)
    for predicate, state in errors:
        source = root + predicate
        for text in (source, canonical(source)):
            bad = report(path, text, "invalid", profile=CORRELATED)
            assert bad["diagnostic"]["code"] == "postgresql." + state, (text, bad)
            checked(path, text, "rejected", CORRELATED, state)
            describe(psql, text, [], [], state)

    def registered(filename, definitions):
        schema = json.loads(path.read_text())
        schema["routineRegistry"] = {"searchPath": ["public"], "definitions": definitions}
        out = path.with_name(filename)
        out.write_text(json.dumps(schema))
        return out

    empty = registered("empty.json", [])
    fixture = "CREATE FUNCTION public.outer_value(public.bb) RETURNS integer LANGUAGE SQL AS 'SELECT 7'"
    competing = registered("competing.json", [fixture])
    for predicate in fields:
        source = root + predicate
        for text in (source, canonical(source)):
            for snapshot in (path, competing):
                pending = report(snapshot, text, "unsupported")
                assert "refutation" not in pending, pending
                trial = invoke(["--assurance", "checked", "--schema", str(snapshot)], stdin=text)
                assert trial.returncode == EXIT_CODES["unsupported"], trial
                assert json.loads(trial.stdout)["diagnostic"]["code"] == "whole_row_function", trial
            bad = report(empty, text, "invalid", profile=CORRELATED)
            assert bad["diagnostic"]["code"] == "postgresql.42703" and bad["externalConditions"], bad
            assert bad["refutation"] == "inner-alias-field", bad
            checked(empty, text, "rejected", CORRELATED, "42703")
            describe(psql, text, [], [], "42703")
            # PREPARE verifies the function-on-row interpretation without invoking the function.
            statement = text.strip().removesuffix(";")
            assert ";" not in statement
            native(psql, "BEGIN; " + fixture + "; PREPARE field_call AS " + statement + "; ROLLBACK")
    # The same field binds when the inner table supplies it.
    changed = json.loads(empty.read_text())
    inner = next(t for t in changed["tables"] if t["name"] == "bb")
    inner["columns"].append({"name":"outer_value","type":"integer","nullable":True})
    present = path.with_name("present.json")
    present.write_text(json.dumps(changed))
    source = root + fields[0]
    for text in (source, canonical(source)):
        report(present, text, expected=[("id","int32",False)])
        native(psql, "BEGIN; ALTER TABLE bb ADD COLUMN outer_value integer; PREPARE shadow AS "
               + text.strip().rstrip(";") + "; ROLLBACK")

    projected = ("SELECT o.id, EXISTS(SELECT o.outer_value FROM bb i LIMIT 1) AS found, "
                 "NOT EXISTS(SELECT o.id FROM cc j LIMIT 0) AS absent FROM aa o")
    for text in (projected, canonical(projected)):
        report(path, text, expected=[("id","int32",False),("found","bool",False),("absent","bool",False)],
               profile=CORRELATED)
        describe(psql, text, [], [("id","int32"),("found","bool"),("absent","bool")])
        assert native(psql, "SELECT * FROM (" + text.rstrip(";") + ") z ORDER BY 1").splitlines() == [
            "1|t|t", "2|t|t", "3|t|t"]

    source = root + ("EXISTS(SELECT o.outer_value + ?::integer FROM bb i WHERE i.fk=o.id AND i.flag=?::boolean "
                     "OFFSET ?::integer LIMIT ?::integer)")
    params = ["integer", "boolean", "integer", "integer"]
    for text in (source, canonical(source)):
        report(path, text, params=",".join(params), expected=[("id","int32",False)], profile=CORRELATED)
    describe(psql, canonical(source), params, [("id","int32")])


def controls(psql, path):
    native(psql, """CREATE TABLE aa(id int NOT NULL, outer_value int);
      CREATE TABLE bb(id text, fk int, flag bool);
      CREATE TABLE cc(k int, second int);
      INSERT INTO aa VALUES(1,12),(2,11),(3,13);
      INSERT INTO bb VALUES('local',2,true),('remote',8,false);
      INSERT INTO cc VALUES(2,2),(8,4)""")
    snapshot(psql, path)
    root = "SELECT o.id FROM aa o WHERE "
    assert native(psql, "SHOW server_version_num") == "160015"
    nested_targets(psql, path, root)
    positives = [
        ("EXISTS(SELECT * FROM bb i WHERE i.fk=o.id)", "2"),
        ("NOT EXISTS(SELECT 1 FROM bb i WHERE i.fk=o.id)", "1,3"),
        ("EXISTS(SELECT flag FROM bb WHERE fk=outer_value - 9)", "2"),
        ("EXISTS(SELECT 1 FROM bb i WHERE i.id='local' AND i.fk=o.id)", "2"),
        ("EXISTS(SELECT 1 FROM bb i WHERE EXISTS(SELECT 1 FROM cc j WHERE j.k=i.fk AND j.second=o.id))", "2"),
        ("EXISTS(SELECT 1 FROM bb i WHERE i.fk=public.aa.id)", None),  # o hides the physical name
        ("EXISTS(SELECT 1 FROM bb i WHERE i.fk=o.id) OR o.id=3", "2,3"),
        ("EXISTS(SELECT 1 WHERE o.id=1)", "1"),
    ]
    for predicate, expected in positives:
        sql = root + predicate
        if expected is None:
            report(path, sql, "invalid")
            describe(psql, sql, [], [], "42P01")
            continue
        for text in (sql, canonical(sql)):
            report(path, text, expected=[("id","int32",False)], profile=CORRELATED)
            describe(psql, text, [], [("id","int32")])
            assert native(psql, "SELECT string_agg(id::text,',' ORDER BY id) FROM (" + text.rstrip(";") + ") AS r") == expected, text
    shadow = "SELECT aa.id FROM aa WHERE EXISTS (SELECT 1 FROM bb AS aa WHERE aa.fk=public.aa.id)"
    report(path, shadow, expected=[("id","int32",False)], profile=CORRELATED)
    describe(psql, shadow, [], [("id","int32")])
    assert native(psql, shadow) == "2"
    projected = ("SELECT o.id, EXISTS (SELECT 1 FROM bb i WHERE i.fk=o.id), "
                 "NOT EXISTS (SELECT * FROM cc j WHERE j.k=o.id) FROM aa o")
    columns = [("id","int32",False),("exists","bool",False),("?column?","bool",False)]
    for text in (projected, canonical(projected)):
        report(path, text, expected=columns, profile=CORRELATED)
        describe(psql, text, [], [(n,t) for n,t,_ in columns])
        assert native(psql, "SELECT * FROM ("+text.rstrip(";")+") z ORDER BY id").splitlines() == ["1|f|t","2|t|f","3|f|t"]
    failures = [
        ("EXISTS(SELECT 1 FROM bb i WHERE id=42 AND i.fk=o.id)", "invalid", "42883"),
        ("EXISTS(SELECT 1 FROM bb i,bb j WHERE fk=o.id)", "invalid", "42702"),
        ("EXISTS(SELECT 1 FROM bb i WHERE nonexistent=o.id)", "invalid", "42703"),
        ("EXISTS(SELECT 1 FROM bb AS o WHERE o.outer_value > 0)", "unsupported", "42703"),
    ]
    for predicate, status, sqlstate in failures:
        sql = root + predicate
        report(path, sql, status)
        describe(psql, sql, [], [("id","int32")] if sqlstate=="00000" else [], sqlstate)
    sql = ("SELECT ?::text AS label FROM aa o WHERE o.id>?::integer AND EXISTS "
           "(SELECT ?::date FROM bb i WHERE i.fk=o.id AND i.flag=?::boolean) AND o.id<?::integer")
    param_types = ["text","integer","date","boolean","integer"]
    for text in (sql, canonical(sql)):
        report(path, text, params=",".join(p+"?" for p in param_types),
               expected=[("label","text",True)], profile=CORRELATED)
    describe(psql, canonical(sql), param_types, [("label","text")])
    report(path, root + positives[0][0], "inconclusive", fuel=0)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin", required=True)
    args = ap.parse_args()
    with connection(args) as conn, TemporaryDirectory() as directory:
        psql = [*conn, "-XqAt", "-v", "ON_ERROR_STOP=1"]
        path = Path(directory) / "catalog.json"
        benchbase(psql, path)
        controls(psql, path)
    print("PASS: pinned BenchBase Q4 and Q21 under their complete native schema, lexical-scope, SQLSTATE, parameter-order and row controls")


if __name__ == "__main__":
    main()
