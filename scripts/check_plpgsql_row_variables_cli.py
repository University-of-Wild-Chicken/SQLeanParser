#!/usr/bin/env python3
"""Typed PL/pgSQL row variables and array field assignments against PostgreSQL 16.15."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_initial_database_transitions_cli import local_cluster
from check_procedure_call_cli import canonical
from check_vendored_postgresql_cli import source_spans, vendored_sources

PINS = {
    289: ("src/test/regress/sql/plpgsql.sql", 2192,
        "72de22982df99057b2934776705a188e72977ce838abd02fde56466b31ad5124",
        "81b2c7b3efc7e6f47053cca908731fff36713a28d0ea344cc6ba8f8272c0ae52"),
    422: ("src/test/regress/sql/plpgsql.sql", 4081,
        "f17b0e07df612c76e4dd774f5d0fbaf3c323fa3ab517bc183ac868111df393bc",
        "bf4a26325d0ddea7e3930118efab100a998d70da7dd76350dbff6ed95f28e08a"),
}
CASES = Counter()


def forms():
    paths = {source: path for source, path, _ in vendored_sources()}
    for k, (source, line, raw_digest, printed_digest) in PINS.items():
        text = paths[source].read_text()
        raw, = (text[a:b] for tag, a, b in source_spans(text)
                if tag == "sql" and text.count("\n", 0, a) + 1 == line)
        pair = raw, canonical(raw)
        assert tuple(hashlib.sha256(s.encode()).hexdigest() for s in pair) == (raw_digest, printed_digest)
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
        creation = doc.pop("creationAssurance")
        check_registration(EXE, schema, sql, creation)
        assert doc["stage"] == "plpgsql-body"
        if state == "open":
            from plpgsql_body_context import symbolic_body
            site, code = {289: ("compilation", "42P01"), 422: ("call", "42704")}[k]
            assert doc["status"] == bad and doc["bodyContext"]["site"] == site
            assert doc["diagnostic"]["code"] == "postgresql." + code
            assert symbolic_body(doc)["diagnostic"]["code"] == "plpgsql_row_type"
            claim = doc["staticContract"]
            assert claim["kind"] == ("execute-into-row" if k == 289 else "record-array-write")
            assert claim["conditions"] and claim["obligations"]
        elif state == "outside":
            assert doc["status"] == "unsupported" and field not in doc and "staticContract" not in doc, (k, doc)
        else:
            assert doc["status"] == (good if state == "00000" else bad), (k, doc)
            assert doc["externalConditions"]
            if state != "00000":
                assert doc["diagnostic"]["code"] == "postgresql." + state, (k, doc)
            assert doc[field] == expected and "staticContract" not in doc, (k, doc, expected)
        if tier == "contract":
            contract, registration = doc, creation
    typed = invoke(["--postgres-typed", *flags], stdin=sql)
    assert typed.returncode == 0
    item, = json.loads(typed.stdout)["statements"]
    assert item["static"] == {**registration, "bodyAssurance": contract}


def execute(db, command, state="00000", params=None, message=None):
    try:
        with db.transaction():
            result = db.execute(command, params)
            rows = result.fetchall() if result.description else []
    except psycopg.Error as e:
        assert e.sqlstate == state, (command, e, state)
        assert message is None or message in e.diag.message_primary, (e, message)
        return []
    assert state == "00000", (command, state)
    return rows


DESCRIPTOR = """
SELECT json_build_object('name',relname,'typeOid',reltype::bigint,'relationOid',oid::bigint,'kind',relkind,
  'fields',(SELECT json_agg(json_build_array(attname,atttypid::bigint) ORDER BY attnum)
            FROM pg_attribute WHERE attrelid=oid AND attnum>0 AND NOT attisdropped))
FROM pg_class WHERE oid=to_regclass(%s)
"""


def descriptor(db, name):
    row = db.execute(DESCRIPTOR, (name,)).fetchone()
    return row[0] if row else None


def execute_into(db, path, sql):
    for mode, state, step in [("no-row", "42P01", "rowtype"), ("no-type", "42704", "composite"),
                              ("null", "22004", "null-command"), ("missing", "42P01", "insert"),
                              ("empty", "00000", None), ("populated", "00000", None)]:
        with db.transaction(force_rollback=True):
            if mode != "no-row":
                db.execute("CREATE TABLE eifoo(i int,y int)")
            if mode not in ("no-row", "no-type"):
                db.execute("CREATE TYPE eitype AS (i int,y int)")
            # Only these fixed values may be passed to the installed routine.
            identifier = None if mode == "null" else "missing_table" if mode == "missing" else "eifoo"
            data = dict(complete=True, relation=descriptor(db, "eifoo"), output=descriptor(db, "eitype"),
                        before=[], selected=[])
            schema = dict(tables=[], routineInvocationArguments=[identifier], plpgsqlExecuteInto=data)
            if mode in ("no-row", "no-type"):
                execute(db, sql, state, message="eifoo" if mode == "no-row" else "eitype")
                verify(path, 289, sql, schema, state, "executeInto",
                       dict(stage="compilation", failedAt=step, sqlstate=state))
                continue
            db.execute(sql)
            if mode == "populated":
                db.execute("INSERT INTO eifoo VALUES (-2,NULL), (-2,NULL), (7,3)")
            data["before"] = [list(r) for r in db.execute("TABLE eifoo")]
            notes = []

            def receive(diag):
                notes.append([int(x) if x != "<NULL>" else None for x in diag.message_primary.split()])
            db.add_notice_handler(receive)
            try:
                rows = execute(db, "SELECT execute_into_test(%s::varchar)::text", state, (identifier,))
            finally:
                db.remove_notice_handler(receive)
            result = dict(stage="function-invocation")
            if step:
                assert not notes and not db.execute("TABLE eifoo").fetchall()
                result.update(failedAt=step, sqlstate=state)
            else:
                assert rows == [("(1,2)",)] and len(notes) == 3
                assert notes[0] == [10, 1] and notes[2][2:] == [20]
                after = data["before"] + [[10, 15]]
                assert Counter(db.execute("TABLE eifoo")) == Counter(map(tuple, after))
                data["selected"] = [notes[1], notes[2][:2]]
                assert all(row in after for row in data["selected"])
                result.update(rows=after, notices=notes, value=[1, 2])
            verify(path, 289, sql, schema, state, "executeInto", result)
            if not step:
                # These are checker inputs only. No variant reaches PostgreSQL.
                for value in ("a.b", "eifoo other", "Eifoo"):
                    bad = {**schema, "routineInvocationArguments": [value]}
                    verify(path, 289, sql, bad, "outside", "executeInto")
                for change in [dict(selected=[]), dict(selected=[[5, 7], [10, 15]]),
                               dict(complete=False), dict(before=[[2147483648, 0]]),
                               dict(output={**data["output"], "fields": [["i", 23], ["y", 20]]})]:
                    bad = {**schema, "plpgsqlExecuteInto": {**data, **change}}
                    verify(path, 289, sql, bad, "outside", "executeInto")


def record_array(db, path, sql):
    for columns, state, step in [
        (None, "42704", "type"), ("id int", "42846", "arity"), ("id int,ar text[],z int", "42846", "arity"),
        ("id int,ar int[]", "22P02", "input"), ("id int,ar int", "22P02", "input"),
        ("id int,other text[]", "42703", "field"), ("id int,ar text[]", "00000", None)
    ]:
        with db.transaction(force_rollback=True):
            target = None
            if columns is not None:
                db.execute(f"CREATE TEMP TABLE rtype({columns})")
                desc = descriptor(db, "rtype")
                namespace, persistence = db.execute("""SELECT nspname, relpersistence
                    FROM pg_class JOIN pg_namespace ON relnamespace=pg_namespace.oid
                    WHERE pg_class.oid='rtype'::regclass""").fetchone()
                target = dict(schema=namespace, persistence=persistence, kind=desc["kind"],
                              oid=desc["typeOid"], relationOid=desc["relationOid"], fields=desc["fields"])
            data = dict(complete=True, name="rtype", target=target)
            schema = dict(tables=[], routineInvocationArguments=[], plpgsqlArrayRow=data)
            for index in ([2] if step else [0, 1, 2, 3, 4, 6]):
                variant = sql.replace("[2]", f"[{index}]")
                with db.transaction(force_rollback=True):
                    db.execute(variant)
                    result = dict(type="rtype", typeOid=target["oid"] if target else None, field="ar", index=index)
                    rows = execute(db, "SELECT array_lower(v,1), v FROM (SELECT arrayassign1() AS v) s", state)
                    if step:
                        result.update(failedAt=step, sqlstate=state)
                    else:
                        (lower, values), = rows
                        assert values[index - lower] == "replace"
                        assert db.execute("SELECT arrayassign1()").fetchone() == (values,)
                        result.update(lower=lower, value=values)
                    verify(path, 422, variant, schema, state, "recordArray", result)
            if not step:
                for change in [dict(oid=0), dict(schema="public"), dict(persistence="p"),
                               dict(fields=[["id", 23], ["id", 1009]])]:
                    bad = {**schema, "plpgsqlArrayRow": {**data, "target": {**target, **change}}}
                    verify(path, 422, sql, bad, "outside", "recordArray")
                for changed in [sql.replace("[2]", "[129]"), sql.replace("foo,bar,baz", "foo,NULL,baz")]:
                    assert changed != sql
                    verify(path, 422, changed, schema, "outside", "recordArray")


def exercise(db, path):
    for k, pair in forms():
        for sql in pair:
            verify(path, k, sql, dict(tables=[]), "open")
            with db.transaction(force_rollback=True):
                db.execute("SET LOCAL search_path=public")
                (execute_into if k == 289 else record_array)(db, path, sql)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        exercise(db, Path(tmp) / "schema.json")
    assert CASES == Counter({
        "outside": 44, "00000": 16, "open": 4, "42P01": 4, "42704": 4,
        "42846": 4, "22P02": 4, "22004": 2, "42703": 2,
    }), CASES
    print("PL/pgSQL row variables and array-field writes", dict(CASES))


if __name__ == "__main__":
    main()
