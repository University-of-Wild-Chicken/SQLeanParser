#!/usr/bin/env python3
"""Check trigger programs in a private PostgreSQL 16.15 cluster."""
import argparse
from collections import Counter
from copy import deepcopy
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg
from psycopg import sql as pgsql

import check_plpgsql_delayed_compilation_cli as delayed
from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_trigger_bodies_cli import TRIGGER_BINDING
from check_procedure_call_cli import canonical
from check_vendored_postgresql_cli import source_spans, vendored_sources

PINS = {
    164: ("src/test/regress/sql/indirect_toast.sql", 47,
        "524d27e85f19d60830813eeaeeaa6c329548cd4d4c6450bbadfc3de14f32a2a6",
        "c3708965c93a0b991efa58015bcb5930a9029862f3e048faef8de5ebfb5397f5"),
    213: ("src/test/regress/sql/plpgsql.sql", 337,
        "4cde35a8d641c13c64d63d76a4125cc419455644d45a54b60720076fa8de5e4b",
        "c1a76f2f14460d603bd14ac5d477d452d5119a6d52542e18d57bd8b01f6c3dfb"),
    531: ("src/test/regress/sql/triggers.sql", 1315,
        "70e4dfe907b394994fdcfed5716c313dc354fabb939d9629ce3923ce5b94d11d",
        "768afc8efec2fc2908866cb3193f34555b8f2a34190cdd5bc02d31d63ca3507a"),
    532: ("src/test/regress/sql/triggers.sql", 1326,
        "8b1ccfb4c50311656a3a6a93b65871acceb01a699c00574e9eebdb9605d824a0",
        "bf0e00eba224126d99bafdd5cc9b3cf1b4211edde5f6ef3485cdbd48921b65a9"),
    89: ("src/test/regress/sql/copy.sql", 153,
        "be21ccc50bb7e9129e12447dc2afca3914a96fe760c26ed65017cc28c6ed62f8",
        "5bd2c6c0aa46cd54cdcdfcf7ed8527ece96886dae1c0975b48228c0fcabf005b"),
}
PROGRAMS = {
    89: ("cte_row_sources", "copy-progress", "triggerCopyProgress"),
    164: ("plpgsql_cursor_value", "trigger-record-call", "triggerRecordCall"),
    213: ("plpgsql_type_reference", "slot-assignment", "triggerSlot"),
    531: ("plpgsql_trigger_site", "trigger-ddl", "triggerDDL"),
    532: ("plpgsql_trigger_site", "trigger-ddl", "triggerDDL"),
}
CASES = Counter()


def forms():
    paths = {source: path for source, path, _ in vendored_sources()}
    assert PINS.keys() == PROGRAMS.keys()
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
    prior, kind, key = PROGRAMS[k]
    assert field is None or field in (key, "compileBinding")
    path.write_text(json.dumps(schema))
    flags = [] if schema is None else ["--schema", str(path)]
    for tier, good, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
        proc = invoke(["--assurance", tier, *flags], stdin=sql)
        doc = json.loads(proc.stdout)
        assert proc.returncode == EXIT_CODES[doc["status"]], (k, doc)
        creation = doc.pop("creationAssurance")
        assert creation["stage"] == "plpgsql-creation"
        if schema is None:
            assert creation["status"] == bad and creation["diagnostic"]["code"] == "postgresql.42601"
        else:
            check_registration(EXE, schema, sql, creation)
        assert doc["stage"] == "plpgsql-body"
        if state == "blocked":
            entry = delayed.prior_entry(PINS[k][:2], doc, tier)
            assert schema is None and entry["status"] == "unsupported"
            assert entry["diagnostic"]["code"] == prior and "independentBody" in entry
            assert key not in entry and "compileBinding" not in entry
        elif field == "compileBinding":
            assert doc["status"] == (bad if state == "42601" else "unsupported"), (state, doc)
            assert key not in doc and "staticContract" not in doc
            if state == "outside":
                assert field not in doc
            else:
                assert doc[field] == expected and doc["externalConditions"]
                assert doc["diagnostic"]["code"] == ("postgresql.42601" if state == "42601"
                                                    else "plpgsql_query_expression")
        elif state == "open":
            from plpgsql_body_context import symbolic_body
            first = {89: None, 164: "42883", 213: "42601", 531: "42P01", 532: "42P01"}[k]
            assert doc["bodyContext"]["site"] == ("compilation" if k == 213 else "trigger")
            assert doc["status"] == (bad if first else good), (k, doc)
            if first:
                assert doc["diagnostic"]["code"] == "postgresql." + first, (k, doc)
            assert symbolic_body(doc)["diagnostic"]["code"] == prior, (k, doc)
            claim = doc["staticContract"]
            assert claim["kind"] == kind and claim["stage"] == "trigger-firing"
            assert claim["conditions"] and claim["obligations"]
        elif state == "outside":
            assert doc["status"] == "unsupported" and key not in doc and "staticContract" not in doc, (k, doc)
            assert doc["diagnostic"]["code"] == "plpgsql_trigger_observation", (k, doc)
        else:
            assert doc["status"] == (good if state == "00000" else bad), (k, doc)
            assert doc["externalConditions"] and doc["triggerInvocationChecked"]
            if state != "00000":
                assert doc["diagnostic"]["code"] == "postgresql." + state, (k, doc)
            assert doc[key] == expected and "staticContract" not in doc, (k, doc, expected)
        if tier == "contract":
            contract, registration = doc, creation
    typed = invoke(["--postgres-typed", *flags], stdin=sql)
    assert typed.returncode == 0
    item, = json.loads(typed.stdout)["statements"]
    if state == "blocked":
        nested = item["static"]["bodyAssurance"]["conditionalEntry"].pop("staticContract")
        assert nested["kind"] == "trigger-lookup" and nested["invocation"] == "unresolved"
        assert "staticContract" not in contract["conditionalEntry"]
    assert item["static"] == {**registration, "bodyAssurance": contract}


def execute(db, command, state="00000", params=None, message=None):
    try:
        with db.transaction():
            result = db.execute(command, params)
            rows = result.fetchall() if result.description else []
    except psycopg.Error as e:
        assert e.sqlstate == state, (command, e, state)
        assert message is None or message in e.diag.message_primary, (e, message)
        assert "PL/pgSQL function" in e.diag.context
        return []
    assert state == "00000", (command, state)
    return rows


def columns(db, name):
    result = db.execute("""SELECT attname,format_type(atttypid,atttypmod),NOT attnotnull
        FROM pg_attribute WHERE attrelid=%s::regclass AND attnum>0 AND NOT attisdropped
        ORDER BY attnum""", (name,)).fetchall()
    assert result
    return dict(schema="public", name=name, exposeUnqualified=True,
                columns=[dict(name=c, type=t, nullable=nullable) for c, t, nullable in result])


def snapshot(db, table="probe", operation="insert", row=True, others=()):
    binding, = db.execute(TRIGGER_BINDING.replace("public.probe", "public." + table)).fetchone()
    assert binding["bytes"] == [] and binding["nargs"] == 0
    assert binding["typeBits"] in ([4] if not row else [7 if operation == "insert" else 19, 23])
    return dict(tables=[columns(db, t) for t in (table, *others)],
                triggerInvocation=dict(schema="public", table=table, operation=operation, rowLevel=row,
                                       timing="before" if row else "after"),
                triggerDepth=1, triggerBinding={**binding, "arguments": []})


def exercise_one(path, k, sql, schema, data, state, result, controls=False):
    field = PROGRAMS[k][2]
    full = {**schema, field: data}
    verify(path, k, sql, full, state, field, dict(triggerOid=schema["triggerBinding"]["triggerOid"], **result))
    if controls:
        for change in [
            {"triggerDepth": 2},
            {"triggerBinding": {**schema["triggerBinding"], "enabled": "D"}},
            {"triggerBinding": {**schema["triggerBinding"], "typeBits": 6}},
            {field: {**data, "complete": False}},
            {field: {**data, "unknown": 1}},
        ]:
            verify(path, k, sql, {**full, **change}, "outside", field)


def ddl(db, path, k, sql):
    primary = k == 531
    target = "trigger_ddl_table"
    column = "col1" if primary else "col2"
    cases = [
        ("missing", [], "42P01"), ("active", [], "55006"), ("active-wrong", [], "55006"),
        ("wrong", [], "42703"), ("empty", [], "00000"), ("distinct", [1, 2], "00000"),
        ("null", [None, None], "23502" if primary else "00000"),
        ("duplicate", [1, 1], "23505" if primary else "00000"),
        ("both", [None, 1, 1], "23505" if primary else "00000"),
    ]
    for scenario, keys, state in cases:
        with db.transaction(force_rollback=True):
            table = target if scenario.startswith("active") else "probe"
            names = ["other", "extra"] if scenario.endswith("wrong") else ["col1", "col2"]
            if table == "probe":
                db.execute("CREATE TABLE probe (i integer, j integer)")
            if scenario != "missing":
                db.execute(f"CREATE TABLE {target} ({names[0]} integer, {names[1]} integer)")
            for value in keys:
                db.execute(f"INSERT INTO {target}({column}) VALUES(%s)", (value,))
            db.execute(f"CREATE TRIGGER tg BEFORE INSERT ON {table} FOR EACH ROW EXECUTE FUNCTION trigger_ddl_func()")
            oid, = db.execute("SELECT to_regclass(%s)::oid::bigint", (target,)).fetchone()
            other = [target] if table != target and oid else []
            schema = snapshot(db, table, others=other)
            data = dict(complete=True, target=target, relationOid=oid, keyValues=keys)
            result = dict(table=target, column=column, command="primary-key" if primary else "index")
            rows = execute(db, f"INSERT INTO {table} VALUES (1,42) RETURNING *", state)
            if state == "00000":
                assert rows == [(1, 42)]
                index, unique, pk, notnull = db.execute("""
                    SELECT relname,indisunique,indisprimary,attnotnull
                    FROM pg_index JOIN pg_class ON indexrelid=oid
                    JOIN pg_attribute ON attrelid=indrelid AND attnum=indkey[0]
                    WHERE indrelid='trigger_ddl_table'::regclass""").fetchone()
                assert unique == pk == notnull == primary
                result.update(index=index, unique=unique, setsNotNull=notnull, returned="new")
            else:
                result.update(sqlstate=state)
                assert db.execute(f"TABLE {table}").fetchall() == []
                assert not db.execute("SELECT FROM pg_index WHERE indrelid=%s", (oid,)).fetchall()
            exercise_one(path, k, sql, schema, data, state, result, scenario == "active")
            if scenario == "distinct":
                for bad in (dict(relationOid=schema["triggerBinding"]["relationOid"]),
                            dict(keyValues=[2147483648]), dict(target="other")):
                    verify(path, k, sql, {**schema, "triggerDDL": {**data, **bad}}, "outside", "triggerDDL")


def record(db, path, sql):
    db.execute("CREATE TABLE probe (i integer, j integer)")
    db.execute("INSERT INTO probe VALUES (2,NULL)")
    db.execute("CREATE TRIGGER tg BEFORE INSERT OR UPDATE ON probe FOR EACH ROW EXECUTE FUNCTION update_using_indirect()")
    name = "make_tuple_indirect"
    assert db.execute("SELECT NOT EXISTS (SELECT FROM pg_proc WHERE proname=%s) AND "
                      "NOT EXISTS (SELECT FROM pg_type WHERE typname=%s)", (name, name)).fetchone() == (True,)
    definition = "CREATE FUNCTION public.make_tuple_indirect(public.probe) RETURNS public.probe LANGUAGE sql RETURN $1"
    for present in (False, True):
        state, target, oid = "42883", None, None
        if present:
            db.execute(definition)
            oid, = db.execute("SELECT 'make_tuple_indirect(probe)'::regprocedure::oid::bigint").fetchone()
            state, target = "00000", dict(oid=oid, definition=definition)
        for op, cmd, expected in [
                ("insert", "INSERT INTO probe VALUES (1,NULL)", (1, None)),
                ("update", "UPDATE probe SET j=3 WHERE i=2", (2, 3))]:
            schema = snapshot(db, operation=op)
            rows = execute(db, cmd + " RETURNING *", state, message=name if not present else None)
            assert rows == ([expected] if present else [])
            data = dict(complete=True, name=name, visibleType=False, target=target)
            result = dict(callee=name, functionOid=oid, newPreserved=present)
            exercise_one(path, 164, sql, schema, data, state, result, op == "insert")
            if present:
                for change in ("RETURN NULL", "RETURN $2"):
                    bad = {**data, "target": {**target, "definition": definition.replace("RETURN $1", change)}}
                    verify(path, 164, sql, {**schema, "triggerRecordCall": bad}, "outside", "triggerRecordCall")
            else:
                assert db.execute("TABLE probe").fetchall() == [(2, None)]
                bad = {**data, "visibleType": True}
                verify(path, 164, sql, {**schema, "triggerRecordCall": bad}, "outside", "triggerRecordCall")


OBSERVER = """
CREATE FUNCTION observe_progress() RETURNS trigger LANGUAGE plpgsql AS $$
BEGIN
  INSERT INTO observations SELECT (
    SELECT json_build_object('pid',pid,'relid',relid::bigint,'command',command,'type',type,
      'bytesProcessed',bytes_processed,'bytesTotal',bytes_total,
      'tuplesProcessed',tuples_processed,'tuplesExcluded',tuples_excluded)
    FROM pg_stat_progress_copy WHERE pid=pg_backend_pid());
  RETURN NULL;
END$$
"""


def progress(db, path, sql):
    db.execute("SET LOCAL stats_fetch_consistency='cache'")
    db.execute("CREATE TABLE probe(i integer,j integer)")
    db.execute("CREATE TABLE observations(value json)")
    db.execute(OBSERVER)
    # Identical snapshot, no writes to the invoking relation.
    db.execute("CREATE TRIGGER aa AFTER INSERT ON probe FOR EACH STATEMENT EXECUTE FUNCTION observe_progress()")
    db.execute("CREATE TRIGGER tg AFTER INSERT ON probe FOR EACH STATEMENT "
               "EXECUTE FUNCTION notice_after_tab_progress_reporting()")
    schema = snapshot(db, row=False)
    pid, = db.execute("SELECT pg_backend_pid()").fetchone()
    text = "1\t42\n2\t43\n3\t44\n"
    for scenario in ("plain", "cached", "pipe", "file"):
        notes = []

        def receive(diag):
            notes.append(diag.message_primary)
        if scenario != "cached":
            db.execute("SELECT pg_stat_clear_snapshot()")
        db.add_notice_handler(receive)
        try:
            if scenario == "plain":
                db.execute("INSERT INTO probe VALUES (1,42)")
            elif scenario == "file":
                with TemporaryDirectory() as tmp:
                    fixture = Path(tmp, "rows.tsv")
                    fixture.write_text(text)
                    db.execute(pgsql.SQL("COPY probe FROM {} WHERE i>1").format(pgsql.Literal(str(fixture))))
            else:
                with db.cursor().copy("COPY probe FROM STDIN WHERE i>1") as copy:
                    copy.write(text)
        finally:
            db.remove_notice_handler(receive)
        (row,), = db.execute("DELETE FROM observations RETURNING value").fetchall()
        assert len(notes) == 1
        if scenario in ("plain", "cached"):
            assert row is None and notes == ["progress: <NULL>"], (scenario, row, notes)
            value = None
        else:
            assert row["pid"] == pid and row["relid"] == schema["triggerBinding"]["relationOid"]
            value = json.loads(notes[0].removeprefix("progress: "))
            assert value == dict(relname="probe", type=scenario.upper(), command="COPY FROM",
                                 tuples_processed=2, tuples_excluded=1,
                                 has_bytes_total=scenario == "file", has_bytes_processed=True), value
        data = dict(complete=True, backendPid=pid, row=row)
        result = dict(found=row is not None, value=value, returnIgnored=True)
        exercise_one(path, 89, sql, schema, data, "00000", result, scenario == "pipe")
        if row:
            for change in [dict(relid=row["relid"]+1), dict(pid=pid+1), dict(command="COPY TO"),
                           dict(bytesTotal=2**63)]:
                bad = {**data, "row": {**row, **change}}
                verify(path, 89, sql, {**schema, "triggerCopyProgress": bad}, "outside", "triggerCopyProgress")


def anchors(db, path, sql):
    for outcome in ("missing-table", "missing-column", "resolved"):
        with db.transaction(force_rollback=True):
            tables, oid = [], None
            if outcome != "missing-table":
                db.execute("CREATE TABLE hslot(hubname char(14), slotno int, slotlink char(20))")
                if outcome == "resolved":
                    db.execute("ALTER TABLE hslot ADD COLUMN slotname char(20)")
                    db.execute("CREATE TABLE hub(name char(14), comment text, nslots integer)")
                    tables.append(columns(db, "hub"))
                tables.append(columns(db, "hslot"))
                oid, = db.execute("SELECT 'hslot'::regclass::oid::bigint").fetchone()
            try:
                with db.transaction():
                    db.execute(sql)
            except psycopg.Error as e:
                assert outcome != "resolved" and e.sqlstate == "42601" and "%" in e.diag.message_primary
            else:
                assert outcome == "resolved"
            if outcome == "missing-table":
                verify(path, 213, sql, None, "blocked")
            anchor = dict(schema="public", table="hslot", column="slotname", relationOid=oid, complete=True)
            schema = dict(tables=tables, plpgsqlTypeAnchor=anchor)
            result = dict(stage="compilation", kind="type-reference", table="hslot", column="slotname",
                          relationOid=oid, outcome=outcome)
            if outcome == "resolved":
                result["type"] = "character(20)"
            else:
                result["sqlstate"] = "42601"
            verify(path, 213, sql, schema, "bound" if outcome == "resolved" else "42601", "compileBinding", result)
            if outcome != "missing-column":
                for change in [dict(complete=False), dict(column="wrong")]:
                    bad = {**schema, "plpgsqlTypeAnchor": {**anchor, **change}}
                    verify(path, 213, sql, bad, "outside", "compileBinding")


def slot(db, path, sql):
    db.execute("CREATE TABLE hub(name char(14), comment text, nslots integer)")
    db.execute("CREATE TABLE hslot(slotname char(20), hubname char(14), slotno integer, slotlink char(20))")
    db.execute(sql)
    db.execute("CREATE TRIGGER tg BEFORE INSERT OR UPDATE ON hslot FOR EACH ROW EXECUTE FUNCTION tg_hslot_biu()")
    db.execute("INSERT INTO hub VALUES ('unit',NULL,4),('other',NULL,3),('abc12345678901',NULL,500),"
               "(' short ',NULL,NULL)")
    hubs = [dict(name=name, nslots=limit) for name, limit in db.execute("SELECT name::text,nslots FROM hub")]
    long_name = "abc12345678901"
    for name, number, branch, value in [
            (None, 1, "missing-hub", None), ("absent", 1, "missing-hub", None),
            ("unit", 0, "bounds", None), ("unit", 5, "bounds", None),
            ("unit", 4, "assigned", "HS.unit.4"), ("unit", None, "assigned", None),
            ("unit   ", 1, "assigned", "HS.unit.1"), (" short", 8, "assigned", "HS.short.8"),
            (long_name, 55, "assigned", "HS.abc12345678901.55"),
            (long_name, 105, "length", "HS.abc12345678901.105")]:
        schema = snapshot(db, "hslot", others=("hub",))
        data = dict(complete=True, hubs=hubs, hubname=name, slotno=number, oldHub=None)
        result = dict(anchorType="character(20)", branch=branch)
        state = "00000" if branch == "assigned" else "P0001"
        message = (f'HSlot slotname "{value}" too long (20 char max)' if branch == "length"
                   else "no manual manipulation of HSlot")
        rows = execute(db, "INSERT INTO hslot (hubname,slotno) VALUES(%s,%s) RETURNING slotname::text",
                       state, (name, number), message)
        if branch == "assigned":
            assert rows == [(value,)]
            result["slotname"] = value
        elif branch == "length":
            result["attempted"] = value
        exercise_one(path, 213, sql, schema, data, state, result, name == "absent")
        if name == "absent":
            for change in [dict(hubs=hubs+[dict(name="unit ", nslots=2)]), dict(oldHub="old"),
                           dict(hubname="x"*15), dict(slotno=2**31)]:
                verify(path, 213, sql, {**schema, "triggerSlot": {**data, **change}}, "outside", "triggerSlot")
        db.execute("TRUNCATE hslot")
    db.execute("INSERT INTO hslot (hubname,slotno) VALUES ('unit',1)")
    for name, remove, branch in [("unit ", False, "assigned"), ("other", False, "old-hub"),
                                 ("other", True, "assigned")]:
        if remove:
            db.execute("DELETE FROM hub WHERE name='unit'")
            hubs = [h for h in hubs if h["name"] != "unit"]
        schema = snapshot(db, "hslot", "update", others=("hub",))
        data = dict(complete=True, hubs=hubs, hubname=name, slotno=2, oldHub="unit")
        state = "00000" if branch == "assigned" else "P0001"
        result = dict(anchorType="character(20)", branch=branch)
        rows = execute(db, "UPDATE hslot SET hubname=%s, slotno=2 RETURNING slotname::text",
                       state, (name,), "no manual manipulation of HSlot")
        if branch == "assigned":
            assert rows == [(f"HS.{name.strip()}.2",)]
            result["slotname"] = rows[0][0]
        else:
            assert db.execute("SELECT hubname::text FROM hslot").fetchone() == ("unit",)
        exercise_one(path, 213, sql, schema, data, state, result, branch == "old-hub")


def exercise(db, path):
    for k, pair in forms():
        for sql in pair:
            verify(path, k, sql, dict(tables=[]), "open")
            with db.transaction(force_rollback=True):
                db.execute("SET LOCAL search_path=public")
                if k == 213:
                    anchors(db, path, sql)
                    slot(db, path, sql)
                    continue
                db.execute(sql)
                if k == 89:
                    progress(db, path, sql)
                elif k == 164:
                    record(db, path, sql)
                else:
                    ddl(db, path, k, sql)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        exercise(db, Path(tmp) / "schema.json")
    assert CASES == Counter({
        "outside": 126, "00000": 40, "P0001": 12, "open": 10, "55006": 8, "42883": 4,
        "42P01": 4, "42703": 4, "23505": 4, "23502": 2, "42601": 4, "blocked": 2, "bound": 2,
    }), CASES
    print("PL/pgSQL trigger programs and firings", dict(CASES))


if __name__ == "__main__":
    main()
