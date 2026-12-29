#!/usr/bin/env python3
"""Compare PL/pgSQL data and event trigger contexts with actual PostgreSQL 16 firings."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

from check_plpgsql_body_corpus import SOURCE, statements
from check_plpgsql_query_cli import report
from check_postgresql_cli import connection, sql_literal
from check_assurance_cli import invoke
from check_procedure_call_cli import canonical, native
from check_vendored_postgresql_cli import source_spans, vendored_sources
from plpgsql_body_context import symbolic_body


def definition(body, kind="trigger", args=""):
    return f"CREATE FUNCTION f({args}) RETURNS {kind} LANGUAGE plpgsql AS $$ {body} $$"


def vendored_firings(pg, path):
    """Exercise pinned function bodies on explicit ordinary-table fixtures.

    The upstream scripts use partition trees, foreign tables and views. Each
    control supplies its own row descriptor and compares a BEFORE INSERT effect.
    A None predicate means the function should suppress the inserted row.
    """
    cases = {
        "postgres_fdw": {1462: "c3='x_trig_update'", 1588: "a=12", 1915: "f2='x triggered !'",
                         2444: "b='x triggered !'"},
        "copy2": {9: "e='before trigger fired'"},
        "copydml": {74: "id=2"},
        "fast_default": {423: "id=2"},
        "foreign_key": {2107: None},
        "generated": {545: "a=2", 626: "a=10 AND b=300"},
        "insert": {402: "b=4", 453: "c='b'", 592: "a=2", 622: None},
        "plpgsql": {397: "slotname='AA'", 426: "slotlink=''", 455: "backlink=''"},
        "rangefuncs": {492: None},
        "triggers": {154: "f1=20", 430: "a=2", 650: "description='updated in trigger'", 713: "a=2",
                     1095: "id=2", 1653: "a=2", 1693: "a=3", 1704: "b=4",
                     1712: "c='x did INSERT'", 1730: "a=3", 1750: "a=5", 2166: "b=1003"},
        "updatable_views": {1089: "b=10"},
        "update": {307: "b=4", 355: "c=5", 594: "b=2", 613: None},
        "with": {1560: "a=2"},
    }
    native(pg, 'CREATE SCHEMA "S 1"; CREATE SCHEMA fkpart11')
    templates = {}
    for upstream, file, _ in vendored_sources():
        stem = Path(upstream).stem
        if stem not in cases:
            continue
        text = file.read_text()
        for kind, start, end in source_spans(text):
            if kind != "sql":
                continue
            line = text.count("\n", 0, start) + 1
            if line in cases[stem]:
                assert (stem, line) not in templates
                templates[stem, line] = text[start:end].rstrip(";")
    assert len(templates) == sum(map(len, cases.values()))
    generic = {("fast_default", 423), ("foreign_key", 2107), ("generated", 545),
               ("triggers", 430), ("update", 613)}
    projected = {
        "postgres_fdw": {1462, 1588, 1915, 2444}, "copy2": {9}, "generated": {626},
        "insert": {402, 453, 592}, "plpgsql": {426,455}, "triggers": {154, 650, 1693, 1704, 1712, 1730, 1750, 2166},
        "updatable_views": {1089}, "update": {307, 355, 594},
    }
    resolved = 0
    for (stem, line), sql in templates.items():
        name = re.match(r"CREATE\s+(?:OR\s+REPLACE\s+)?FUNCTION\s+([^()]+)\(", sql, re.I)[1].strip()
        # The independent firing leaves the field requirements available
        # for a different supplied descriptor below.
        path.write_text('{"tables":[]}')
        copies_row = (stem, line) == ("triggers", 713)
        if copies_row:
            report(path, sql, "invalid", "relation_binding")
        else:
            selected = report(path, sql)
            if (stem, line) not in generic:
                assert selected["bodyContext"]["site"] == ("descriptor" if (stem, line) == ("postgres_fdw", 1462)
                                                           else "trigger")
        pending = None
        if line in projected.get(stem, set()):
            reason = "plpgsql_expression" if stem == "plpgsql" else "plpgsql_field_assignment"
            prior = symbolic_body(selected)
            assert prior["status"] == "unsupported" and prior["diagnostic"]["code"] == reason
            pending = prior["staticContract"]
            assert pending["kind"] == "trigger-fields" and pending["stage"] == "trigger-descriptor"
            assert pending["conditions"] and pending["obligations"] and pending["assignments"]
            assert all(d["type"] in ("integer","text") for d in pending["assignments"])
            assert symbolic_body(report(path, canonical(sql))) == prior
            resolved += 1
        columns = {"id": 2, "a": 2, "b": 3, "c": 4, "f1": 2, "f2": "x", "c3": "x",
                   "e": "x", "data": "x", "description": "x", "slotname": "AA",
                   "slotlink": None, "backlink": None}
        if (stem, line) == ("postgres_fdw", 2444):
            columns["b"] = "x"
        if (stem, line) == ("insert", 592):
            columns["a"] = 0
        if (stem, line) in {("insert", 453), ("triggers", 1712)}:
            columns["c"] = "x"
        types = {k: "int" if isinstance(v, int) else "text" for k, v in columns.items()}
        table = {"schema": "public", "name": "probe", "exposeUnqualified": True,
                 "columns": [{"name": k, "type": t, "nullable": True} for k, t in types.items()]}
        site = {"schema": "public", "table": "probe", "operation": "insert",
                "timing": "before", "rowLevel": True}
        tables = [table]
        if copies_row:
            tables.append({**table, "name": "main_table",
                           "columns": [c for c in table["columns"] if c["name"] in ("a", "b")]})
        path.write_text(json.dumps({"tables": tables, "triggerInvocation": site}))
        fields = ",".join(f"{k} {t}" for k, t in types.items())
        values = ",".join("NULL" if v is None else repr(v) for v in columns.values())
        expected = cases[stem][line]
        for spelling in (sql, canonical(sql)):
            result = report(path, spelling)
            assert result["triggerInvocationChecked"]
            if pending is not None:
                assert result["checkedTriggerFields"] == pending, (stem, line, result)
                target = pending["assignments"][0]["field"]
                missing = {**table, "columns": [c for c in table["columns"] if c["name"] != target]}
                path.write_text(json.dumps({"tables": [missing], "triggerInvocation": site}))
                rejected = report(path, spelling, "invalid", "postgresql.42703")
                assert "checkedTriggerFields" not in rejected
                path.write_text(json.dumps({"tables": tables, "triggerInvocation": site}))
            statement = f"""BEGIN; CREATE TABLE probe({fields}); {spelling};
                CREATE TRIGGER tg BEFORE INSERT ON probe FOR EACH ROW EXECUTE FUNCTION {name}('AA');
                INSERT INTO probe VALUES({values}) RETURNING {expected or 'TRUE'};"""
            if copies_row:
                native(pg, statement, "42P01")
                result = native(pg, "BEGIN; CREATE TABLE main_table(a int,b int);" + statement.removeprefix("BEGIN;")
                                + "SELECT a,b FROM main_table; ROLLBACK;")
                assert result == "t\n2|3", result
                continue
            result = native(pg, statement + "ROLLBACK;")
            assert result == ("" if expected is None else "t"), (stem, line, result)
    assert resolved == 23
    return len(templates)


def vendored_updates(pg, path):
    """Check both branches of upstream triggers that propagate a changed key."""
    # Source line, function, field on the firing row, target table, target field.
    # The first three propagate the UPDATE. The last six replace a target row
    # and return NULL, suppressing the original UPDATE.
    cases = [
        (130, "tg_room_au", "roomno", "wslot", "roomno"),
        (179, "tg_pfield_au", "name", "pslot", "pfname"),
        (232, "tg_system_au", "name", "iface", "sysname"),
        (478, "tg_pslot_bu", "slotname", "pslot", "slotname"),
        (507, "tg_wslot_bu", "slotname", "wslot", "slotname"),
        (536, "tg_pline_bu", "slotname", "pline", "slotname"),
        (565, "tg_iface_bu", "slotname", "iface", "slotname"),
        (594, "tg_hslot_bu", "slotname", "hslot", "slotname"),
        (623, "tg_phone_bu", "slotname", "phone", "slotname"),
    ]
    sources = {line: sql for _, line, sql in statements(SOURCE.read_text())}
    fields = "roomno name slotname pfname slotlink backlink phonenumber comment sysname ifname hubname".split()
    types = {**dict.fromkeys(fields, "text"), "slotno": "int"}
    columns = ", ".join(f"{name} {typ}" for name, typ in types.items())
    probe = {"schema": "public", "name": "probe", "exposeUnqualified": True,
             "columns": [{"name": name, "type": typ, "nullable": True} for name, typ in types.items()]}
    site = {"schema": "public", "table": "probe", "operation": "update", "timing": "before", "rowLevel": True}
    for line, function, key, target, field in cases:
        source = sources[line].rstrip(";")
        assert source.startswith(f"create function {function}()"), line
        for sql in (source, canonical(source)):
            path.write_text('{"tables":[]}')
            first = report(path, sql, "invalid", "postgresql.42P01")
            assert first["bodyContext"]["site"] == "trigger"
            assert symbolic_body(first)["diagnostic"]["code"] == "plpgsql_expression"
            path.write_text(json.dumps({"tables": [probe], "triggerInvocation": site}))
            report(path, sql, "invalid", "relation_binding")
            setup = f"""BEGIN; CREATE TABLE probe({columns}); INSERT INTO probe({key}) VALUES ('x');
                {sql}; CREATE TRIGGER tg BEFORE UPDATE ON probe FOR EACH ROW EXECUTE FUNCTION {function}();"""
            # PostgreSQL only plans the target statement on the changed-key path.
            untouched = native(pg, setup + f"UPDATE probe SET {key}='x' RETURNING {key}; ROLLBACK;")
            assert untouched == "x", (line, untouched)
            update = f"UPDATE probe SET {key}='y';"
            native(pg, setup + update, "42P01")
            tables = [probe, {**probe, "name": target}]
            path.write_text(json.dumps({"tables": tables, "triggerInvocation": site}))
            assert report(path, sql)["triggerInvocationChecked"]
            result = native(pg, setup + f"""
                CREATE TABLE {target}({columns}); INSERT INTO {target}({field}) VALUES ('x');
                {update} SELECT {key} FROM probe; SELECT {field} FROM {target}; ROLLBACK;""")
            assert result == ("x\ny" if key == "slotname" else "y\ny"), (line, result)
    return len(cases)


def image_templates():
    """Read the selected handler definitions. No extension is installed."""
    wanted = {("postgres_fdw", 1788), ("merge", 580), ("object_address", 36),
              *(("triggers", line) for line in [534, 607, 630, 1343, 1364, 1629])}
    templates = {}
    for upstream, file, _ in vendored_sources():
        stem = Path(upstream).stem
        if not any(stem == name for name, _ in wanted):
            continue
        text = file.read_text()
        for kind, start, end in source_spans(text):
            key = (stem, text.count("\n", 0, start) + 1)
            if kind == "sql" and key in wanted:
                assert key not in templates
                templates[key] = text[start:end].rstrip(";")
    assert templates.keys() == wanted
    return {n: sql for (_, n), sql in templates.items()}


def trigger_output(pg, sql, state=None):
    """Retain the catalog bytes and notices from the backend that fired the trigger."""
    result = subprocess.run([*pg, "-XAtq", "-v", "ON_ERROR_STOP=1", "-v", "VERBOSITY=verbose"],
                            input=sql, text=True, capture_output=True, timeout=30)
    errors = re.findall(r"(?m)^ERROR:  ([A-Z0-9]{5}):", result.stderr)
    assert (result.returncode == 0) == (state is None) and errors == ([state] if state else []), (
        sql, result.stdout, result.stderr, state)
    return result.stdout.splitlines(), result.stderr


def image_controls(pg, path):
    """Type-check and fire the same ordinary-table triggers, including null images."""
    templates = image_templates()
    columns = [{"name": name, "type": typ, "nullable": True}
               for name, typ in [("f1", "int"), ("key", "int"), ("color", "text")]]
    table = dict(name="probe", schema="public", exposeUnqualified=True, columns=columns)
    base = "BEGIN;SET LOCAL statement_timeout='5s';CREATE TABLE probe(f1 int,key int,color text);"
    def context(op, timing, row=True):
        return dict(tables=[table], triggerInvocation=dict(schema="public", table="probe",
                    operation=op, timing=timing, rowLevel=row))

    count = 0
    def images(src, op, call, value, notice="", *, timing="before", row=True, initial="", state=None):
        nonlocal count
        sql = templates[src] if isinstance(src, int) else src
        handler = re.match(r"CREATE\s+(?:OR\s+REPLACE\s+)?FUNCTION\s+([^()]+)\(", sql, re.I)[1].strip()
        ctx = context(op, timing, row)
        path.write_text(json.dumps(ctx))
        for spelling in (sql, canonical(sql)):
            result = report(path, spelling, "invalid" if state else "valid", "postgresql."+state if state else None)
            assert result["triggerInvocationChecked"]
            prelude = base + ("CREATE SCHEMA addr_nsp;" if src == 36 else "") + initial + spelling
            ddl = (f";CREATE TRIGGER tg {timing} {op} ON probe FOR EACH {'ROW' if row else 'STATEMENT'} "
                   f"EXECUTE FUNCTION {handler}('first','second');")
            output, diagnostics = trigger_output(pg, prelude + ddl + call + ";ROLLBACK", state)
            assert output == value and notice in diagnostics, (src, output, value, notice, diagnostics)
            count += 1

    add = "INSERT INTO probe VALUES(3,4,'red') RETURNING *"
    prior = "INSERT INTO probe VALUES(3,4,'red');"
    update = "UPDATE probe SET color='blue' RETURNING *"
    remove = "DELETE FROM probe RETURNING *"
    for line in [534, 1788]:
        images(line, "insert", add, ["3|4|red"], "NEW: (3,4,red)")
        images(line, "update", update, ["3|4|blue"], "OLD: (3,4,red)", initial=prior)
        images(line, "delete", remove, ["3|4|red"], "OLD: (3,4,red)", initial=prior)
    images(580, "insert", add, ["3|4|red"], "BEFORE INSERT ROW trigger row: (3,4,red)")
    images(580, "update", update, ["3|4|blue"], "(3,4,red) -> (3,4,blue)", initial=prior)
    images(580, "delete", remove, ["3|4|red"], "BEFORE DELETE ROW trigger row: (3,4,red)", initial=prior)
    images(580, "insert", add, ["3|4|red"], "AFTER INSERT STATEMENT trigger", timing="after", row=False)
    for line in [607, 630]:
        images(line, "update", update, ["3|4|blue"], "row 3 changed", initial=prior)
        images(line, "update", "UPDATE probe SET key=key RETURNING *", ["3|4|red"], "row 3 not changed", initial=prior)
        images(line, "update", "UPDATE probe SET key=key RETURNING *", ["3|4|"],
               "row 3 changed" if line == 607 else "row 3 not changed",
               initial="INSERT INTO probe VALUES(3,4,NULL);")
    images(1343, "insert", add, ["3|5|red trig modified"], "before insert (new, modified): (3,5,")
    images(1343, "update", update, ["3|4|blue"], "before update (old): (3,4,red)", initial=prior)
    images(1364, "insert", add, ["3|4|red"], "after insert (new): (3,4,red)", timing="after")
    images(1364, "update", update, ["3|4|blue"], "after update (new): (3,4,blue)", timing="after", initial=prior)
    images(36, "insert", add, [], state="2F005")
    for expr, expected in [("OLD::text", "(3,4,red)"), ("pg_catalog.row_to_json(NEW)::text", '{"f1":3,"key":4,"color":"blue"}'),
                           ("TG_RELID::regclass::text", "probe"), ("NEW.f1", "3"), ("TG_NARGS", "2")]:
        images(definition("BEGIN NEW.color := " + expr + "; RETURN NEW; END"), "update",
               "UPDATE probe SET color='blue' RETURNING color", [expected], initial=prior)
    images(definition("BEGIN NEW.f1 := true; RETURN NEW; END"), "insert", add, [], state="22P02")
    conditional = definition("BEGIN IF TG_OP='INSERT' AND TG_LEVEL='ROW' THEN RETURN NEW; END IF; END")
    images(conditional, "insert", add, ["3|4|red"])
    images(conditional, "update", update, [], state="2F005", initial=prior)
    decline = definition("BEGIN IF TG_OP <> 'DELETE' THEN NULL; ELSIF TG_WHEN='BEFORE' THEN RETURN OLD; END IF; END")
    images(decline, "delete", remove, ["3|4|red"], initial=prior)
    images(decline, "insert", add, [], state="2F005")
    static = definition("BEGIN IF TG_WHEN='AFTER' AND TG_LEVEL='STATEMENT' THEN RETURN NULL; END IF; END")
    images(static, "insert", add, ["3|4|red"], timing="after", row=False)
    images(static, "insert", add, [], state="2F005")
    # Column metadata does not bind an application serializer or determine
    # a branch controlled by a field's runtime value.
    path.write_text(json.dumps(context("insert", "before")))
    for src, reason in [
        (definition("BEGIN NEW.color := public.row_to_json(NEW)::text; RETURN NEW; END"), "plpgsql_expression"),
        (definition("BEGIN IF NEW.key=4 THEN RETURN NEW; END IF; END"), "routine_plpgsql_fallthrough"),
    ]:
        for sql in (src, canonical(src)):
            report(path, sql, "unsupported", reason)
    return count


TRIGGER_BINDING = """
SELECT json_build_object(
  'triggerOid', t.oid::bigint, 'relationOid', t.tgrelid::bigint, 'functionOid', t.tgfoid::bigint,
  'triggerName', t.tgname, 'functionSchema', fns.nspname, 'functionName', p.proname,
  'schema', n.nspname, 'table', c.relname, 'kind', c.relkind,
  'typeBits', t.tgtype, 'enabled', t.tgenabled, 'internal', t.tgisinternal,
  'nargs', t.tgnargs,
  'bytes', ARRAY(SELECT get_byte(t.tgargs,i) FROM generate_series(0,octet_length(t.tgargs)-1) i ORDER BY i))
FROM pg_trigger t JOIN pg_class c ON t.tgrelid=c.oid JOIN pg_namespace n ON n.oid=c.relnamespace
  JOIN pg_proc p ON p.oid=t.tgfoid JOIN pg_namespace fns ON fns.oid=p.pronamespace
WHERE t.tgname='tg' AND t.tgrelid='public.probe'::regclass;
"""


def bound_trigger_cases(pg):
    """Each metadata record comes from the same transaction as its firing."""
    initializer = image_templates()[1629]
    field = definition("BEGIN NEW.f1 := TG_ARGV[0]; RETURN NEW; END")
    for source, name, index, args, state, value in [
        (initializer, "trigger_notice", 1, ["note", "24"], None, []),
        (initializer, "trigger_notice", 1, ["note"], None, []),
        (initializer, "trigger_notice", 1, ["note", "bad"], "22P02", []),
        (initializer, "trigger_notice", 1, ["note", "2147483648"], "22003", []),
        (field, "f", 0, ["-17", "ignored"], None, ["-17"]),
        (field, "f", 0, [], None, ["NULL"]),
        (field, "f", 0, [""], "22P02", []),
        (field, "f", 0, ["2147483648"], "22003", []),
    ]:
        for sql in (source, canonical(source)):
            literals = ",".join(sql_literal(v) for v in args)
            setup = ("BEGIN;CREATE TABLE probe(f1 int);" + sql +
                     f";CREATE TRIGGER tg BEFORE INSERT ON probe FOR EACH ROW EXECUTE FUNCTION {name}({literals});")
            output, diagnostics = trigger_output(pg, setup + TRIGGER_BINDING +
                "INSERT INTO probe VALUES(1) RETURNING coalesce(f1::text,'NULL');ROLLBACK", state)
            assert output[1:] == value, (sql, state, output, diagnostics)
            if name == "trigger_notice" and state is None:
                assert ("args note " + ("24" if len(args) > 1 else "<NULL>")) in diagnostics, diagnostics
            binding = json.loads(output[0])
            assert binding["nargs"] == len(args) and bytes(binding["bytes"]) == b"".join(
                v.encode("utf-8") + b"\0" for v in args)
            yield sql, index, state, {**binding, "arguments": args}


def bound_trigger_controls(pg, path):
    context = dict(tables=[dict(name="probe", schema="public", exposeUnqualified=True,
                  columns=[dict(name="f1", type="int", nullable=True)])],
                  triggerInvocation=dict(schema="public", table="probe", operation="insert",
                                         timing="before", rowLevel=True))
    count = 0
    for sql, index, state, binding in bound_trigger_cases(pg):
        path.write_text(json.dumps(context))
        pending = report(path, sql, "unsupported", "plpgsql_assignment_cast")["staticContract"]
        assert pending["kind"] == "trigger-argument" and pending["index"] == index
        assert pending["conditions"] and pending["obligations"] and pending["stage"] == "trigger-firing"
        path.write_text(json.dumps({**context, "triggerBinding": binding}))
        outcome = report(path, sql, "invalid" if state else "valid", "postgresql."+state if state else None)
        assert outcome["controlRule"] == "trigger-argument-input" and outcome["triggerInvocationChecked"]
        assert outcome["argumentIndex"] == index and outcome["triggerOid"] == binding["triggerOid"]
        assert outcome["argumentMissing"] == (len(binding["arguments"]) <= index)
        creation = outcome["creationAssurance"]
        assert creation["status"] == "unsupported" and creation["diagnostic"]["code"] == "plpgsql.creation_catalog"
        for mode in ["contract", "checked"]:
            replay = invoke(["--assurance", mode, "--schema", str(path)], stdin=sql)
            checked = json.loads(replay.stdout)
            assert checked["status"] == (("invalid" if state else "valid") if mode == "contract"
                                          else ("rejected" if state else "checked"))
            assert checked["argumentIndex"] == index
        if count < 2:
            for key, wrong in [("typeBits", 19), ("table", "other"), ("functionName", "other"),
                               ("relationOid", 0), ("nargs", 0), ("enabled", "D"),
                               ("bytes", [1, 2]), ("arguments", ["note", "bad"])]:
                path.write_text(json.dumps({**context, "triggerBinding": {**binding, key: wrong}}))
                deferred = report(path, sql, "unsupported", "plpgsql_assignment_cast")
                assert "controlRule" not in deferred
        count += 1
    return count


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin", required=True)
    with connection(ap.parse_args()) as pg, tempfile.TemporaryDirectory() as folder:
        version=int(native(pg,"SHOW server_version_num"))
        assert version//10000==16
        path=Path(folder)/"schema.json"
        tables=[{"schema":"public","name":"samples","exposeUnqualified":True,"columns":[
                {"name":"id","type":"int","nullable":False},{"name":"v","type":"int","nullable":True}]},
                {"schema":"public","name":"audit","exposeUnqualified":True,"columns":[
                {"name":"note","type":"text","nullable":True}]}]
        def site(op,timing="before",row=True,**extra):
            return {"schema":"public","table":"samples","operation":op,"timing":timing,"rowLevel":row,**extra}
        def metadata(ctx=None):
            path.write_text(json.dumps({"tables":tables,**({"triggerInvocation":ctx} if ctx else {})}))
        native(pg,"CREATE TABLE samples(id int NOT NULL,v int);CREATE TABLE audit(note text); INSERT INTO samples VALUES(1,10)")
        modify="BEGIN ASSERT TG_OP='INSERT' AND TG_WHEN='BEFORE' AND TG_LEVEL='ROW'; NEW.v:=NEW.id+1; RETURN NEW; END"
        cases=[
            (modify,site("insert"),"BEFORE INSERT ON samples FOR EACH ROW","INSERT INTO samples VALUES(5,0) RETURNING v","6"),
            ("BEGIN RETURN NULL; END",site("insert"),"BEFORE INSERT ON samples FOR EACH ROW",
             "INSERT INTO samples VALUES(6,1); SELECT count(*) FROM samples","1"),
            ("BEGIN NEW.v:=OLD.v+NEW.id; RETURN NEW; END",site("update"),"BEFORE UPDATE ON samples FOR EACH ROW",
             "UPDATE samples SET v=0 RETURNING v","11"),
            ("BEGIN RAISE NOTICE '% %',pg_catalog.to_jsonb(NEW),row_to_json(OLD)::text; RETURN NEW; END",
             site("update"),"BEFORE UPDATE ON samples FOR EACH ROW","UPDATE samples SET v=22 RETURNING v","22"),
            ("BEGIN INSERT INTO audit VALUES(TG_OP); RETURN OLD; END",site("delete"),"BEFORE DELETE ON samples FOR EACH ROW",
             "DELETE FROM samples RETURNING v;SELECT note FROM audit","10\nDELETE"),
            ("BEGIN ASSERT OLD.id IS NULL; NEW.v:=99; RETURN NEW; END",site("insert","after"),
             "AFTER INSERT ON samples FOR EACH ROW","INSERT INTO samples VALUES(2,3); SELECT v FROM samples WHERE id=2","3"),
            ("DECLARE n int; BEGIN SELECT v INTO n FROM new_rows; INSERT INTO audit VALUES(n::text); RETURN NULL; END",
             site("insert","after",False,newTable="new_rows"),
             "AFTER INSERT ON samples REFERENCING NEW TABLE AS new_rows FOR EACH STATEMENT",
             "INSERT INTO samples VALUES(2,62); SELECT note FROM audit","62"),
            ("DECLARE n int; old_v int; BEGIN SELECT v INTO n FROM new_rows; SELECT v INTO old_v FROM old_rows;"
             "INSERT INTO audit VALUES((n-old_v)::text); RETURN NULL; END",site("update","after",False,oldTable="old_rows",newTable="new_rows"),
             "AFTER UPDATE ON samples REFERENCING OLD TABLE AS old_rows NEW TABLE AS new_rows FOR EACH STATEMENT",
             "UPDATE samples SET v=19; SELECT note FROM audit","9"),
            ("BEGIN ASSERT TG_NARGS=1 AND TG_ARGV[0]='first'; RETURN NEW; END",site("insert"),"BEFORE INSERT ON samples FOR EACH ROW",
             "INSERT INTO samples VALUES(9,77) RETURNING id","9"),
            ("BEGIN ASSERT TG_OP='TRUNCATE' AND TG_LEVEL='STATEMENT'; RETURN NULL; END",site("truncate","after",False),
             "AFTER TRUNCATE ON samples FOR EACH STATEMENT","TRUNCATE samples; SELECT count(*) FROM samples","0"),
        ]
        for body,ctx,registration,call,result in cases:
            sql=definition(body);metadata(ctx)
            for spelling in (sql,canonical(sql)):
                assert report(path,spelling)["triggerInvocationChecked"]
                ddl="CREATE TRIGGER tg "+registration+" EXECUTE FUNCTION f('first')"
                assert native(pg,"BEGIN;"+spelling+";"+ddl+";"+call+";ROLLBACK")==result,(sql,result)
        metadata()
        for sql in [definition("BEGIN RETURN NULL; END"),definition("BEGIN RETURN OLD; END"),definition("BEGIN RETURN NEW; END")]:
            report(path,sql)
            native(pg,"BEGIN;"+sql+";SELECT f()","0A000")
        event=definition("BEGIN INSERT INTO audit VALUES(TG_EVENT || '/' || TG_TAG); END","event_trigger")
        for spelling in (event,canonical(event)):
            report(path,spelling)
            assert native(pg,"BEGIN;"+spelling+";CREATE EVENT TRIGGER et ON ddl_command_start EXECUTE FUNCTION f();"
                          "CREATE TABLE test_ddl(x int); SELECT note FROM audit;ROLLBACK")=="ddl_command_start/CREATE TABLE"
            native(pg,"BEGIN;"+spelling+";SELECT f()","0A000")
        for kind in ["trigger","event_trigger"]:
            bad=definition("BEGIN RETURN; END",kind,"x int")
            report(path,bad,"invalid","postgresql.42P13")
            native(pg,bad,"42P13")
        for body,kind,reason,state in [("BEGIN RETURN; END","trigger","plpgsql_return","42601"),
                                      ("BEGIN RETURN 1; END","event_trigger","plpgsql_return","42804")]:
            bad=definition(body,kind)
            report(path,bad,"invalid",reason)
            native(pg,bad,state)
        no_return=definition("BEGIN END")
        unbound = report(path,no_return,"invalid","postgresql.2F005")
        assert unbound["triggerFallthrough"]["scope"] == "every-entry" and "triggerInvocationChecked" not in unbound
        metadata(site("insert"))
        for spelling in (no_return,canonical(no_return)):
            result=report(path,spelling,"invalid","postgresql.2F005")
            assert result["controlStage"]=="trigger-firing" and result["triggerInvocationChecked"]
            native(pg,"BEGIN;"+spelling+";CREATE TRIGGER tg BEFORE INSERT ON samples FOR EACH ROW EXECUTE FUNCTION f();ROLLBACK")
            native(pg,"BEGIN;"+spelling+";CREATE TRIGGER tg BEFORE INSERT ON samples FOR EACH ROW EXECUTE FUNCTION f();"
                   "INSERT INTO samples VALUES(3,3)","2F005")
        other=definition("BEGIN RAISE NOTICE '%',public.to_json(NEW); RETURN NEW; END")
        for spelling in (other,canonical(other)):
            report(path,spelling,"unsupported","plpgsql_expression")
            registry={"searchPath":["public"],"definitions":[]}
            path.write_text(json.dumps({"tables":tables,"triggerInvocation":site("insert"),"routineRegistry":registry}))
            unavailable=report(path,spelling,"invalid","postgresql.42883")
            assert unavailable["controlRule"]=="missing-public-row-call"
            metadata(site("insert"))
            native(pg,"BEGIN;"+spelling+";CREATE TRIGGER tg BEFORE INSERT ON samples FOR EACH ROW EXECUTE FUNCTION f();"
                   "INSERT INTO samples VALUES(3,3)","42883")
        missing=definition("BEGIN NEW.missing:=1; RETURN NEW; END")
        report(path,missing,"invalid","postgresql.42703")
        native(pg,"BEGIN;"+missing+";CREATE TRIGGER tg BEFORE INSERT ON samples FOR EACH ROW EXECUTE FUNCTION f();"
               "INSERT INTO samples VALUES(3,3)","42703")
        metadata(site("insert",row=False,newTable="new_rows"))
        before=definition("BEGIN RETURN NULL; END")
        for spelling in (before,canonical(before)):
            result=report(path,spelling,"invalid","postgresql.42P17")
            assert result["controlStage"]=="trigger-registration" and "triggerInvocationChecked" not in result
            native(pg,"BEGIN;"+spelling+";ROLLBACK")
            native(pg,"BEGIN;"+spelling+";CREATE TRIGGER tg BEFORE INSERT ON samples "
                   "REFERENCING NEW TABLE AS new_rows FOR EACH STATEMENT EXECUTE FUNCTION f()","42P17")
        inserts = vendored_firings(pg, path)
        updates = vendored_updates(pg, path)
        images = image_controls(pg, path)
        arguments = bound_trigger_controls(pg, path)
        print(f"Passed {len(cases)} authored and {inserts + updates} vendored original/canonical trigger firings "
              f"({inserts} INSERT and {updates} UPDATE), {images} image and {arguments} argument cases, event trigger DDL-tag observation, "
              f"generic record returns, direct-call errors, signature, field and missing-return controls on PostgreSQL {version}.")


if __name__=="__main__":
    main()
