#!/usr/bin/env python3
"""Fire statement-level TRUNCATE loggers in an isolated PostgreSQL 16.15 cluster."""
import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_plpgsql_trigger_bodies_cli import TRIGGER_BINDING, trigger_output
from check_plpgsql_trigger_transfer_cli import catalog_columns, catalog_row
from check_postgresql_cli import connection, sql_literal
from check_procedure_call_cli import canonical, native
from check_vendored_postgresql_cli import source_spans, vendored_sources

TARGET = "trunc_trigger_log"
PINS = ("95ca4efef39086cc88acec718262558644b1aa54c8a6d9526f1d34c2547bcb00",
        "1e448f01ab648c792a1143e86a5acc2069516b9e52b751c09ae4c78433cfdf01")


def source():
    paths = {source: path for source, path, _ in vendored_sources()}
    text = paths["src/test/regress/sql/truncate.sql"].read_text()
    raw, = (text[a:b] for kind, a, b in source_spans(text)
            if kind == "sql" and text.count("\n", 0, a) + 1 == 136)
    assert hashlib.sha256(raw.encode()).hexdigest() == PINS[0]
    return raw


LOG = """
SELECT jsonb_build_object('name',relname,'schema','public','oid',oid::bigint,
  'columns',(SELECT json_agg(json_build_object('name',attname,'type',format_type(atttypid,atttypmod),
    'nullable',NOT attnotnull) ORDER BY attnum) FROM pg_attribute
    WHERE attrelid=c.oid AND attnum>0 AND NOT attisdropped AND attgenerated='' AND attidentity=''),
  'rows',(SELECT coalesce(json_agg(ARRAY[tgop,tglevel,tgwhen,tgargv,tgtable::text,rowcount::text]
    ORDER BY ctid),'[]') FROM trunc_trigger_log))
FROM pg_class c WHERE oid='public.trunc_trigger_log'::regclass;
"""

TRIALS = [
    ("before", "trunc_trigger_test", ["before trigger truncate"], "name", True),
    ("after", "trunc_trigger_test", ["after trigger truncate"], "name", True),
    ("before", "a quoted table", [], "text", True),
    ("after", "select", ["text ’", "second"], "text", False),
    ("before", "empty", ["one"], "name", False),
    ("before", "probe", ["missing"], None, True),
    ("after", "probe", [], None, False),
]


def observe(pg, sql, timing, name, arguments, kind, filled):
    assert hashlib.sha256(sql.encode()).hexdigest() in PINS
    rel = f'"{name}"'
    before = TRIGGER_BINDING.replace("public.probe", "public." + rel)
    setup = f"""BEGIN; SET LOCAL search_path TO public; SET LOCAL statement_timeout='4s';
CREATE TABLE {rel}(f1 int, f2 text, f3 text);
{sql.rstrip(';')};
"""
    if kind:
        setup += f"""CREATE TABLE trunc_trigger_log
  (tgop text,tglevel text,tgwhen text,tgargv text,tgtable {kind},rowcount bigint);
INSERT INTO trunc_trigger_log VALUES ('old','statement','before',NULL,'previous',-1);
"""
    if filled:
        setup += f"INSERT INTO {rel} VALUES (1,'foo','bar'), (2,NULL,'baz'), (1,'foo','bar');"
    args = ",".join(map(sql_literal, arguments))
    setup += f"""CREATE TRIGGER tg {timing} TRUNCATE ON {rel} FOR EACH STATEMENT
EXECUTE FUNCTION trunctrigger({args});
{before}
{catalog_row(rel)}
SELECT coalesce(json_agg(json_build_array(f1,f2,f3) ORDER BY ctid),'[]') FROM {rel};
SELECT 'select count(*) from ' || quote_ident({sql_literal(name)});
{LOG if kind else ''}
TRUNCATE {rel};
SELECT count(*) FROM {rel};
{LOG if kind else ''}
ROLLBACK;
"""
    state = "00000" if kind else "42P01"
    output, diag = trigger_output(pg, setup, None if kind else state)
    trigger = json.loads(output.pop(0))
    trigger["arguments"] = arguments
    assert trigger["typeBits"] == (34 if timing == "before" else 32)
    assert bytes(trigger["bytes"]) == b"".join(x.encode() + b"\0" for x in arguments)
    cols = catalog_columns(output.pop(0), [("f1", "int"), ("f2", "text"), ("f3", "text")])
    rows = json.loads(output.pop(0))
    command = output.pop(0)
    assert len(rows) == (3 if filled else 0)
    count = len(rows) if timing == "before" else 0
    if kind:
        prior = json.loads(output.pop(0))
        assert output.pop(0) == "0"
        observed = json.loads(output.pop(0))["rows"]
        logged = ["TRUNCATE", "STATEMENT", timing.upper(), arguments[0] if arguments else None,
                  name, str(count)]
        assert observed == prior["rows"] + [logged]
    else:
        assert f'relation "{TARGET}" does not exist' in diag and "at SQL statement" in diag
        prior = observed = None
    assert not output
    schema = dict(tables=[dict(name=name, schema="public", exposeUnqualified=True, columns=cols)],
                  triggerInvocation=dict(schema="public", table=name, timing=timing,
                                         operation="truncate", rowLevel=False),
                  triggerBinding=trigger, triggerDepth=1,
                  triggerTruncate=dict(beforeRows=rows, name=TARGET, complete=True, log=prior))
    return schema, dict(stage="trigger-firing", triggerOid=trigger["triggerOid"],
                        descriptorStatus="unsupported", descriptorDiagnostic="plpgsql_dynamic_sql",
                        sql=command, count=count, target=TARGET, sqlstate=state, outputRows=observed)


def guards(good):
    for key, field, value in [
        ("triggerBinding", "bytes", []), ("triggerBinding", "typeBits", 33),
        ("triggerBinding", "functionName", "unrelated"), ("triggerBinding", "enabled", "D"),
        ("triggerTruncate", "name", "unrelated"), ("triggerTruncate", "complete", False),
        ("triggerTruncate", "beforeRows", [[1, "wrong width"]]),
        ("triggerTruncate", "beforeRows", [[2147483648, "x", "y"]]),
    ]:
        bad = deepcopy(good)
        bad[key][field] = value
        yield bad
    for field, value in [("schema", "other"), ("rows", [[]]), ("oid", good["triggerBinding"]["relationOid"])]:
        bad = deepcopy(good)
        bad["triggerTruncate"]["log"][field] = value
        yield bad
    bad = deepcopy(good)
    bad["triggerTruncate"]["log"]["columns"][5]["type"] = "integer"
    yield bad
    yield {**good, "triggerDepth": 2}
    yield {**good, "triggerImages": {}}


def verify(path, sql, schema, kind, expected=None):
    from check_plpgsql_creation_actions_cli import check_registration

    path.write_text(json.dumps(schema))
    flags = ["--schema", str(path)]
    for tier, good, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
        proc = invoke(["--assurance", tier, *flags], stdin=sql)
        model = json.loads(proc.stdout)
        assert proc.returncode == EXIT_CODES[model["status"]]
        install = model.pop("creationAssurance")
        check_registration(EXE, schema, sql, install)
        assert model["stage"] == "plpgsql-body"
        if kind == "firing":
            ok = expected["sqlstate"] == "00000"
            assert model["status"] == (good if ok else bad), model
            assert model["triggerInvocationChecked"] and model["externalConditions"]
            assert model["truncateLog"] == expected, (model, expected)
            if not ok:
                assert model["diagnostic"]["code"] == "postgresql.42P01"
        else:
            from plpgsql_body_context import stock_obligation
            pending = stock_obligation(sql, model, "trigger") if kind == "open" else model
            assert pending["status"] == "unsupported" and "truncateLog" not in model, model
            code = "plpgsql_truncate_log" if kind == "guard" else "plpgsql_dynamic_sql"
            assert pending["diagnostic"]["code"] == code, model
            if kind == "open":
                contract = model["staticContract"]
                assert (contract["kind"], contract["stage"], contract["target"],
                        contract["argumentIndex"]) == ("truncate-log", "trigger-firing", TARGET, 0)
                assert contract["conditions"] and contract["obligations"]
            else:
                assert "staticContract" not in model
        if tier == "contract":
            body, registration = model, install
    typed = invoke(["--postgres-typed", *flags], stdin=sql)
    assert typed.returncode == 0
    statement, = json.loads(typed.stdout)["statements"]
    assert statement["static"] == {**registration, "bodyAssurance": body}


def exercise(pg, path):
    assert native(pg, "SHOW server_version_num") == "160015"
    assert native(pg, "SHOW quote_all_identifiers") == "off"
    raw = source()
    printed = canonical(raw)
    assert hashlib.sha256(printed.encode()).hexdigest() == PINS[1]
    calls = controls = 0
    for sql in (raw, printed):
        verify(path, sql, {"tables": []}, "open")
        controls += 1
        for trial in TRIALS:
            schema, report = observe(pg, sql, *trial)
            verify(path, sql, schema, "firing", report)
            calls += 1
            if trial == TRIALS[0]:
                good = schema
                for k in ("triggerBinding", "triggerDepth", "triggerTruncate"):
                    verify(path, sql, {a: b for a, b in schema.items() if a != k}, "descriptor")
                    controls += 1
                for bad in guards(schema):
                    verify(path, sql, bad, "guard")
                    controls += 1
    for mutation in (raw.replace("count(*)", "sum(f1)"), raw.replace("TG_WHEN", "TG_OP")):
        assert mutation != raw
        for sql in (mutation, canonical(mutation)):
            verify(path, sql, good, "descriptor")
            controls += 1
    assert calls == 14
    return calls, controls


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as directory:
        calls, controls = exercise(pg, Path(directory) / "schema.json")
    print(f"Checked one statement-level logger with {calls} native outcomes and {controls} controls.")


if __name__ == "__main__":
    main()
