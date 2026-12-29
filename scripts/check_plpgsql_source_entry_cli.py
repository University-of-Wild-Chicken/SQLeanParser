#!/usr/bin/env python3
"""Check independent PL/pgSQL first-use facts and event firing requirements."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native
from check_vendored_postgresql_cli import source_spans, vendored_sources


# Pin the reviewed source bytes before sending any PL/pgSQL to a backend.
PINS = {
    ("object_address", 67): "6ad2835d1f53bb54def54aa6372e78339d10c9973866ab30817c6d4caf49e826",
    ("object_address", 89): "8b00cc5a4acf702c303abd6ccd83bd624a6fbf7941eaf0d76a373bfee31b75b1",
    ("test_ddl_deparse", 3): "6b3a24870658121b42edeca02afef9c36cd3dee1f6ff19d6a2a2210658e54d60",
    ("event_trigger", 241): "7cacf6233780855be0a2088f335ad9d93eda21c0f62b5b6cb6478c3e413ddb94",
    ("arrays", 454): "b8e38d7dbdba413825f935dffc101108f881c876546df0a42313efdcc50d09a6",
    ("create_index", 511): "b79633d616f3495f159be60bc33aa2386206c07233b47aa4b456d35fc58fb7bb",
    ("event_trigger", 289): "9f510e0b5143954e2ae01e77a10a1b9c3538133c5588f40a881e41de39139e64",
    ("event_trigger", 308): "9cbb3dc21a40f7dac6cafd96c464feb7bf5e0bcfc6a922a8f2389eff4a398170",
    ("event_trigger", 354): "ffd665be0b6f4e7de7d1c7cf537f8aaabcbc677804621dd27cf2ed51905d1d3a",
    ("event_trigger", 421): "86b18e74a3c12095391da2f52d23f6edc8fcc02ce5dc2d1410bd8a6bb06d44ef",
    ("plpgsql", 3640): "97d34bc9422568efe6fe422dd5a867ffc39799cb0d8f5700b79cb5d0349a58ec",
    ("plpgsql", 3820): "69e669cbc987ec9cdb9b9e92d463514708d53efde71b5b25d60b942a2ed2d81e",
    ("plpgsql", 4270): "64f3979bbb1d3fb5586117eb6a7a868c24afad117ff8932b4764978402304c8f",
}


def programs():
    sources = {}
    for upstream, path, _ in vendored_sources():
        if not upstream.startswith("src/test/"):
            continue
        name = Path(upstream).stem
        if not any(stem == name for stem, _ in PINS):
            continue
        text = path.read_text()
        for kind, start, end in source_spans(text):
            if kind != "sql":
                continue
            line = text.count("\n", 0, start) + 1
            if (name, line) in PINS:
                sql = text[start:end]
                assert hashlib.sha256(sql.encode()).hexdigest() == PINS[name, line]
                assert line not in sources
                sources[line] = sql
    assert len(sources) == len(PINS)
    return sources


def verify(path, sql, status, reason=None, **facts):
    """Compare both assurance tiers and the public typed body envelope."""
    from check_plpgsql_creation_actions_cli import check_registration

    path.write_text(json.dumps({"tables": [], **facts}))
    args = ["--schema", str(path)]
    expected = {"valid": "checked", "invalid": "rejected", "unsupported": "unsupported"}
    for tier, want in (("contract", status), ("checked", expected[status])):
        run = invoke(["--assurance", tier, *args], stdin=sql)
        result = json.loads(run.stdout)
        assert run.returncode == EXIT_CODES[result["status"]], result
        pending = result
        if "bodyContext" in result:
            from plpgsql_body_context import stock_obligation
            assert not facts
            site = "event" if result["staticContract"]["kind"].startswith("event-") else "call"
            pending = stock_obligation(sql, result, site)
        assert pending["status"] == want, (sql, facts, tier, result)
        if reason is not None:
            assert pending["diagnostic"]["code"] == reason, result
        if sql.lstrip().lower().startswith("create"):
            assert result["stage"] == "plpgsql-body"
            creation = result.pop("creationAssurance")
            check_registration(EXE, path, sql, creation)
        if tier == "contract":
            body = result
            public = invoke(["--postgres-typed", *args], stdin=sql)
            record, = json.loads(public.stdout)["statements"]
            static = record["static"]
            if "routine" in record["ast"]:
                assert static == {**creation, "bodyAssurance": body}, (static, body)
            else:
                assert static.pop("inlineCompilation")["status"] == "valid"
                assert static == body, (static, body)
        else:
            for key in ("resultSource", "returnedBoolean", "returnedInteger", "requiredElements",
                        "noticeExecutions", "addressHandling", "firstFailure", "eventTriggerBinding", "actualEvent", "staticContract"):
                assert result.get(key) == body.get(key), (tier, result, body)
    return body


def execute(pg, sql, state=None, output="", notice=None, count=None):
    run = subprocess.run([*pg, "-XAtq", "-v", "ON_ERROR_STOP=1", "-v", "VERBOSITY=verbose"],
                         input=f"BEGIN; SET LOCAL client_min_messages = notice; {sql}; ROLLBACK;",
                         text=True, capture_output=True, timeout=30)
    if state:
        assert run.returncode and f"ERROR:  {state}:" in run.stderr, (sql, run)
    else:
        assert run.returncode == 0 and run.stdout.strip() == output, (sql, run)
        if notice is not None:
            assert notice in run.stderr and (count is None or run.stderr.count(notice) == count), (sql, run.stderr)


def reviewed_calls(pg, path, src):
    assert native(pg, """SELECT castcontext,castmethod FROM pg_cast
        WHERE castsource = 'oid'::regtype AND casttarget = 'regprocedure'::regtype""") == "i|b"
    assert native(pg, """SELECT oid,pronargs,prorettype,proretset,provolatile FROM pg_proc
        WHERE oid = 'pg_catalog.txid_current()'::regprocedure""") == "2943|0|20|f|s"
    assert native(pg, """SELECT array_dims('[-2147483648:-2147483647]={1,2}'::int[])""") == "[-2147483648:-2147483647]"
    for sql in (src[454], canonical(src[454])):
        result = verify(path, sql, "invalid", "postgresql.54000")
        assert result["requiredElements"] == 4294967296
        execute(pg, sql, "54000")
    for volatility, value in (("IMMUTABLE", "true"), ("STABLE", "false")):
        body = src[511].replace("IMMUTABLE", volatility).replace("RETURN true", f"RETURN {value}")
        for sql in (body, canonical(body)):
            result = verify(path, sql, "valid")
            assert result["readOnlySpiFunctionOid"] == 2943 and result["returnedBoolean"] == (value == "true")
            assert result["functionVolatility"] == volatility.lower()
            execute(pg, sql + "; SELECT predicate_stable()", output=value[0])
    for sql in (src[4270], canonical(src[4270])):
        result = verify(path, sql, "valid")
        assert result["resultSource"] == "PG_ROUTINE_OID" and result["resultTypeOid"] == 2202
        execute(pg, sql +
                "; SELECT current_function('x')='current_function(text)'::regprocedure,"
                " current_function(NULL)::oid='current_function(text)'::regprocedure::oid,"
                " pg_typeof(current_function(NULL))::oid", output="t|t|2202")
    for condition, value in (("OTHERS", 1), ("SQLSTATE '22004'", 7), ("division_by_zero", None)):
        body = src[3640].replace("OTHERS", condition).replace("SELECT 1", f"SELECT {value or 1}")
        for sql in (body, canonical(body)):
            call = sql + "; SELECT nonsimple_expr_test()"
            if value is None:
                verify(path, sql, "invalid", "postgresql.22004")
                execute(pg, call, "22004")
            else:
                result = verify(path, sql, "valid")
                assert result["caughtSqlstate"] == "22004" and result["returnedInteger"] == value
                execute(pg, call, output=str(value))
    for bounds, count in (("1..10", 10), ("3..6", 4)):
        body = src[3820].replace("1..10", bounds)
        for sql in (body, canonical(body)):
            result = verify(path, sql, "valid")
            assert result["caughtSqlstate"] == "22012" and result["noticeExecutions"] == count
            execute(pg, sql, notice="caught division by zero", count=count)
    for sql in (src[511].replace("txid_current()", "txid_current_if_assigned()"),
                src[4270].replace("pg_routine_oid", "row_count"),
                src[3820].replace("division_by_zero", "unique_violation"),
                src[3640].replace("SELECT 1::integer", "SELECT NULL::integer")):
        verify(path, sql, "unsupported")
    small = src[454].replace("[-2147483648:-2147483647]", "[1:2]").replace("[2147483647]", "[2]")
    assert "requiredElements" not in verify(path, small, "valid")
    execute(pg, small)


EVENTS = {
    289: ("sql_drop", "event_trigger_report_dropped", [3566], "NORMAL: orig=t"),
    308: ("ddl_command_end", "event_trigger_report_end", [4568], "END: command_tag=CREATE TABLE"),
    354: ("sql_drop", "event_trigger_report_dropped", [3566], "DROP: orig=t"),
    421: ("table_rewrite", "test_evtrig_no_rewrite", [4566, 4567], "being rewritten (reason = 4)"),
}
ACTIONS = {"sql_drop": "DROP TABLE a", "ddl_command_end": "CREATE TABLE b(i integer)",
           "table_rewrite": "ALTER TABLE a ALTER COLUMN i TYPE bigint"}


def reviewed_events(pg, path, src):
    # The descriptor includes the unformattable pg_ddl_command output.
    pg_rows = json.loads(native(pg, """SELECT json_agg(json_build_object(
        'name', proname, 'oid', p.oid::int, 'resultOid', prorettype::int, 'returnsSet', proretset,
        'outputs', coalesce((SELECT json_agg(json_build_array(k, t::int) ORDER BY pos)
            FROM unnest(proargnames,proallargtypes) WITH ORDINALITY u(k,t,pos)), '[]'::json)) ORDER BY p.oid)
        FROM pg_proc p WHERE p.oid IN (3566,4566,4567,4568) AND pronamespace='pg_catalog'::regnamespace
        AND pronargs=0 AND pg_function_is_visible(p.oid) AND has_function_privilege(p.oid,'EXECUTE')"""))
    assert len(pg_rows) == 4
    for line, (event, function, oids, notice) in EVENTS.items():
        source = src[line]
        binding = {"event": event, "topLevel": True, "visibleFunctionOids": oids, "executable": True}
        for sql in (source, canonical(source)):
            unbound = verify(path, sql, "unsupported")["staticContract"]
            assert unbound["eventTriggerInvocation"] == binding and unbound["kind"] == "event-trigger"
            assert unbound["functions"] == [f for f in pg_rows if f["oid"] in oids], unbound
            bound = verify(path, sql, "valid", eventTriggerInvocation=binding)
            assert bound["eventTriggerBinding"] == unbound
            for actual, action in ACTIONS.items():
                statement = (f"CREATE TABLE a(i int); {sql}; CREATE EVENT TRIGGER et ON {actual}"
                             f" EXECUTE FUNCTION {function}(); {action}")
                if actual == event:
                    execute(pg, statement, notice=notice)
                    continue
                changed = {**binding, "event": actual}
                if line == 308:
                    # The command SRF can observe an active collector outside ddl_command_end.
                    verify(path, sql, "unsupported", eventTriggerInvocation=changed)
                    execute(pg, statement)
                else:
                    result = verify(path, sql, "invalid", "postgresql.39P03", eventTriggerInvocation=changed)
                    assert result["actualEvent"] == actual
                    execute(pg, statement, "39P03")
        for mismatch in ({"topLevel": False}, {"executable": False}, {"visibleFunctionOids": [1]}):
            unproved = verify(path, source, "unsupported", eventTriggerInvocation={**binding, **mismatch})
            assert "eventTriggerBinding" not in unproved
    for replacement in ("r.command", "r.no_such_field"):
        other = src[308].replace("r.command_tag", replacement)
        assert other != src[308] and "staticContract" not in verify(path, other, "unsupported")


def reviewed_lookups(pg, path, src):
    # No extra pg_proc entry, cast-as-type fallback or hidden target.
    assert native(pg, """SELECT has_schema_privilege('public','USAGE'),
        NOT EXISTS (SELECT 1 FROM pg_proc WHERE pronamespace='public'::regnamespace
                    AND proname='get_command_tag'),
        to_regtype('public.get_command_tag') IS NULL, to_regclass('dropped_objects') IS NULL,
        'pg_ddl_command'::regtype::oid, NOT EXISTS (SELECT 1 FROM pg_event_trigger)""") == "t|t|t|t|32|t"
    # Observe the stream on a surrogate before inspecting the source helpers.
    inspect_ddl = """CREATE FUNCTION probe() RETURNS event_trigger LANGUAGE plpgsql AS $$
        DECLARE r record; BEGIN
        FOR r IN SELECT * FROM pg_event_trigger_ddl_commands() LOOP
          RAISE NOTICE 'first=% kind=% type=%',r.command_tag,r.object_type,pg_typeof(r.command);
          EXIT;
        END LOOP; END $$"""
    inspect_drop = """CREATE FUNCTION probe() RETURNS event_trigger LANGUAGE plpgsql AS $$
        DECLARE r record; BEGIN
        FOR r IN SELECT * FROM pg_event_trigger_dropped_objects() LOOP
          IF r.object_type <> 'type' THEN RAISE EXCEPTION 'unexpected object'; END IF;
          RAISE NOTICE 'kind=%',r.object_type;
        END LOOP; END $$"""
    for line, event, oid, name, setup, action, probe, notice, state, row, lookup in (
        (3, "ddl_command_end", 4568, "test_ddl_deparse", "", "CREATE TABLE ev(i integer)", inspect_ddl,
         "first=CREATE TABLE kind=table type=pg_ddl_command", "42883",
         {"command_tag": "CREATE TABLE", "object_type": "table", "commandTypeOid": 32},
         {"schema": "public", "usage": True, "name": "get_command_tag", "procedures": [], "types": []}),
        (241, "sql_drop", 3566, "test_evtrig_dropped_objects", "CREATE TYPE ev AS ENUM ('v');",
         "DROP TYPE ev", inspect_drop, "kind=type", "42P01", {"object_type": "type"},
         {"name": "dropped_objects", "visibleRelations": []}),
    ):
        site = f"CREATE EVENT TRIGGER et ON {event} EXECUTE FUNCTION "
        execute(pg, f"{setup} {probe}; {site}probe(); {action}", notice=notice)
        facts = {"event": event, "topLevel": True, "visibleFunctionOids": [oid], "executable": True,
                 "firstRow": row, "lookup": {**lookup, "complete": True}}
        for sql in (src[line], canonical(src[line])):
            unbound = verify(path, sql, "unsupported")["staticContract"]
            assert unbound["kind"] == "event-lookup" and unbound["eventTriggerInvocation"] == facts
            result = verify(path, sql, "invalid", "postgresql." + state, eventTriggerInvocation=facts)
            assert result["eventTriggerBinding"] == unbound
            execute(pg, f"{setup} {sql}; {site}{name}(); {action}", state)
        for delta in ({"firstRow": {}}, {"lookup": {**lookup, "complete": False}},
                      {"lookup": {**lookup, "complete": True, "name": "another"}}):
            assert "eventTriggerBinding" not in verify(
                path, src[line], "unsupported", eventTriggerInvocation={**facts, **delta})


def reviewed_addresses(pg, path, src):
    assert native(pg, """SELECT oid, proargtypes, prorettype, proretset, proallargtypes
        FROM pg_proc WHERE oid = 'pg_catalog.pg_get_object_address(text,text[],text[])'::regprocedure"""
                  ) == "3954|25 1009 1009|2249|f|{25,1009,1009,26,26,23}"
    for line, count, handling in ((67, 6, "22023"), (89, 204, "ordinary-errors")):
        for sql in (src[line], canonical(src[line])):
            result = verify(path, sql, "valid")
            assert result["addressCallCount"] == count and result["addressHandling"] == handling
            assert result["addressFunctionOid"] == 3954
            # This cluster happens to lack every name in the nested loop.
            # The static contract permits ordinary successful lookups too.
            execute(pg, sql, notice="WARNING:  01000: error for", count=count)
    bad_label = src[67].replace("invalid_parameter_value", "unique_violation")
    bad_array = src[89].replace("'{eins}'", "'oops'")
    for source, state, site in ((bad_label, "22023", "object-type-label"), (bad_array, "22P02", "array-loop-target")):
        for sql in (source, canonical(source)):
            assert verify(path, sql, "invalid", "postgresql." + state)["firstFailure"] == site
            execute(pg, sql, state)
    # This change moves the conversion failure beyond an earlier lookup.
    verify(path, src[89].replace("'{addr_nsp, zwei}'", "'oops'"), "unsupported")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    sources = programs()
    with connection(args) as pg, tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        assert native(pg, "SHOW server_version_num") == "160015"
        reviewed_calls(pg, path, sources)
        reviewed_addresses(pg, path, sources)
        reviewed_events(pg, path, sources)
        reviewed_lookups(pg, path, sources)
    print("PostgreSQL 16.15 matched seven closed entries, six event contracts, alternative firings and guarded variants")


if __name__ == "__main__":
    main()
