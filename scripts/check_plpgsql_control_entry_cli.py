#!/usr/bin/env python3
"""Check PL/pgSQL entry conditions independently of routine registration.

Only the reviewed helpers below run in the private PostgreSQL 16.15 cluster.
Unassigned and rebound cursors, empty streams, and missing call targets
exercise distinct conditions in the typed AST and both assurance tiers.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_definitions_cli import typed as explicit
from check_initial_pl_entry_flow_cli import CASES as FLOWS
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_plpgsql_query_cli import function
from check_plpgsql_trigger_bodies_cli import definition
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_procedure_call_cli import native

REVIEWED = "59442f413cff42211fb9b98b962c0913cb21f52cdb0ea9fae9fb1a3c0ccd5708"

TABLES = [{"schema": "public", "name": t, "exposeUnqualified": True,
           "columns": [{"name": c, "type": "int", "nullable": c != "id"} for c in cols]}
          for t, cols in [("samples", ["id", "reading"]), ("forc_test", ["i", "j"]), ("other", ["i"])]]
SITE = {"schema": "public", "table": "samples", "operation": "insert", "timing": "before", "rowLevel": True}
TRIGGER = {"triggerInvocation": SITE}
TRANSITION = {"triggerInvocation": {**SITE, "rowLevel": False, "newTable": "new_rows"}}
EMPTY_REGISTRY = {"routineRegistry": {"searchPath": ["public"], "definitions": []}}
NO_PORTALS = {"plpgsqlOpenPortals": []}
PUBLIC = "CREATE FUNCTION public.to_json(public.samples) RETURNS int LANGUAGE SQL AS 'SELECT 1'"
REBOUND = "DO $$DECLARE c refcursor; v int; BEGIN OPEN c FOR SELECT 1; c := 'missing'; FETCH c INTO v; END$$"
ROW_CALL = definition("BEGIN RAISE NOTICE '%',public.to_json(NEW); RETURN NEW; END")
BEFORE = "CREATE TRIGGER tg BEFORE INSERT ON samples FOR EACH ROW EXECUTE FUNCTION f()"
FIRE = "INSERT INTO samples VALUES(3,3) RETURNING id"
INVALID = ("CREATE TRIGGER tg BEFORE INSERT ON samples REFERENCING NEW TABLE AS new_rows "
           "FOR EACH STATEMENT EXECUTE FUNCTION f()")
DML = ["DELETE FROM public.forc_test WHERE CURRENT OF c;", "UPDATE public.forc_test SET j=7 WHERE CURRENT OF c;"]


def scalar(block):
    return function("", "integer", block)


def bound(body, predicate="false"):
    return scalar("DECLARE n int := 1; c SCROLL CURSOR FOR SELECT id FROM samples WHERE " + predicate +
                  "; v int; a int := 0; nn int NOT NULL := 0; BEGIN " + body + " END")


def inline(command):
    return "DO $$DECLARE c refcursor; v int; w int; BEGIN " + command + " END$$"


def positioned(write):
    return inline("OPEN c FOR SELECT * FROM other;FETCH c INTO v;" + write)


def arguments(actual):
    return scalar("DECLARE x int := 9; c CURSOR(x int,y int) FOR SELECT c.x*10+c.y; v int; "
                  "BEGIN OPEN c(" + actual + "); FETCH c INTO v; RETURN v; END")


def labels(inner):
    return scalar("<<b>> DECLARE x int:=4; BEGIN <<b>> DECLARE " + inner +
                  " BEGIN RETURN b.x; END; END")


def cases():
    # Input, supplied metadata, SQLSTATE, derivation, expected returned int.
    return [
        (bound("OPEN c; FETCH c INTO nn; RETURN nn;"), {}, "22004", "empty-cursor-fetch", None),
        (bound("FOR r IN c LOOP RETURN r.id; END LOOP;"), {}, "2F005", "empty-cursor-loop", None),
        (bound("OPEN c; FETCH c INTO nn; RETURN nn;", "1=2"), {}, "22004", "empty-cursor-fetch", None),
        (arguments("'bad',1"), {}, "22P02", "cursor-integer-input", None),
        (arguments("y:=1,x:='wrong'"), {}, "22P02", "cursor-integer-input", None),
        (scalar("DECLARE x int NOT NULL := 0; BEGIN FOR x IN SELECT id FROM samples WHERE false LOOP NULL; "
                "END LOOP; RETURN x; END"), {}, "22004", "empty-query-target", None),
        (scalar("DECLARE x int; BEGIN FOR x IN SELECT id FROM samples WHERE false LOOP RETURN x; END LOOP; END"),
         {}, "2F005", "empty-query-loop", None),
        (scalar("<<b>> DECLARE x int:=3; y int:=b.x+1; BEGIN <<inner_b>> DECLARE x int:=8; "
                "BEGIN b.x:=inner_b.x+y; EXIT b; END; RETURN 99; END b"), {}, "2F005", "exit-to-function-end", None),
        (labels("y int:=5;"), {}, "00000", "qualified-local", 4),
        (labels("x int:=8;"), {}, "00000", "qualified-local", 8),
        (labels("x int:=b.x+7;"), {}, "00000", "qualified-local", 11),
        (definition("BEGIN END"), TRIGGER, "2F005", "trigger-end", None),
        (definition("BEGIN RETURN NULL; END"), TRANSITION, "42P17", "before-transition-table", None),
        (ROW_CALL, {**TRIGGER, **EMPTY_REGISTRY}, "42883", "missing-public-row-call", None),
        *((positioned(cmd), {}, "24000", "disjoint-positioned-target", None) for cmd in DML),
        *((inline(cmd), {}, "42704", "null-positioned-parameter", None) for cmd in DML),
        (inline("FETCH c INTO v;"), {}, "22004", "null-refcursor-fetch", None),
        (REBOUND, NO_PORTALS, "34000", "absent-rebound-portal", None),
        *((src, {}, code, rule, None) for rule, _, _, code, src in FLOWS
          if rule in ("anonymous-return", "exit-loop", "implicit-exit", "assignment-input")),
    ]


def forms(binary):
    checked = []
    for sql, meta, state, rule, value in cases():
        source = typed(binary, sql)
        rendered = source["canonical"]
        printed = typed(binary, rendered)
        require(printed["ast"] == source["ast"] and printed["canonical"] == rendered, sql)
        checked.append((sql, rendered, meta, state, rule, value))
    return checked


def schema(path, metadata):
    path.write_text(json.dumps({"tables": TABLES, **metadata}))


def verify(binary, path, sql, state, rule, value):
    script = explicit(binary, sql, path)[0]
    if "bodyAssurance" in script:
        require(script["status"] == "unsupported" and script["stage"] == "plpgsql-creation", script)
    for r, good, bad in [(script.get("bodyAssurance", script), "valid", "invalid"),
                         (assurance(binary, sql, "contract", path), "valid", "invalid"),
                         (assurance(binary, sql, "checked", path), "checked", "rejected")]:
        require(r.get("controlRule") == rule and r["externalConditions"], (sql, r))
        if "bodyAssurance" in script:
            require(r["stage"] == "plpgsql-body", r)
            if "creationAssurance" in r:
                require(r["creationAssurance"]["status"] == "unsupported", r)
        else:
            require(r["controlStage"] == "inline-execution", r)
        if state == "00000":
            require(r["status"] == good and r["returnedInteger"] == value, r)
        else:
            require(r["status"] == bad and r["diagnostic"]["code"] == "postgresql." + state, (sql, r))
        if rule == "before-transition-table":
            require(r["controlStage"] == "trigger-registration" and "triggerInvocationChecked" not in r, r)
        if rule in ("trigger-end", "missing-public-row-call"):
            require(r["controlStage"] == "trigger-firing" and r["triggerInvocationChecked"], r)
        if rule == "absent-rebound-portal":
            require(r["absentPortal"] == "missing", r)


def absent_target(binary, sql):
    for item, expected in [(typed(binary, sql)["static"], "invalid"),
                           (assurance(binary, sql, "contract"), "invalid"),
                           (assurance(binary, sql, "checked"), "rejected")]:
        require(item["status"] == expected and item["diagnostic"]["code"] == "postgresql.42P01" and
                item.get("controlRule") == "missing-positioned-relation", (sql, item))


def observe(pg, sql, state, rule, value):
    if rule in ("disjoint-positioned-target", "null-positioned-parameter"):
        # The argument cannot denote a writable row on the requested table.
        # Neither an absent target row nor an empty source avoids this check.
        for left in ("", "INSERT INTO forc_test VALUES(1,2);"):
            for right in ("", "INSERT INTO other VALUES(7);"):
                native(pg, "BEGIN;" + left + right + sql, state)
        return
    if rule in ("null-refcursor-fetch", "absent-rebound-portal"):
        native(pg, "BEGIN;" + sql, state)
        if rule == "absent-rebound-portal":
            native(pg, "BEGIN;DECLARE missing CURSOR FOR SELECT 7;" + sql + ";ROLLBACK")
        return
    setup = "BEGIN;" + sql + ";"
    native(pg, setup + "ROLLBACK")
    if rule == "before-transition-table":
        native(pg, setup + INVALID, state)
    elif rule in ("trigger-end", "missing-public-row-call"):
        native(pg, setup + BEFORE + ";ROLLBACK")
        native(pg, setup + BEFORE + ";" + FIRE, state)
        if rule == "missing-public-row-call":
            require(native(pg, setup + PUBLIC + ";" + BEFORE + ";" + FIRE + ";ROLLBACK") == "3", sql)
    else:
        call = "SELECT needs_outer_return()" if rule == "anonymous-return" else "SELECT f()"
        if state == "00000":
            require(native(pg, setup + call + ";ROLLBACK") == str(value), sql)
        else:
            native(pg, setup + call, state)


def boundaries(binary, path):
    for src, meta, reason in [
        (REBOUND, {}, "plpgsql_portal_rebinding"),
        (REBOUND, {"plpgsqlOpenPortals": ["missing"]}, "plpgsql_portal_rebinding"),
        (REBOUND, {"plpgsqlOpenPortals": ["other", "other"]}, "plpgsql_portal_rebinding"),
        (ROW_CALL, TRIGGER, "plpgsql_expression"),
        (ROW_CALL, {**TRIGGER, "routineRegistry": {"searchPath": ["public"], "definitions": [PUBLIC]}},
         "plpgsql_expression"),
        (definition("BEGIN END"), {}, "postgresql.2F005"),
        (bound("OPEN c; FETCH c INTO nn; RETURN nn;", "true"), {}, "plpgsql_query_null"),
        (bound("FOR r IN c LOOP RETURN r.id; END LOOP;", "true"), {}, "routine_plpgsql_fallthrough"),
        (arguments("'1',2"), {}, None),
    ]:
        schema(path, meta)
        r = assurance(binary, src, "contract", path)
        expected = "valid" if reason is None else "unsupported"
        if reason == "postgresql.2F005":
            expected = "invalid"
            require(r["triggerFallthrough"]["scope"] == "every-entry" and "triggerInvocationChecked" not in r, r)
        require(r["status"] == expected and "controlRule" not in r, (src, meta, r))
        if reason:
            require(r["diagnostic"]["code"] == reason, (src, meta, r))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    pairs = forms(args.binary)
    require(len(pairs) == 24 and fingerprint(pairs) == REVIEWED, "unreviewed entry probes")
    with TemporaryDirectory() as folder, connection(args) as pg:
        path = Path(folder) / "schema.json"
        require(native(pg, "SHOW server_version_num") == "160015", "expected PostgreSQL 16.15")
        # An absent write target fails at planning. Installing the same
        # target exposes the later NULL parameter error in observe().
        for source, rendered, _, _, rule, _ in pairs:
            if rule == "null-positioned-parameter":
                for sql in (source, rendered):
                    absent_target(args.binary, sql)
                    native(pg, "BEGIN;" + sql, "42P01")
        native(pg, "CREATE TABLE samples(id int NOT NULL,reading int); INSERT INTO samples VALUES(1,10);"
               "CREATE TABLE forc_test(i int,j int); CREATE TABLE other(i int)")
        for source, rendered, metadata, state, rule, value in pairs:
            schema(path, metadata)
            for sql in (source, rendered):
                verify(args.binary, path, sql, state, rule, value)
                observe(pg, sql, state, rule, value)
        boundaries(args.binary, path)
    print(f"Verified {len(pairs)} source and canonical PL/pgSQL control-flow pairs on PostgreSQL 16.15")


if __name__ == "__main__":
    main()
