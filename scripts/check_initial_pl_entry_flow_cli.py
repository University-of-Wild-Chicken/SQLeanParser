#!/usr/bin/env python3
"""Separate PL/pgSQL registration, compilation and first use under pinned PostgreSQL 16.15 conditions."""
import argparse
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_pl_utilities_cli import first_errors, surrogate
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require


# The only native inputs are the following pinned, reviewed source and
# rendering pairs. Every declaration is regenerated in a private database.
PAIRS = "af269e48cdec0fcb26fec69c71fb4f9736f5fc885a21bc3ccaf8e949ac021064"
# Rule, explicit empty-catalog boundary, registration, body result, source.
CASES = (
    ('alias-shadow', 'routine_plpgsql_arguments', '42P13', '42P13',
     'CREATE FUNCTION deferred("$1" int) RETURNS int LANGUAGE plpgsql AS $$BEGIN RETURN 1; END$$'),
    ('anonymous-return', 'routine_plpgsql_fallthrough', '00000', '2F005',
     "CREATE FUNCTION public.needs_outer_return() RETURNS int LANGUAGE plpgsql AS $$BEGIN DO 'BEGIN RETURN; END'; END$$"),
    ('field-into', 'plpgsql_into_field', '00000', '42P01',
     'CREATE FUNCTION field_tg() RETURNS trigger LANGUAGE plpgsql AS $$\n            DECLARE local_id int; BEGIN SELECT 6,7 INTO local_id,NEW.result;\n            INSERT INTO logs VALUES (local_id+NEW.result) RETURNING value INTO NEW.result;\n            RETURN NEW; END$$'),
    ('enum-output', 'routine_polymorphic_invocation', '00000', '00000',
     'CREATE FUNCTION label(anyenum) RETURNS text LANGUAGE plpgsql AS $$BEGIN RETURN $1::text; END$$'),
    ('missing-array', 'routine_signature', '42704', None,
     'CREATE FUNCTION f() RETURNS void[] LANGUAGE plpgsql AS $$BEGIN RETURN NULL; END$$'),
    ('foreach', 'routine_plpgsql_fallthrough', '00000', '2F005',
     'CREATE FUNCTION f(int[]) RETURNS int LANGUAGE plpgsql AS $$DECLARE v int; BEGIN FOREACH v IN ARRAY $1 LOOP RETURN v; END LOOP; END$$'),
    ('integer-range', 'routine_plpgsql_fallthrough', '00000', '2F005',
     'CREATE FUNCTION f(n int) RETURNS int LANGUAGE plpgsql AS $$BEGIN FOR i IN 1..n LOOP RETURN i; END LOOP; END$$'),
    ('assignment-input', 'plpgsql_assignment_cast', '00000', '22P02',
     'CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS $$BEGIN RETURN true; END$$'),
    ('if-guard', 'routine_plpgsql_fallthrough', '00000', '2F005',
     'CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN IF x > 0 THEN RETURN 1; END IF; END$$'),
    ('exit-loop', 'routine_plpgsql_fallthrough', '00000', '2F005',
     'CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS $$BEGIN <<again>> LOOP LOOP EXIT again; END LOOP; RETURN 7; END LOOP; END$$'),
    ('while-guard', 'routine_plpgsql_fallthrough', '00000', '2F005',
     'CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN WHILE x > 0 LOOP RETURN 7; END LOOP; END$$'),
    ('implicit-exit', 'plpgsql_block_exit', '00000', '2F005',
     'CREATE FUNCTION f() RETURNS void LANGUAGE plpgsql AS $$BEGIN EXIT f; END$$'),
    ('nested-lookup', 'function_signature', '00000', '42883',
     "CREATE FUNCTION caller(n int) RETURNS int LANGUAGE plpgsql AS 'BEGIN RETURN dest(dest(n)); END'"),
)


def pairs(binary):
    output = []
    for *_, sql in CASES:
        src = typed(binary, sql)
        printed = typed(binary, src["canonical"])
        require(src["ast"] == printed["ast"] and src["canonical"] == printed["canonical"], ("routine roundtrip", sql))
        output.append((sql, src["canonical"]))
    require(fingerprint(output) == PAIRS, "entry-flow sources or renderings changed")
    return output


def binding(rule):
    def table(name, *cols):
        return dict(schema="public", name=name, exposeUnqualified=True,
                    columns=[dict(name=n, type="int", nullable=True) for n in cols])

    if rule == "field-into":
        return dict(tables=[table("probe", "idx", "result"), table("logs", "value")],
                    triggerInvocation=dict(schema="public", table="probe", operation="insert", timing="before", rowLevel=True))
    if rule == "enum-output":
        return dict(tables=[], routineInvocationTypes=["public.colour"],
                    typeCatalog=dict(searchPath=["pg_catalog", "public"], relations=[],
                                     enums=[dict(schema="public", name="colour", labels=["red", "blue"])]))


def status(obj, state, checked=False):
    expected = "unsupported" if state is None else ("checked" if checked else "valid") if state == "00000" else (
        "rejected" if checked else "invalid")
    require(obj["status"] == expected, (state, obj))
    if state is not None and state != "00000":
        require(obj["diagnostic"]["code"] == "postgresql." + state, (state, obj))


CONTROLS = {
    "alias-shadow": dict(aliases=["$1", "$1"]),
    "anonymous-return": dict(witnessResult="2F005"),
    "field-into": dict(missingRelation="logs", alternateLogColumn="value integer", alternateSum=13),
    "enum-output": dict(inputType="public.colour", outputType="text"),
    "foreach": dict(witnessResult="2F005", firstNullResult={"returned": None}, nullResult="22004"),
    "integer-range": dict(witnessResult="2F005", firstIndex=1, nonemptyResult={"returned": 1}, nullResult="22004"),
    "assignment-input": dict(boolOut="t"),
    "if-guard": dict(witnessResult="2F005", largerArgument=1, largerResult={"returned": 1}, nullResult="2F005"),
    "exit-loop": dict(witnessResult="2F005"),
    "while-guard": dict(witnessResult="2F005", largerArgument=1, largerResult={"returned": 7}, nullResult="2F005"),
    "implicit-exit": dict(target="f"),
    "nested-lookup": dict(inner="dest"),
}


def cli(binary, tmp, sql, rule, reason, creation, outcome):
    empty = tmp / "empty.json"
    empty.write_text('{"tables":[]}')
    old = assurance(binary, sql, "contract", empty)
    fixed = rule in {"anonymous-return", "assignment-input", "exit-loop", "implicit-exit"}
    if fixed:
        for prior, executable in ((old, False), (assurance(binary, sql, "checked", empty), True)):
            status(prior, outcome, executable)
            require(prior["controlRule"] == rule and prior["entryFlow"]["unboundDiagnostic"]["code"] == reason
                    and prior["creationAssurance"]["status"] == ("checked" if executable else "valid"),
                    (sql, prior))
            if rule != "assignment-input":
                require(prior["creationAssurance"]["standaloneRoutine"]["rule"] == "pl-validator", prior)
            if rule == "assignment-input":
                from check_plpgsql_creation_actions_cli import inspect_creation
                require(inspect_creation(prior["creationAssurance"]) ==
                        dict(name="f", args=[], schema="public", kind="f", result=23, set=False), prior)
    else:
        for prior, executable in ((old, False), (assurance(binary, sql, "checked", empty), True)):
            status(prior["creationAssurance"], creation, executable)
            status(prior, outcome or "00000", executable)
            entry = prior["standaloneEntry"]
            require(prior["priorDiagnostic"]["code"] == reason and "entryFlow" not in prior
                    and entry["rule"] == ("return-null" if rule == "missing-array" else rule)
                    and entry == old["standaloneEntry"], ("separate entry", sql, prior))
    script = typed(binary, sql)["static"]
    direct = assurance(binary, sql, "contract")
    checked = assurance(binary, sql, "checked")
    stored = dict(script["bodyAssurance"])
    if rule == "missing-array":
        from plpgsql_signature_context import signature_caller
        require(stored["signatureEntry"] == direct["signatureEntry"] == checked["signatureEntry"]
                and "signatureEntry" not in old, ("unexpected signature context", sql))
        stored, direct, checked = map(signature_caller, (stored, direct, checked))
        contract = stored["staticContract"]
        require(contract["kind"] == contract["stage"] == "signature" and
                contract["registration"] == {"status": "invalid", "sqlstate": "42704"} and
                contract["invocation"] == "unresolved" and contract["obligations"] and
                contract["missingType"] == {"name": "void", "array": True, "position": "result"} and
                contract["conditionalResult"] == {"rule": "return-null", "value": None, "reachesReturn": True},
                ("missing signature obligation", sql, contract))
    require(direct.pop("creationAssurance") == {k:v for k,v in script.items() if k != "bodyAssurance"}
            and stored == direct, ("registration and first use", sql, script))
    status(script, creation)
    status(checked["creationAssurance"], creation, True)
    status(direct, outcome)
    status(checked, outcome, True)
    require(script["stage"] == "plpgsql-creation" and direct["stage"] == "plpgsql-body"
            and checked.get("diagnostic") == direct.get("diagnostic"), ("tier mismatch", direct, checked))
    if rule == "missing-array":
        fact = direct["independentBody"]
        require(fact["rule"] == rule and fact["stage"] == "signature" and fact["sqlstate"] == "42704"
                and fact == checked["independentBody"] and fact["conditions"] and fact["scope"] and "entryFlow" not in direct
                and direct["diagnostic"] == old["priorDiagnostic"], ("signature bypass", sql, direct))
        return
    fact = direct["entryFlow"]
    unbound = old["entryFlow"]["unboundDiagnostic"] if fixed else old["priorDiagnostic"]
    require(fact == checked["entryFlow"] and fact["rule"] == rule and fact["unboundDiagnostic"] == unbound
            and fact["condition"] in direct["externalConditions"]
            and fact["stage"] == ("compilation" if rule == "alias-shadow" else "first-use")
            and all(fact[k] == v for k, v in CONTROLS[rule].items()), (sql, fact))
    if schema := binding(rule):
        path = tmp / "caller.json"
        path.write_text(json.dumps(schema))
        supplied = assurance(binary, sql, "contract", path)
        require(supplied["status"] == "valid" and "entryFlow" not in supplied
                and "standaloneEntry" not in supplied, ("caller", sql, supplied))
        if rule == "enum-output":
            path.write_text('{"tables":[],"routineInvocationTypes":["int"]}')
            bad = assurance(binary, sql, "contract", path)
            require(bad["status"] == "invalid" and bad["diagnostic"]["code"] == "postgresql.42883"
                    and "entryFlow" not in bad, ("integer accepted as enum", sql, bad))


def mutations(binary):
    sources = {r: sql for r, *_, sql in CASES}
    for rule, old, new in (
            ("alias-shadow", '"$1"', "x"),
            ("anonymous-return", "END'; END", "END'; RETURN 3; END"),
            ("field-into", "RETURNING value", "RETURNING other"),
            ("enum-output", "$1::text", "upper($1)"),
            ("missing-array", "void[]", "int[]"),
            ("foreach", "RETURN v;", "RETURN 3;"),
            ("integer-range", "1..n", "1..n BY 2"),
            ("assignment-input", "RETURNS int", "RETURNS bool"),
            ("if-guard", "LANGUAGE plpgsql", "STRICT LANGUAGE plpgsql"),
            ("exit-loop", "LOOP LOOP", "LOOP <<again>> LOOP"),
            ("while-guard", "x > 0", "x < 0"),
            ("implicit-exit", "EXIT f", "RETURN"),
            ("nested-lookup", "dest(", "caller(")):
        changed = sources[rule].replace(old, new)
        require(changed != sources[rule], ("missing mutation", rule))
        result = assurance(binary, changed, "contract")
        require("entryFlow" not in result and result.get("independentBody", {}).get("rule") != rule,
                ("out-of-scope mutation", changed, result))


def command(conn, sql, expected="00000", rows=None, message=None):
    import psycopg
    state, result, detail = "00000", None, None
    try:
        with conn.transaction():
            cur = conn.execute(sql)
            if cur.description:
                result = cur.fetchall()
    except psycopg.Error as exc:
        state, detail = exc.sqlstate, exc.diag.message_primary
    require(state == expected and result == rows and (message is None or message in (detail or "")),
            (sql, state, result, detail, expected, rows))


def probe(conn, sql, rule, creation, outcome):
    ddl, name = surrogate(sql, True)
    require(ddl != sql, "generated declarations only")
    with conn.transaction(force_rollback=True):
        conn.execute("SET LOCAL statement_timeout='1500ms'")
        command(conn, ddl, creation)
        if rule == "missing-array":
            # The failed signature never invokes a body. A distinct,
            # concrete instantiation demonstrates the NULL rule separately.
            replacement = re.sub(r'RETURNS "?void"?\[\]', "RETURNS int[]", ddl, count=1)
            require(replacement != ddl, "no concrete array replacement")
            command(conn, replacement)
            command(conn, 'SELECT public.f()', rows=[(None,)])
            return
        call = f'SELECT public."{name}"'
        if rule == "alias-shadow":
            # Even when validation is postponed, the two names collide
            # before any statement can be executed.
            conn.execute("SET LOCAL check_function_bodies=off")
            command(conn, ddl)
            command(conn, call+"(1)", outcome, message='"$1"')
        elif rule == "field-into":
            command(conn, "CREATE TABLE public.probe(idx int, result int)")
            command(conn, "CREATE TRIGGER entry BEFORE INSERT ON public.probe FOR EACH ROW EXECUTE FUNCTION public.field_tg()")
            insert = "INSERT INTO public.probe VALUES (1,2) RETURNING result"
            command(conn, insert, outcome, message='"logs"')
            command(conn, "CREATE TABLE public.logs(value int)")
            command(conn, insert, rows=[(13,)])
            command(conn, "SELECT value FROM public.logs", rows=[(13,)])
        elif rule == "enum-output":
            command(conn, "CREATE TYPE public.colour AS ENUM ('red','blue')")
            command(conn, call+"('blue'::public.colour)", outcome, [("blue",)])
            command(conn, call+"(NULL::public.colour)", rows=[(None,)])
            command(conn, call+"(1)", "42883")
        elif rule == "nested-lookup":
            command(conn, call+"(3)", outcome, message='dest(integer)')
            command(conn, "CREATE FUNCTION public.dest(n int) RETURNS int LANGUAGE SQL RETURN n+2")
            command(conn, call+"(3)", rows=[(7,)])
        elif rule == "foreach":
            command(conn, call+"(ARRAY[]::int[])", outcome)
            command(conn, call+"(ARRAY[11,NULL])", rows=[(11,)])
            command(conn, call+"(ARRAY[NULL,6]::int[])", rows=[(None,)])
            command(conn, call+"(NULL::int[])", "22004")
        elif rule in ("integer-range", "if-guard", "while-guard"):
            command(conn, call+"(0)", outcome)
            command(conn, call+"(1)", rows=[(7 if rule == "while-guard" else 1,)])
            command(conn, call+"(NULL::integer)", "22004" if rule == "integer-range" else "2F005")
        elif rule == "assignment-input":
            command(conn, call+"()", outcome, message='"t"')
        else:
            require(rule in {"anonymous-return", "exit-loop", "implicit-exit"}, rule)
            command(conn, call+"()", outcome)


def native(args, commands):
    import psycopg
    require(fingerprint(commands) == PAIRS, "unreviewed native entry-flow pair")
    with connection(args) as pg, psycopg.connect(host=pg[pg.index("-h")+1], user="sqlean_test",
            dbname="postgres", autocommit=True) as conn:
        require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
        first_errors(conn)
        command(conn, """SELECT castcontext::text, boolout(true)::text, boolout(false)::text
                         FROM pg_cast WHERE castsource='bool'::regtype AND casttarget='int4'::regtype""",
                rows=[("e", "t", "f")])
        for pair, (rule, _, creation, outcome, _) in zip(commands, CASES, strict=True):
            for sql in pair:
                probe(conn, sql, rule, creation, outcome)
        first_errors(conn)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    commands = pairs(args.binary)
    with TemporaryDirectory() as tmp:
        for pair, (rule, reason, creation, outcome, _) in zip(commands, CASES, strict=True):
            for sql in pair:
                cli(args.binary, Path(tmp), sql, rule, reason, creation, outcome)
    mutations(args.binary)
    native(args, commands)
    print("Verified 11 PL entry contexts, one compiler rejection and one blocked signature in both forms.")


if __name__ == "__main__":
    main()
