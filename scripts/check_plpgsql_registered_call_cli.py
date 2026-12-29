#!/usr/bin/env python3
"""Check the first missing SQL call after PL/pgSQL registration on PostgreSQL 16.15."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_fresh_registration_cli import ENV, NAMES, REGISTRY, ROWS
from check_plpgsql_source_bodies import checked_statement
from check_postgresql_grammar_cli import require, strict_json
from check_select_dependencies_cli import corpus

# Source, rendered SQL and invocation were individually reviewed. A result of
# None means the error escapes. Empty text is PostgreSQL's void output.
PIN = "02e8aa73c0140efc6116423b344f9431bfafb1fb4c0932a8f0156dbd759d7059"
CASES = {
    3507: ("leaker_1(true)", "leaker_2", 1, "field-selection", "0"),
    3709: ("unwanted_grant_nofail(7)", "unwanted_grant", 0, "perform", "2"),
    26361: ("error2('input')", "error1", 1, "return", None),
    26533: ("refcursor_test1('c')", "return_refcursor", 1, "perform", None),
    26555: ("sp_add_user('alice')", "sp_id_user", 1, "assignment", None),
    26564: ("stacked_diagnostics_test()", "zero_divide", 0, "perform", ""),
    26632: ("use_refcursor('c')", "return_unnamed_refcursor", 0, "assignment", None),
    26938: ("explain_analyze_inc_sort_nodes_verify_invariants('q')",
            "explain_analyze_inc_sort_nodes", 1, "range-function-argument", None),
    26939: ("explain_analyze_inc_sort_nodes_without_memory('q')",
            "explain_analyze_inc_sort_nodes", 1, "range-function-argument", None),
    26971: ("outer_func(2)", "inner_func", 1, "assignment", None),
    26972: ("outer_outer_func(3)", "outer_func", 1, "assignment", None),
    27023: ("stacked_diagnostics_test()", "raise_test", 0, "perform", ""),
}


def direct(args, path, sql, static):
    expected = dict(valid="checked", invalid="rejected", unsupported="unsupported")
    for level in ("contract", "checked"):
        proc = subprocess.run([args.binary, "--assurance", level, "--schema", path], input=sql,
                              text=True, capture_output=True, timeout=60)
        body = strict_json(proc.stdout)
        expected_exit = dict(valid=0, checked=0, invalid=1, rejected=1, unsupported=3)
        require(not proc.stderr and proc.returncode == expected_exit[body["status"]], body)
        creation = body.pop("creationAssurance")
        if level == "contract":
            require(dict(creation, bodyAssurance=body) == static, (body, static))
        else:
            original = static["bodyAssurance"]
            require(creation["status"] == "checked" and
                    creation["routineCompilation"] == static["routineCompilation"], creation)
            require(body["status"] == expected[original["status"]] and code(body) == code(original)
                    and body.get("registeredCall") == original.get("registeredCall"), body)


def observe(db, text, case):
    call, callee, _, _, expected = case
    notices = []

    def notice(diagnostic):
        notices.append(diagnostic.message_primary)

    with db.transaction(force_rollback=True):
        db.execute(text, prepare=True)
        row, = db.execute(ROWS).fetchall()
        require(row[-1] == "plpgsql", row)
        registration = dict(zip(("name", "args", "schema", "result", "set", "kind"), row[:-1], strict=True))
        db.add_notice_handler(notice)
        try:
            value, = db.execute("SELECT (" + call + ")::text", prepare=True).fetchone()
        except psycopg.Error as exc:
            require(expected is None and exc.sqlstate == "42883" and callee in exc.diag.message_primary,
                    (call, exc.sqlstate, exc.diag.message_primary))
            return dict(registration=registration, invoke=exc.sqlstate)
        finally:
            db.remove_notice_handler(notice)
        require(expected is not None and value == expected, (call, value))
        if call == "stacked_diagnostics_test()":
            require(any(callee in message for message in notices), notices)
        return dict(registration=registration, invoke="00000", value=value)


def replay(args, path, db):
    texts = corpus()
    path.write_text(json.dumps(ENV))
    items = {i: checked_statement(args.binary, path, texts[i]) for i in CASES}
    pairs = [(i, texts[i], items[i]["canonical"]) for i in CASES]
    require(digest(pairs) == PIN, "review the changed definitions before native execution")
    results = []
    for i, sql, form in pairs:
        call, callee, argc, site, value = CASES[i]
        item = items[i]
        static = item["static"]
        body = static["bodyAssurance"]
        again = checked_statement(args.binary, path, form)
        require(again["ast"] == item["ast"] and again["canonical"] == form and again["static"] == static,
                (i, "round trip"))
        require(static["stage"] == "plpgsql-creation" and static["status"] == "valid" and
                body["stage"] == "plpgsql-body", (i, static))
        if args.baseline:
            prior = {3507: "plpgsql_expression", 3709: "nonvolatile_function_body"}.get(i, "function_signature")
            require(body["status"] == "unsupported" and code(body) == prior and "registeredCall" not in body,
                    (i, body))
        else:
            claim = dict(callee=callee, arguments=argc, site=site, sqlstate="42883", handled=value is not None)
            require(body["registeredCall"] == claim and body["externalConditions"], (i, body))
            expected = ("invalid", "postgresql.42883") if value is None else ("valid", None)
            require((body["status"], code(body)) == expected, (i, body))
        for text in (sql, form):
            direct(args, path, text, static)
        native = observe(db, sql, CASES[i])
        require(native == observe(db, form, CASES[i]) and
                native["registration"] == static["routineCompilation"], (i, native, static))
        require(not db.execute(ROWS).fetchall(), "probe survived rollback")
        results.append(dict(index=i, sql=sql, canonical=form, call=call, body=body, native=native))
    return results


def controls(args, path, db):
    sql = corpus()[26361]
    fn = "CREATE FUNCTION public.error1(s text) RETURNS text LANGUAGE sql AS 'SELECT $1'"
    known = dict(ENV, routineRegistry=dict(REGISTRY, definitions=[fn]))
    other = dict(ENV, routineRegistry=dict(REGISTRY, definitions=[fn.replace("error1", "other_task")]))
    overload = dict(ENV, routineRegistry=dict(REGISTRY, definitions=[
        "CREATE FUNCTION public.error1() RETURNS text LANGUAGE sql AS 'SELECT ''ok''::text'"]))

    alternate = dict(ENV, tableNamespace=dict(NAMES, namespaces=["public", "alternate"],
                                              searchPath=["public", "alternate"], createSchemas=["public"]),
                     routineRegistry=dict(REGISTRY, searchPath=["public", "alternate"],
                                          definitions=[fn.replace("public.", "alternate.")]))

    def inspect(env, text=sql):
        path.write_text(json.dumps(env))
        return checked_statement(args.binary, path, text)["static"]

    def silent(env, text=sql):
        static = inspect(env, text)
        require("registeredCall" not in static["bodyAssurance"], (env, text, static))

    for env in [
        dict(tables=[]), dict(tables=[], routineRegistry=REGISTRY), dict(tables=[], tableNamespace=NAMES),
        dict(ENV, tableNamespace=dict(NAMES, searchPath=["pg_temp", "public"])),
        dict(ENV, routineRegistry=dict(REGISTRY, searchPath=["public", "pg_temp"])),
        dict(ENV, tableNamespace=dict(NAMES, types=[["public", "error1"]])),
        dict(ENV, tableNamespace=dict(NAMES, relations=[["public", "error1"]])),
        dict(ENV, tableNamespace=dict(NAMES, createSchemas=[])), known, overload, alternate,
    ]:
        silent(env)
    for action in [
        "RETURN error2(p_name_table);",
        "RETURN public.error1(p_name_table);",
        "RETURN error1(unbound_variable);",
        "RETURN error1(length(p_name_table)::text);",
        "IF false THEN RETURN error1(p_name_table); END IF; RETURN 'ok';",
        "RETURN error1(p_name_table); EXCEPTION WHEN others THEN RAISE;",
        "RETURN error1(p_name_table); EXCEPTION WHEN division_by_zero THEN RETURN 'fallback';",
        "RETURN lower(p_name_table);",
    ]:
        changed = sql.replace("return error1(p_name_table);", action)
        require(changed != sql, action)
        silent(ENV, changed)
    if not args.baseline:
        require(inspect(other)["bodyAssurance"]["registeredCall"]["callee"] == "error1", other)
    with db.transaction(force_rollback=True):
        db.execute(fn, prepare=True)
        db.execute(sql, prepare=True)
        require(db.execute("SELECT error2('input')").fetchone() == ("input",), "available callee")
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL ROLE sqlean_test")
        db.execute("CREATE SCHEMA alternate AUTHORIZATION sqlean_author")
        db.execute("SET LOCAL ROLE sqlean_author")
        db.execute(fn.replace("public.", "alternate."), prepare=True)
        db.execute(sql, prepare=True)
        db.execute("SET LOCAL search_path = public, alternate")
        require(db.execute("SELECT error2('path')").fetchone() == ("path",), "search path")
    require(not db.execute(ROWS).fetchall(), "control survived rollback")


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=EXE)
    ap.add_argument("--local-bin", type=Path, required=True)
    ap.add_argument("--baseline", action="store_true")
    ap.add_argument("--report-json", type=Path)
    args = ap.parse_args()
    parser = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin.resolve()) as db, db.transaction(force_rollback=True):
        db.execute("CREATE ROLE sqlean_author NOLOGIN")
        db.execute("GRANT CREATE ON SCHEMA public TO sqlean_author")
        db.execute("SET LOCAL ROLE sqlean_author")
        db.execute("SET LOCAL search_path = public")
        require(db.execute("SELECT current_user, current_setting('is_superuser'), "
                           "current_setting('check_function_bodies')").fetchone() ==
                ("sqlean_author", "off", "on"), "ordinary role with validator required")
        path = Path(tmp) / "schema.json"
        rows = replay(args, path, db)
        controls(args, path, db)
        server = db.info.server_version
    require(sha256(args.binary.read_bytes()).hexdigest() == parser, "parser changed")
    counts = dict(Counter(row["body"]["status"] for row in rows))
    print("PL/pgSQL registered calls", len(rows), counts, flush=True)
    if args.report_json:
        report = dict(postgres=server, parserSha256=parser, baseline=args.baseline, snapshot=ENV,
                      pin=PIN, bodyCounts=counts, cases=rows)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
