#!/usr/bin/env python3
"""Check local SET scope, registration and body typing on PostgreSQL 16.15.

Use an isolated stock cluster. No extensions or libraries are installed.
Only the pinned scalar functions below are invoked in rollback-only probes.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_definitions_cli import typed as supplied
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_initial_sql_definitions_cli import STOCK_CONDITIONS_SHA
from check_language_routines_cli import SNAPSHOT_SQL
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_procedure_call_cli import native


def declaration(language, options, expression="7", arguments=""):
    result = "text" if "current_setting" in expression else "int"
    start = f"CREATE FUNCTION local_option({arguments}) RETURNS {result} "
    if language == "plpgsql":
        return start + "LANGUAGE plpgsql " + options + " AS $$BEGIN RETURN " + expression + "; END$$"
    if language == "inline":
        return start + "LANGUAGE sql " + options + " RETURN " + expression
    return start + "LANGUAGE sql " + options + " AS $$SELECT " + expression + "$$"


# Raw proconfig follows first-key order. Only current_setting reads the
# normalized assignment, and the caller's value must survive the call.
MEMORY = "SET work_mem = '1MB' SET client_min_messages = 'DEBUG1' SET work_mem = '2MB'"
STORED = ["work_mem=2MB", "client_min_messages=DEBUG1"]
READ = "current_setting('work_mem')"
ROLE = "SET role=sqlean_test"
SEARCH = "SET default_text_search_config=english"
CASES = [
    (declaration("plpgsql", "SET client_min_messages = ERROR"), ["client_min_messages=error"], "7", None),
    (declaration("plpgsql", MEMORY), STORED, "7", None),
    (declaration("plpgsql", MEMORY, READ), STORED, "2MB", "work_mem"),
    (declaration("sql", MEMORY, READ), STORED, "2MB", "work_mem"),
    (declaration("plpgsql", "SET client_min_messages = DEBUG", "current_setting('client_min_messages')"),
     ["client_min_messages=debug"], "debug2", "client_min_messages"),
    (declaration("sql", "SET work_mem='2048kB'", READ), ["work_mem=2048kB"], "2MB", "work_mem"),
    (declaration("inline", "SET work_mem='64kB'"), ["work_mem=64kB"], "7", None),
    (declaration("plpgsql", "SET work_mem='256kB'", "x+1", "x int"), ["work_mem=256kB"], "8", None),
    (declaration("sql", ROLE, "1"), ["role=sqlean_test"], "1", None),
    (declaration("sql", SEARCH, "1"), ["default_text_search_config=english"], "1", None),
    (declaration("plpgsql", ROLE), ["role=sqlean_test"], "7", None),
    (declaration("plpgsql", SEARCH), ["default_text_search_config=english"], "7", None),
]
BAD_INPUT = [
    (declaration("plpgsql", "SET work_mem=63"), "22023"),
    (declaration("plpgsql", "SET client_min_messages='X'"), "22023"),
]
DEFERRED_HOOK = [
    (declaration("plpgsql", "SET role=missing_test_role"), "22023"),
    (declaration("plpgsql", "SET default_text_search_config=missing_test_config"), "22023"),
    (declaration("plpgsql", "SET transaction_read_only=on"), "0A000"),
]
RESTRICTED = [
    (declaration("sql", "SECURITY DEFINER " + ROLE),),
    (declaration("plpgsql", ROLE + " SECURITY DEFINER"),),
]
REVIEWED = "c6d24e54dfe6f8db75b39f0c673bf99327f679107fd36dce0994b77d9c362520"


def catalog(pg):
    state = json.loads(native(pg, SNAPSHOT_SQL.format(existing="n.nspname='public'")))
    require(state["actor"] == "sqlean_test" and state["superuser"] and state["checkFunctionBodies"], state["actor"])
    state.update(registerSql=True, closedRoutines=["local_option"], closedLanguages=["sql", "plpgsql"],
                 libraries=[], absentLibraries=[], absentInternal=[])
    return state


def snapshot(path, state):
    path.write_text(json.dumps({"tables": [], "languageRoutineState": state}))


def forms(binary):
    rows = []
    for source, *_ in CASES + BAD_INPUT + DEFERRED_HOOK + RESTRICTED:
        first = typed(binary, source)
        second = typed(binary, first["canonical"])
        require(first["ast"] == second["ast"] and first["canonical"] == second["canonical"], source)
        rows.append((source, first["canonical"]))
    return rows


def observe(pg, sql, inputs, config, value):
    observe_gucs = ("SELECT json_build_array(current_setting('work_mem'),current_setting('client_min_messages'),"
                    "current_setting('role'),current_setting('default_text_search_config'));")
    stored = "SELECT array_to_json(proconfig) FROM pg_proc WHERE proname='local_option';"
    raw = native(pg, "BEGIN; SET LOCAL work_mem='512kB'; SET LOCAL client_min_messages=warning; " + observe_gucs
                 + sql.rstrip(";") + ";" + stored + "SELECT local_option(" + inputs + ");" + observe_gucs + "ROLLBACK")
    before, actual, result, after = raw.splitlines()
    require(json.loads(actual) == config and result == value and before == after, (sql, raw))


def installed(binary, path, sql, config, value, key):
    for reply, status in [(supplied(binary, sql, path)[0], "valid"),
                          (assurance(binary, sql, "contract", path), "valid"),
                          (assurance(binary, sql, "checked", path), "checked")]:
        lang = "plpgsql" if "plpgsql" in sql.lower() else "sql"
        require(reply["status"] == status and reply["stage"] == lang + "-creation"
                and reply["outputRoutine"]["configuration"] == config, (sql, reply))
        body = reply["bodyAssurance"]
        require(body["status"] == status and body["stage"] == lang + "-body"
                and body["externalConditions"] and "catalogUnchanged" not in body, (sql, body))
        settings = {"scope": "function-entry", "proconfig": config, "registered": True, "restoredOnReturn": True}
        if key:
            settings["readback"] = {"name": key, "value": value}
        require(body["routineSettings"] == settings, (sql, body))


def sql_body_only(binary, form, empty, richer):
    # An empty snapshot can reuse stock SQL body analysis under its extra
    # assumptions. Neither it nor the richer session registers the setting.
    for tier, status in [("contract", "valid"), ("checked", "checked")]:
        fresh = assurance(binary, form, tier)
        require(fresh["status"] == status and fresh["stage"] == "sql-body" and
                not {"routineSettings", "creationAssurance", "outputRoutine"} & fresh.keys(), (form, fresh))
        abstract = assurance(binary, form, tier, richer)
        require(abstract["status"] == "unsupported" and abstract["diagnostic"]["code"] == "routine_property"
                and "snapshotObligation" not in abstract and "routineSettings" not in abstract, (form, abstract))
        projected = assurance(binary, form, tier, empty)
        conditions = fresh["externalConditions"]
        extra = projected["externalConditions"][len(conditions):]
        require(fingerprint(extra) == STOCK_CONDITIONS_SHA and
                projected == dict(fresh, snapshotObligation=abstract["diagnostic"],
                                  externalConditions=conditions + extra), (form, projected))


def boundaries(binary, path, state, rows):
    # Initial PL/pgSQL registration closes these inventories itself.
    for pair in rows[10:12]:
        for sql in pair:
            result = assurance(binary, sql, "contract")
            require(result["status"] == "valid" and result["stage"] == "plpgsql-body"
                    and result["creationAssurance"]["status"] == "valid"
                    and result["routineSettings"]["registered"] is True, (sql, result))
            require(result["routineSettings"]["proconfig"] ==
                    result["creationAssurance"]["outputRoutine"]["configuration"], result)
    path.write_text('{"tables":[]}')
    richer = path.with_name("custom-session.json")
    richer.write_text('{"tables":[],"rawModeVariables":["x"]}')
    for i, (_, config, value, key) in enumerate(CASES):
        for form in rows[i]:
            if i in (8, 9):  # SQL role and text search configuration.
                sql_body_only(binary, form, path, richer)
                continue
            body = assurance(binary, form, "contract", path)
            if config[0].split("=")[0] in {"role", "default_text_search_config"}:
                require(body["status"] == "unsupported" and "routineSettings" not in body, (form, body))
            else:
                require(body["status"] == "valid" and body["stage"] in {"plpgsql-body", "sql-body"}
                        and body["routineSettings"]["registered"] is False
                        and body["routineSettings"]["proconfig"] == config, (form, body))
    for sql in [declaration("plpgsql", "SET search_path=hidden"),
                declaration("plpgsql", "SET work_mem FROM CURRENT"),
                declaration("plpgsql", "SET work_mem='1MB'", "current_setting('client_min_messages')")]:
        reply = assurance(binary, sql, "contract", path)
        require(reply["status"] == "unsupported" and "routineSettings" not in reply, (sql, reply))
    unknown = dict(state)
    del unknown["configurationRoles"], unknown["textSearchConfigs"]
    snapshot(path, unknown)
    for pair in rows[8:12]:
        for form in pair:
            reply = assurance(binary, form, "contract", path)
            require(reply["status"] == "unsupported" and
                    "routineSettings" not in reply.get("bodyAssurance", {}), (form, reply))


def restricted(pg, binary, path, rows):
    for pair in rows[-len(RESTRICTED):]:
        for sql in pair:
            begin = "BEGIN;" + sql.rstrip(";") + ";"
            native(pg, begin + "ROLLBACK")
            native(pg, begin + "SELECT local_option();ROLLBACK", "42501")
            for tier, good, bad in [("contract", "valid", "invalid"), ("checked", "checked", "rejected")]:
                reply = assurance(binary, sql, tier, path)
                require(reply["status"] == good and reply["outputRoutine"]["securityDefiner"] is True, reply)
                body = reply["bodyAssurance"]
                require(body["status"] == bad and body["diagnostic"]["code"] == "postgresql.42501"
                        and body["controlStage"] == "function-invocation"
                        and body["routineSettingError"]["proconfig"] == reply["outputRoutine"]["configuration"], body)


def failures(pg, binary, path, state, rows):
    for enabled in [True, False]:
        snapshot(path, {**state, "checkFunctionBodies": enabled})
        for i, (_, code) in enumerate(BAD_INPUT + DEFERRED_HOOK):
            for form in rows[len(CASES) + i]:
                pre = "BEGIN; SET LOCAL check_function_bodies=" + ("on" if enabled else "off") + ";"
                create = pre + form.rstrip(";") + ";"
                result = assurance(binary, form, "contract", path)
                if enabled or i < len(BAD_INPUT):
                    native(pg, create + "ROLLBACK", code)
                    require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + code
                            and "routineSettings" not in result.get("bodyAssurance", {}), (form, result))
                else:
                    native(pg, create + "ROLLBACK")
                    native(pg, create + "SELECT local_option();ROLLBACK", code)
                    require(result["status"] == "valid" and result["checkFunctionBodies"] is False
                            and "bodyAssurance" not in result, (form, result))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    rows = forms(args.binary)
    require(fingerprint(rows) == REVIEWED, "unreviewed routine setting declaration or rendering")
    with TemporaryDirectory() as tmp, connection(args) as pg:
        require(native(pg, "SHOW server_version_num") == "160015", "expected PostgreSQL 16.15")
        state = catalog(pg)
        path = Path(tmp) / "context.json"
        snapshot(path, state)
        for i, (src, config, value, key) in enumerate(CASES):
            for form in rows[i]:
                installed(args.binary, path, form, config, value, key)
                observe(pg, form, "7" if "(x int)" in src else "", config, value)
        restricted(pg, args.binary, path, rows)
        failures(pg, args.binary, path, state, rows)
        boundaries(args.binary, path, state, rows)
    print(f"Verified {len(CASES)} routine setting pairs, {len(BAD_INPUT)} early errors and "
          f"{len(DEFERRED_HOOK)} deferred hooks and {len(RESTRICTED)} security-definer calls on PostgreSQL 16.15")


if __name__ == "__main__":
    main()
