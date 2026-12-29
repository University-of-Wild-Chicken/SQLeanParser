#!/usr/bin/env python3
"""Exercise SQL and PL/pgSQL SET nesting in an isolated PostgreSQL cluster."""
import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_initial_routine_options_cli import assurance
from check_initial_scalar_calls_cli import typed
from check_plpgsql_creation_actions_cli import inspect_creation, previous
from check_plpgsql_source_bodies import complete_definitions
from check_postgresql_cli import connection

PINS = {
    244: "02d9feffbc73d2dfad2e2865480b726db5965e8bea9ed1c4c25d64a126abce96",
    261: "2eb754e1223a9b6d2a0183e9ef4e67b54773c572d99955f764db36d1b6cb8cac",
    274: "ae4dcbf39fe0a554c334bbe2cd88e1694138f2f9ecd1c3b4a9424035f39ebeab",
}
PROFILES = {
    "work_mem": ("1MB", ["2048kB", "3072kB", "4MB"], ["8MB", "9MB", "10MB"]),
    "client_min_messages": ("warning", ["debug", "error", "notice"], ["log", "debug3", "warning"]),
}


@dataclass(frozen=True)
class Case:
    sql: str
    key: str
    language: str
    function: str
    writes: int
    divide: bool = False


def cases():
    matched = set()
    for (file, _, line, q), *_ in complete_definitions([])[2]:
        if file == "src/test/regress/sql/guc.sql" and line in PINS:
            assert hashlib.sha256(q.encode()).hexdigest() == PINS[line]
            matched.add(line)
            yield Case(q, "work_mem", "plpgsql", "myfunc", 1, line == 274)
    assert matched == PINS.keys()
    for language in ("sql", "plpgsql"):
        for key, (entry, values, _) in PROFILES.items():
            for modes in [("LOCAL",), ("",), ("SESSION",), ("LOCAL", ""), ("LOCAL", "LOCAL"),
                          ("", "LOCAL"), ("SESSION", "LOCAL", "LOCAL"), ("SESSION", "LOCAL", "")]:
                commands = "".join(f"SET {scope} {key} TO '{value}'; " for scope, value in zip(modes, values))
                expr = f"current_setting('{key}')"
                body = commands + "SELECT " + expr if language == "sql" else "BEGIN " + commands + "RETURN " + expr + "; END"
                q = (f"CREATE OR REPLACE FUNCTION setting_run(int) RETURNS text LANGUAGE {language} "
                     f"SET {key} = '{entry}' AS $body${body}$body$")
                yield Case(q, key, language, "setting_run", len(modes))


def observe(db, case, source, arg, end):
    name, key = case.function, case.key
    reset, saved, effective = PROFILES[key][2]
    db.execute(source)
    config, = db.execute("SELECT proconfig FROM pg_proc WHERE oid=%s::regprocedure",
                         (name + "(integer)",)).fetchone()
    db.execute(f"SET {key}='{reset}'")
    db.execute(f"BEGIN; SET {key}='{saved}'; SET LOCAL {key}='{effective}'")
    try:
        value, = db.execute(f"SELECT {name}(%s::int)", (arg,)).fetchone()
    except psycopg.Error as err:
        db.execute("ROLLBACK")
        assert db.execute("SHOW " + key).fetchone() == (reset,)
        return dict(config=config, sqlstate=err.sqlstate)
    current, = db.execute("SHOW " + key).fetchone()
    db.execute(end)
    final, = db.execute("SHOW " + key).fetchone()
    return dict(config=config, sqlstate="00000", result=value, current=current, final=final)


def verify(case, doc, state, actuals, supplied, tier):
    ok, bad = ("checked", "rejected") if tier == "checked" else ("valid", "invalid")
    if case.language == "plpgsql":
        creation = doc if tier == "typed" else doc["creationAssurance"]
        assert creation["assurance"] == ("executable" if tier == "checked" else "declarative")
        # Only the table-only environment admits conditional registration.
        # Invocation arguments still leave the creation catalog unbound.
        if supplied:
            assert creation == previous(creation), creation
        else:
            registration = inspect_creation(creation)
            assert creation["status"] == ok and creation["staticContract"]["effect"]["replaceRequested"]
            assert registration == dict(schema="public", name=case.function, args=[23],
                                        result=25, kind="f", set=False), registration
        if tier == "typed":
            doc = creation["bodyAssurance"]
    assert doc["stage"] == case.language + "-body", (case, doc)
    assert doc["status"] == (ok if state == "00000" else bad), (case, doc)
    proof = doc["routineSettings"]
    assert proof["scope"] == "function-body" and proof["name"] == case.key
    assert proof["assignments"] == case.writes and proof["division"] == case.divide
    assert proof["argumentSupplied"] == supplied
    assert proof["entry"] == PROFILES[case.key][0]
    rollback, commit, current = PROFILES[case.key][2]
    expected = {"current": current, "onCommit": commit, "onRollback": rollback}

    def project(slot):
        item = proof[slot]
        return expected[item["caller"]] if "caller" in item else item["value"]

    for end, native in actuals.items():
        assert proof["proconfig"] == native["config"], (proof, native)
        if state != "00000":
            assert proof["sqlstate"] == state and doc["diagnostic"]["code"] == "postgresql." + state
            assert not {"afterReturn", "result", "onCommit"}.intersection(proof)
        else:
            assert native["result"] == proof["result"] and native["current"] == project("afterReturn"), (proof, native)
            assert native["final"] == project("onCommit" if end == "COMMIT" else "onRollback")
            assert proof["restoredOnReturn"] == ("caller" in proof["afterReturn"])


def matrix(db, path, binary):
    totals = Counter()
    for case in cases():
        for supplied, arg in [(False, 1), (True, 0), (True, None), (True, -7)]:
            schema = dict(tables=[])
            if supplied:
                schema["routineInvocationArguments"] = [arg]
            path.write_text(json.dumps(schema))
            first, = typed(binary, [case.sql], path)
            second, = typed(binary, [first["canonical"]], path)
            assert first["canonical"] == second["canonical"] and first["ast"] == second["ast"]
            for sql, report in [(case.sql, first), (first["canonical"], second)]:
                states = {end: observe(db, case, sql, arg, end) for end in ("COMMIT", "ROLLBACK")}
                state = "22012" if case.divide and arg == 0 else "00000"
                assert all(native["sqlstate"] == state for native in states.values()), (case, arg, states)
                totals[state] += len(states)
                verify(case, report["static"], state, states, supplied, "typed")
                for tier in ("checked", "contract"):
                    verify(case, assurance(binary, sql, tier, path), state, states, supplied, tier)
    assert totals == {"00000": 556, "22012": 4}
    return totals


def controls(path, binary):
    template = """CREATE FUNCTION forbidden(int) RETURNS text LANGUAGE plpgsql SET work_mem='1MB'
                  AS $$BEGIN SET LOCAL work_mem='2MB'; RETURN current_setting('work_mem'); END$$"""
    for source, context in [
        (template.replace("LOCAL work_mem", "LOCAL maintenance_work_mem"), {}),
        (template.replace("2MB", "invalid"), {}),
        (template.replace("2MB", "1kB"), {}),
        (template.replace("RETURNS text", "RETURNS int"), {}),
        (template.replace("; RETURN", "; PERFORM 1/0; RETURN"), {}),
        (template, dict(routineInvocationArguments=[True])),
        (template, dict(routineInvocationArguments=[2**31])),
        (template, dict(routineInvocationArguments=[])),
        (template, dict(routineInvocationArguments=[1], routineInvocationNulls=[True])),
    ]:
        path.write_text(json.dumps(dict(tables=[], **context)))
        for tier in ("checked", "contract"):
            doc = assurance(binary, source, tier, path)
            assert doc["status"] == "unsupported" and "routineSettings" not in doc, (source, context, doc)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as tmp, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
            autocommit=True, prepare_threshold=None) as db:
        assert db.info.server_version == 160015
        path = Path(tmp) / "schema.json"
        outcomes = matrix(db, path, args.binary)
        controls(path, args.binary)
    print("Function-local settings, body writes and transaction outcomes", dict(outcomes))


if __name__ == "__main__":
    main()
