#!/usr/bin/env python3
"""Verify supplied catalog effects of PL/pgSQL server commands with PostgreSQL 16.15."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_foreign_catalog_cli import normalize, options
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native
from check_vendored_postgresql_cli import source_spans, vendored_sources

PINS = [
    (459, "contrib/dblink/sql/dblink.sql", "dblink_fdw", ["fdtest"],
     "40ba7195aa58658e1ba2940e3f7e14a54066d44384c48cf444fdee9f940550a9",
     "5a4146e7e1b0f62ea4d30c04809dd46ae6aad606cb8d5d963c74d69edee528e2"),
    (8, "contrib/postgres_fdw/sql/postgres_fdw.sql", "postgres_fdw",
     ["loopback", "loopback2", "loopback3"],
     "7524cf781862e8cfe4577e6df3ec81599f42fdb7f9a10480a537f4f08d794aa5",
     "4cbffbfe1de359fe1ac4cb524268347ea991750fb8abe54b4139a2c081517673"),
    (228, "contrib/postgres_fdw/sql/postgres_fdw.sql", None, ["loopback"],
     "34aa19805f40f199856b3d997b7f714780c09019646714afe645555975a4d250",
     "bf04f9d3a632e017433aa4cd77bdc1013c93a15a883d1ecb9477bad57b5bda77"),
    (3192, "contrib/postgres_fdw/sql/postgres_fdw.sql", "postgres_fdw", ["loopback_nopw"],
     "8046deca2a51eab5c16030691c8a39f4f67a679873754beeaf20b7754421af86",
     "c3a2bc6e2f3ebda26febbe9ac83db85dba3490167809a48782ef9915874a0c43"),
]


def programs():
    paths = {source: path for source, path, _ in vendored_sources()}
    for line, source, wrapper, names, raw_hash, canonical_hash in PINS:
        text = paths[source].read_text()
        raw, = (text[a:b] for kind, a, b in source_spans(text)
                if kind == "sql" and text.count("\n", 0, a) + 1 == line)
        assert hashlib.sha256(raw.encode()).hexdigest() == raw_hash
        printed = canonical(raw)
        assert hashlib.sha256(printed.encode()).hexdigest() == canonical_hash
        yield wrapper, names, raw, printed


def snapshot(actor):
    return f"""
SELECT json_build_object(
  'tables', json_build_array(),
  'plpgsqlServerSession', json_build_object('database',current_database(),'port',current_setting('port')::int),
  'foreignState', json_build_object(
    'actor','{actor}', 'sessionUser',session_user,
    'superuser',(SELECT rolsuper FROM pg_roles WHERE rolname='{actor}'),
    'roles',(SELECT json_agg(rolname ORDER BY rolname) FROM pg_roles),
    'wrappers',(SELECT coalesce(json_agg(json_build_object(
        'name',fdwname,'owner',pg_get_userbyid(fdwowner),'usage',
        has_foreign_data_wrapper_privilege('{actor}',oid,'USAGE'),
        'handler',nullif(fdwhandler::oid,0),'validator',nullif(fdwvalidator::oid,0),
        'options',{options('fdwoptions')}) ORDER BY fdwname),'[]') FROM pg_foreign_data_wrapper),
    'servers',(SELECT coalesce(json_agg(json_build_object(
        'name',srvname,'owner',pg_get_userbyid(srvowner),'wrapper',fdwname,
        'kind',srvtype,'version',srvversion,'options',{options('srvoptions')},
        'usage',has_server_privilege('{actor}',v.oid,'USAGE')) ORDER BY srvname),'[]')
      FROM pg_foreign_server v JOIN pg_foreign_data_wrapper w ON w.oid=srvfdw),
    'mappings',(SELECT coalesce(json_agg(umserver),'[]') FROM pg_user_mapping)
  ));
"""


def trials(wrapper, names):
    # No extension or remote connection. PostgreSQL performs all local catalog
    # checks using a transaction-local wrapper with no callbacks.
    fdw = wrapper or "postgres_fdw"
    setup = f"CREATE FOREIGN DATA WRAPPER {fdw} NO HANDLER NO VALIDATOR;"
    if wrapper:
        seed = setup
    else:
        seed = (setup + f"CREATE SERVER {names[0]} FOREIGN DATA WRAPPER {fdw}"
                " OPTIONS (dbname 'old', port '5433');")
    yield seed, False, None, None
    yield "", False, "42704", 1
    yield seed, True, "42501", 1
    if wrapper:
        for index, name in enumerate(names, start=1):
            yield setup + f"CREATE SERVER {name} FOREIGN DATA WRAPPER {fdw};", False, "42710", index
    else:
        yield setup + f"CREATE SERVER {names[0]} FOREIGN DATA WRAPPER {fdw};", False, "42704", 1


def observe(pg, sql, seed, restricted, state, index, names):
    actor = "pg_monitor" if restricted else "sqlean_test"
    snap = snapshot(actor)
    rollback = "ROLLBACK TO SAVEPOINT commands;" if state else "RESET ROLE;"
    text = f"""BEGIN; SET LOCAL search_path TO pg_catalog,public;
{seed}
{snap}
SAVEPOINT commands;
SET LOCAL ROLE {actor};
{sql.rstrip(';')};
{rollback}
{snap}
ROLLBACK;
"""
    result = subprocess.run([*pg, "-XAtq", "-v", "ON_ERROR_STOP=0", "-v", "VERBOSITY=verbose"],
                            input=text, text=True, capture_output=True, timeout=30)
    assert not result.returncode, result
    errors = re.findall(r"(?m)^ERROR:  ([A-Z0-9]{5}):", result.stderr)
    assert errors == ([state] if state else []), result
    before, after = map(json.loads, result.stdout.splitlines())
    assert before["foreignState"]["mappings"] == []
    assert all(not w["handler"] and not w["validator"] for w in before["foreignState"]["wrappers"])
    if state:
        assert before == after, (before, after)
        failing, = re.findall(r'(?s)CONTEXT:  SQL statement "([^"]+)"', result.stderr)
        assert re.match(r"(?:CREATE|ALTER) SERVER " + names[index - 1] + r"\s", failing), failing
        return before, (state, index, failing)
    return before, after["foreignState"]


def guards(context, wrapper):
    role = context["foreignState"]
    session = context["plpgsqlServerSession"]
    yield {"tables": [], "foreignState": role}
    yield {"tables": [], "plpgsqlServerSession": session}
    for database in ("", "a'b", "a\\b", "x" * 64):
        yield {**context, "plpgsqlServerSession": {**session, "database": database}}
    for port in ([None, 0, 65536, "05432"] if wrapper else [0, 65536, "05432"]):
        yield {**context, "plpgsqlServerSession": {**session, "port": port}}
    incomplete = {**role, "roles": []}
    yield {**context, "foreignState": incomplete}
    w, = role["wrappers"]
    callback = {**w, "validator": ["unbound_validator"]}
    yield {**context, "foreignState": {**role, "wrappers": [callback]}}
    yield {**context, "foreignState": {**role, "wrappers": [w, w]}}
    yield {**context, "unexpected": True}


def verify(path, names, sql, schema, kind, expected):
    path.write_text(json.dumps(schema))
    flags = ["--schema", str(path)]
    for tier in ("contract", "checked"):
        result = invoke(["--assurance", tier, *flags], stdin=sql)
        value = json.loads(result.stdout)
        assert "catalogUnchanged" not in value
        if kind == "open":
            status = "valid" if tier == "contract" else "checked"
            assert value["outputColumns"] == [], value
            assert value["externalConditions"] and "staticContract" not in value
        elif kind == "success":
            status = "valid" if tier == "contract" else "checked"
            assert normalize(value["outputForeignState"]) == normalize(expected), value
            assert value["outputColumns"] == []
        else:
            assert "outputForeignState" not in value
            if kind == "failure":
                status = "invalid" if tier == "contract" else "rejected"
                assert value["diagnostic"]["code"] == "postgresql." + expected[0], value
            else:
                status = "unsupported"
                assert value["diagnostic"]["code"] == "plpgsql_dynamic_sql", value
        assert (value["status"], result.returncode) == (status, EXIT_CODES[status]), value
        if kind == "open":
            contract = value["inlineTransition"]["requirements"]
            assert (contract["kind"], contract["stage"], contract["targets"]) == (
                "server-commands", "inline-execution", names)
            assert contract["conditions"] and contract["obligations"]
        else:
            assert "staticContract" not in value, value
        if kind in {"failure", "success"}:
            trace = value["serverCommands"]
            failure = expected[1] if kind == "failure" else None
            assert trace["stage"] == "inline-execution" and value["externalConditions"]
            assert trace["failedAt"] == failure
            assert trace["attempted"] == len(trace["sql"]) == (failure or len(names))
            assert trace["completed"] == (failure - 1 if failure else len(names))
            if failure:
                assert trace["sql"][-1] == expected[2]
            for name, command in zip(names, trace["sql"]):
                assert re.match(r"(?:CREATE|ALTER) SERVER " + name + r"\s", command), command
        else:
            assert "serverCommands" not in value
        if tier == "contract":
            body = value
    typed = invoke(["--postgres-typed", *flags], stdin=sql)
    assert typed.returncode == 0
    entry, = json.loads(typed.stdout)["statements"]
    compilation = entry["static"]["inlineCompilation"]
    assert (compilation["stage"], compilation["status"]) == ("plpgsql-inline-compilation", "valid")
    assert entry["static"] == {**body, "inlineCompilation": compilation}, entry


def exercise(pg, path):
    assert native(pg, "SHOW server_version_num") == "160015"
    assert native(pg, "SELECT count(*) FROM pg_foreign_data_wrapper") == "0"
    calls = controls = 0
    for wrapper, names, raw, printed in programs():
        for sql in (raw, printed):
            verify(path, names, sql, {"tables": []}, "open", None)
            controls += 1
            for seed, restricted, state, index in trials(wrapper, names):
                before, observed = observe(pg, sql, seed, restricted, state, index, names)
                verify(path, names, sql, before, "failure" if state else "success", observed)
                calls += 1
                if not state:
                    good = before
                    if not wrapper:
                        session = {**good["plpgsqlServerSession"], "port": None}
                        verify(path, names, sql, {**good, "plpgsqlServerSession": session}, "success", observed)
                        controls += 1
                    for context in guards(good, wrapper):
                        verify(path, names, sql, context, "guard", None)
                        controls += 1
        # Mutations go only through the checker. No extension commands are run.
        for changed in (raw.replace("current_database()", "current_schema()"),
                        raw.replace("dbname '", "service '")):
            assert changed != raw
            for sql in (changed, canonical(changed)):
                for context in (good, {"tables": []}):
                    verify(path, names, sql, context, "guard", None)
                    controls += 1
    assert calls == 36
    return calls, controls


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as directory:
        calls, controls = exercise(pg, Path(directory) / "schema.json")
    print(f"Checked four PL/pgSQL server programs, {calls} native outcomes and {controls} controls.")


if __name__ == "__main__":
    main()
