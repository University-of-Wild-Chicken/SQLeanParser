#!/usr/bin/env python3
"""Check supplied PREPARE and temporary-view inputs in an isolated PostgreSQL 16.15 backend."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_embedded_statement_shapes_cli import PAIRS, sources
from check_initial_routine_options_cli import assurance, typed
from check_postgresql_cli import connection, sql_literal
from check_postgresql_grammar_cli import require
from check_procedure_call_cli import native
from plpgsql_dynamic_context import command_caller


VIEWS = {"describe_sql", "observe", "frame_observe", "inspect_sql"}
PHASES = {"values_stages", "subquery_stage"}
FLAGS = {"set_stage", "cte_stage"}
PREPARED = "prepared-statement"
VIEW = "temporary-view"


def spellings(binary):
    rows = list(sources())
    pairs = [(q, typed(binary, q)["canonical"]) for q, _ in rows]
    require(sha256(json.dumps(pairs, separators=(",", ":")).encode()).hexdigest() == PAIRS, "changed declarations")
    return [(re.match(r"CREATE FUNCTION pg_temp\.(\w+)\(", source).group(1), pair)
            for (source, kind), pair in zip(rows, pairs, strict=True) if kind == "routine"]


def inputs(name):
    env = dict(tables=[], plpgsqlInitialCatalog=True, plpgsqlCommandText="SELECT 3 AS a")
    if name == "frame_observe":
        env["plpgsqlCommandText"] = "SELECT 1 AS id, 3 AS val"
    if name in FLAGS:
        for flag in [True, False]:
            yield {**env, "plpgsqlCommandSecondArgument": flag}
    elif name == "sort_analysis":
        yield {**env, "plpgsqlCommandSecondArgument": ""}
        yield {**env, "plpgsqlCommandSecondArgument": "(integer)", "plpgsqlCommandText": "SELECT $1 AS a"}
    else:
        yield env


def call(pg, name, sql, env):
    args = [sql_literal(env["plpgsqlCommandText"])]
    if "plpgsqlCommandSecondArgument" in env:
        extra = env["plpgsqlCommandSecondArgument"]
        args.append(str(extra).lower() if isinstance(extra, bool) else sql_literal(extra))
    command = ("BEGIN; SET LOCAL check_function_bodies = on; " + sql.rstrip(";") +
               "; SELECT pg_temp." + name + "(" + ", ".join(args) + ");" +
               "SELECT count(*) FROM pg_prepared_statements;" +
               "SELECT count(*) FROM pg_class WHERE relnamespace=pg_my_temp_schema() AND relkind='v'; ROLLBACK;")
    result, plans, views = native(pg, command).splitlines()
    require((plans, views) == ("0","0"), (name, result, plans, views))
    if name in PHASES:
        require(json.loads(result) == dict(prepare="00000", plan="00000", execute="00000"), (name, result))
    elif name == "describe_sql":
        require(result == "00000|integer", result)
    elif name == "observe" and "PREPARE observed" in sql:
        require(json.loads(result) == ["00000", "a", "integer", "00000", "3"], result)
    elif name == "observe":
        require(json.loads(result) == ["00000", "a", "integer", None, "00000", "3"], result)
    elif name == "frame_observe":
        require(json.loads(result) == ["00000", "val", "integer", None, "00000", [3]], result)
    elif name == "inspect_sql":
        expected = [dict(name="a", type="integer", nullable=True, collation=None)]
        require(json.loads(result) == ["00000", expected, "00000", [{"a":3}]], result)
    else:
        require(result == "00000", (name, result))


def conditional(name, answer):
    # The bootstrap examples cover both flag branches and the optional
    # parameter declaration. They do not determine a particular caller.
    first = list(inputs(name))
    examples = first + [dict(x, plpgsqlCommandText=x["plpgsqlCommandText"].replace("3 AS", "7 AS"))
                        for x in first if "3 AS" in x["plpgsqlCommandText"]]
    pending = command_caller(answer)
    plan = pending["staticContract"]
    view = name in VIEWS
    require(answer["commandContext"]["bindings"] == examples
            and plan["rule"] == ("view" if view else "prepare")
            and plan["specialization"] == dict(routine=name, schema="pg_temp",
                binding=VIEW if view else PREPARED, initialCatalog=True, callerSupplied=False), (name, plan))
    details = plan["derivation"]
    if view:
        require(details["cleanup"] == "drop-view" and details["temporaryViewName"], details)
    else:
        require(details["cleanup"] == "deallocate" and details["preparedName"]
                and details["checksExecute"] == (name in PHASES | FLAGS)
                and details["checksExplain"] == (name in PHASES), details)
    require(pending["status"] == "unsupported" and "dynamicCommandBinding" not in pending, pending)


def check(binary, path, sql, env, name=None):
    from check_plpgsql_creation_actions_cli import check_registration

    path.write_text(json.dumps(env))
    for tier in ("contract","checked"):
        answer = assurance(binary, sql, tier, path)
        check_registration(binary, env, sql, answer["creationAssurance"])
        if tier == "contract":
            script = json.loads(subprocess.check_output(
                [binary, "--postgres-typed", "--schema", path], input=sql, text=True, timeout=30))
            item, = script["statements"]
            body = {k: v for k, v in answer.items() if k != "creationAssurance"}
            require(item["static"] == dict(answer["creationAssurance"], bodyAssurance=body),
                    (env, item["static"], answer))
        if name is None:
            require(answer["status"] == "unsupported" and "dynamicCommandBinding" not in answer, (sql, env, answer))
            continue
        if env == {"tables": []}:
            conditional(name, answer)
            continue
        binding = VIEW if name in VIEWS else PREPARED
        require(answer["dynamicCommandBinding"] == binding and answer["stage"] == "plpgsql-body" and
                answer["status"] == ("valid" if tier == "contract" else "checked") and
                answer["creationAssurance"]["status"] == "unsupported" and answer["externalConditions"],
                (sql, env, answer))
        if binding == VIEW:
            require(answer["temporaryViewName"] and answer["viewColumnCount"] == (2 if name == "frame_observe" else 1),
                    (name, answer))
        else:
            require(answer["preparedName"] and answer["checksExecute"] == (name in PHASES | FLAGS)
                    and answer["checksExplain"] == (name in PHASES), (name, answer))


def guards(pairs):
    source = {name: pair[0] for name, pair in pairs}
    for name, before, after in [
        ("set_stage", "EXECUTE set_probe", "EXECUTE unknown_plan"),
        ("set_stage", "name='set_probe'", "name='other'"),
        ("set_stage", "DEALLOCATE set_probe", "DEALLOCATE other"),
        ("values_stages", "EXPLAIN ", "EXPLAIN ANALYZE "),
        ("values_stages", "RETURN observed", "RETURN NULL"),
        ("frame_observe", "ORDER BY id", "ORDER BY other"),
        ("frame_observe", "attnum=2", "attnum=3"),
        ("describe_sql", "DROP VIEW probe", "DROP VIEW different"),
        ("inspect_sql", "pg_temp.observed", "pg_temp.other"),
        ("inspect_sql", "attcollation", "attrelid"),
    ]:
        item = source[name]
        require(before in item, (name,before))
        yield item.replace(before, after), next(inputs(name))
    for name, patch in [
        ("frame_observe", {"plpgsqlCommandText":"SELECT 3 AS val"}),
        ("frame_observe", {"plpgsqlCommandText":"SELECT 3 AS val, 4 AS id"}),
        ("inspect_sql", {"plpgsqlCommandText":"SELECT 1 AS t"}),
        ("inspect_sql", {"plpgsqlCommandText":"SELECT 1 AS a, 2 AS a"}),
        ("describe_sql", {"plpgsqlInitialCatalog":False}),
        ("describe_sql", {"plpgsqlCommandText":"SELECT 1 FROM missing"}),
        ("set_stage", {"plpgsqlCommandSecondArgument":"true"}),
        ("sort_analysis", {"plpgsqlCommandSecondArgument":True}),
        ("subquery_stage", {"plpgsqlCommandText":"SELECT 1; SELECT 2"}),
        ("values_stages", {"plpgsqlCommandText":"SELECT $1"}),
        ("values_stages", {"preparedState":[]}),
    ]:
        yield source[name], {**next(inputs(name)), **patch}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    pairs = spellings(args.binary)
    require(len(pairs) == 15, "expected 15 helpers")
    with TemporaryDirectory() as tmp, connection(args) as pg:
        require(native(pg, "SHOW server_version_num") == "160015", "expected PostgreSQL 16.15")
        path = Path(tmp)/"context.json"
        for name, pair in pairs:
            for form in pair:
                for env in inputs(name):
                    check(args.binary, path, form, env, name)
                    vector = [env["plpgsqlCommandText"]]
                    if "plpgsqlCommandSecondArgument" in env:
                        vector.append(env["plpgsqlCommandSecondArgument"])
                    actual = {"tables": [], "plpgsqlInitialCatalog": True,
                              "routineInvocationArguments": vector}
                    check(args.binary, path, form, actual, name)
                    check(args.binary, path, form, {**actual, "plpgsqlCommandText": "SELECT 2 AS b"})
                    check(args.binary, path, form, {**actual, "routineInvocationNulls": [True] * len(vector)})
                    call(pg, name, form, env)
                check(args.binary, path, form, {"tables":[]}, name)
        for sql, env in guards(pairs):
            check(args.binary, path, sql, env)
    print("Passed 15 PL/pgSQL session helpers in 18 paired invocation environments, plus 21 boundary controls.")


if __name__ == "__main__":
    main()
