#!/usr/bin/env python3
"""Observe failed first commands and exception returns on installed PL/pgSQL functions."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_dynamic_obligations_cli import pairs
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_session_commands_cli import FLAGS, PHASES, check as check_command
from check_polymorphic_obligations_cli import typed
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance

PIN = "eaee77a0f78db36e5b7d23dc97bd63d402a782f4bc492832bbde4cce534c55c0"

# The database receives only the reviewed declarations and these fixed
# argument values. The SQLSTATE belongs to the command, not the caller.
QUERIES = [
    (None, "22004"),
    ("", "42601"),
    ("SELECT (", "42601"),
    ("SELECT missing, (", "42601"),
    ("SELECT 'bad'::int", "22P02"),
    ("SELECT '0b102'::int4 + 2", "22P02"),
    ("SELECT '9223372036854775808'::bigint", "22003"),
    ("SELECT '32768'::smallint IS NULL", "22003"),
    ("SELECT 'nonsense'::boolean", "22P02"),
    ("SELECT 'no'::uuid", "22P02"),
    ("SELECT 'broken'::jsonb", "22P02"),
    ("SELECT missing", "42703"),
    ("SELECT 1/0, 'no'::int WHERE false", "22P02"),
    ("SELECT (1/0) + '32768'::int2", "22003"),
    ("SELECT missing + '32768'::smallint", "42703"),
    ("SELECT 'bad'::integer, missing", "22P02"),
    ("SELECT 1/0 WHERE 123", "42804"),
    ("SELECT 1 WHERE false AND 'bad'", "22P02"),
    ("SELECT true OR 1", "42804"),
    ("SELECT 1 WHERE 'no'::text", "42804"),
    ("VALUES (1/0),('oops'::int)", "22P02"),
    ("VALUES (1, '32768'::smallint),(missing, 3)", "22003"),
    ("SELECT ';'::int;", "22P02"),
    ("SELECT 'bad'::int; SELECT (", "42601"),
]


def samples(name):
    for i, (query, code) in enumerate(QUERIES):
        extra = []
        if name in FLAGS:
            extra = [i % 3 == 0]
        if name == "sort_analysis":
            extra = ["(integer)" if i % 2 else ""]
        yield [query, *extra], code
    if name == "sort_analysis":
        yield ["SELECT 1", None], "22004"
        yield ["SELECT 1", "(integer,)"], "42601"
    if name in FLAGS:
        yield ["SELECT 'bad'::int", None], "22P02"


def environment(values, named):
    env = dict(tables=[], plpgsqlInitialCatalog=True)
    if named and None not in values:
        env["plpgsqlCommandText"] = values[0]
        if len(values) == 2:
            env["plpgsqlCommandSecondArgument"] = values[1]
    else:
        env.update(routineInvocationArguments=values, routineInvocationNulls=[x is None for x in values])
    return env


def observe(db, form, name, values):
    with db.transaction(force_rollback=True):
        db.execute(form, prepare=False)
        slots = ",".join(["%s"] * len(values))
        result, = db.execute(f"SELECT pg_temp.{name}({slots})", values, prepare=False).fetchone()
        empty, = db.execute("""
            SELECT NOT EXISTS(TABLE pg_prepared_statements)
               AND NOT EXISTS(SELECT FROM pg_class WHERE relnamespace = pg_my_temp_schema())
        """).fetchone()
        require(empty, (form, values, "unexpected session object"))
        return result


def expected(name, form, state):
    first = re.search(r"'(PREPARE|CREATE TEMP VIEW) (\w+)", form)
    require(first, form)
    if name in PHASES:
        returned = dict(prepare=state, plan=None, execute=None)
    elif name in {"observe", "inspect_sql", "frame_observe"}:
        returned = json.dumps([state])
    else:
        returned = state
    stage = {"42601": "parse", "22004": "argument"}.get(state, "analysis")
    return dict(command=first[1], name=first[2], stage=stage, commandState=state, returned=returned)


def compare(args, path, forms, kind, env, exp):
    path.write_text(json.dumps(env))
    for form in forms:
        for tier, status, evidence in [("contract", "valid", "declarative-derivation"),
                                       ("checked", "checked", "checker-acceptance")]:
            doc = assurance(args.binary, form, tier, path)
            require(doc.pop("creationAssurance")["status"] == "unsupported"
                    and doc["stage"] == "plpgsql-body", (form, env, doc))
            if args.baseline:
                require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "plpgsql_dynamic_sql"
                        and "sessionFailure" not in doc, (form, env, doc))
                continue
            binding = "temporary-view" if kind == "view" else "prepared-statement"
            require(doc["status"] == status and doc["evidence"] == evidence
                    and doc["externalConditions"] and doc.get("dynamicCommandBinding") == binding
                    and doc.get("sessionFailure") == exp, (form, env, exp, doc))
            if tier == "contract":
                require(typed(args.binary, form, path)["static"]["bodyAssurance"] == doc, (form, env, doc))


def unbound(binary, path, db, forms):
    # The empty catalog checks two successful PREPARE examples. Neither
    # identifies the caller's command or implies an exception return.
    for sql in forms:
        check_command(binary, path, sql, {"tables": []}, "set_analysis")
        body = typed(binary, sql, path)["static"]["bodyAssurance"]
        caller = body["invocationAssurance"]
        require("sessionFailure" not in body and "sessionFailure" not in caller
                and caller["staticContract"]["derivation"]["preparedName"] == "set_probe", (sql, body))
        for binding in body["commandContext"]["bindings"]:
            check_command(binary, path, sql, binding, "set_analysis")
            result = observe(db, sql, "set_analysis", [binding["plpgsqlCommandText"]])
            require(result == "00000", (sql, binding, result))


def controls(binary, path, programs, db, baseline):
    forms = next(pair for name, _, pair in programs if name == "set_analysis")
    form = forms[0]
    base = environment(["SELECT 'x'::int"], False)
    envs = [
        {}, dict(plpgsqlInitialCatalog=False), dict(plpgsqlCommandText=None),
        dict(base, plpgsqlInitialCatalog=False), dict(base, routineInvocationNulls=[True]),
        dict(base, routineInvocationArguments=[True]), dict(base, routineInvocationArguments=[]),
        dict(base, routineInvocationArguments=[None, None], routineInvocationNulls=[True, True]),
        dict(base, plpgsqlCommandText="SELECT 'bad'::int"),
        dict(base, routineInvocationArguments=["SELECT 'x'::int" + chr(0)]),
        dict(base, routineInvocationArguments=[" " * 4097]),
        dict(base, preparedState=[]),
        environment(["SELECT 'x'::int FROM missing_relation"], True),
        environment(["SELECT 1; SELECT 'x'::int"], True),
        environment(["SELECT unknown_call(), 'x'::int"], True),
        environment(["SELECT 'x'::missing_type"], True),
        environment(["SELECT 'x'::int4 LIMIT 0"], True),
        environment(["SELECT $1"], True),
    ]
    for env in envs:
        if not env and not baseline:
            unbound(binary, path, db, forms)
            continue
        path.write_text(json.dumps({"tables": [], **env}))
        doc = assurance(binary, form, "contract", path)
        require(doc["status"] == "unsupported" and "sessionFailure" not in doc, (env, doc))
    for before, after in [("WHEN OTHERS", "WHEN undefined_column"),
                          ("RETURN SQLSTATE", "RETURN 'unrelated'"),
                          ("DEALLOCATE set_probe", "DEALLOCATE other_probe")]:
        altered = form.replace(before, after)
        require(altered != form, before)
        path.write_text(json.dumps(base))
        doc = assurance(binary, altered, "contract", path)
        require(doc["status"] == "unsupported" and "sessionFailure" not in doc, (altered, doc))
    return len(envs) + 3


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    programs = [(name, kind, pair) for name, kind, pair, _ in pairs(args.binary) if kind in {"view", "prepare"}]
    require(len(programs) == len({pair[1] for _, _, pair in programs}) == 16, "changed declaration population")
    observations, seen, counts = [], set(), Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "env.json"
        for name, kind, forms in programs:
            for i, (values, state) in enumerate(samples(name)):
                key = forms[1], tuple(values)
                require(key not in seen, key)
                seen.add(key)
                env = environment(values, i % 2 == 0)
                exp = expected(name, forms[0], state)
                for form in forms:
                    result = observe(db, form, name, values)
                    require(result == exp["returned"], (name, values, result, exp))
                compare(args, path, forms, kind, env, exp)
                observations.append([forms, env, exp])
                counts[exp["command"], state] += 1
        held = controls(args.binary, path, programs, db, args.baseline)
    result = digest(encoded(observations))
    print("PL/pgSQL session failures", len(programs), len(seen), dict(sorted(counts.items())), "guards", held, result)
    require(result == PIN and len(seen) == 388 and held == 21, "changed session failure replay")


if __name__ == "__main__":
    main()
