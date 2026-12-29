#!/usr/bin/env python3
"""Compare inferred dynamic PREPARE signatures and handled errors on PostgreSQL 16.15."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg

from check_array_types_cli import parameter_modifier_cases
from check_assurance_cli import EXE
from check_dynamic_obligations_cli import pairs
from check_initial_database_transitions_cli import local_cluster
from check_interval_fields_cli import parameter_cases
from check_plpgsql_session_commands_cli import FLAGS, PHASES
from check_plpgsql_session_failures_cli import environment, observe
from check_polymorphic_obligations_cli import typed
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_prepared_cli import INFERRED, REPEATED, UNTYPED
from check_sql_polymorphic_families_cli import assurance
from plpgsql_dynamic_context import command_caller

INPUTS = "035903b35d9d4879e5259c5c9e2259dadc587a1e9b75439aa7afa638389c2639"
NATIVE = "5a42754d7a18f3cb819a82d2c899760606041479a486ab619b09312b2c50e338"

# Queries from the existing prepared-statement and typmod tests use the
# helper's SQL argument as written, including trailing semicolons.
FIXTURES = [q.split(" AS ", 1)[1] for q in (UNTYPED, REPEATED)]
FIXTURES += [c["sql"] for c in parameter_modifier_cases() + parameter_cases() if "CAST(" in c["sql"]]
COMMON = [
    *FIXTURES, "SELECT $1::int AS a, $1", "SELECT $2::int AS i, $1::text, $2::bigint",
    "SELECT $1::int + $1", "SELECT 42 + $1", "SELECT $1 = 7", "SELECT 9 < $1",
    "SELECT $1 + 2147483648", "SELECT NOT $1", "SELECT true AND $1",
    "SELECT 1 WHERE $1", "SELECT 1 WHERE $1 = 23", "SELECT $1::text WHERE $2",
    "SELECT $2::int", "SELECT $3::numeric, $1::int, $3",
    "VALUES ($1::int), ($1)", "VALUES ($2::bool,$1::uuid), ($2,$1)",
    "VALUES ($3::text, $2::int)", "VALUES ($1 + 5), ($1)",
]
TYPES = [
    "boolean", "smallint", "bigint", "real", "double precision", "uuid", "json", "jsonb",
    "bytea", "name", "date", "time(3)", "timestamp(5) with time zone", "varbit(4)",
    "uuid[]", "integer[]", "date[]", "real[]", "int ARRAY[3]", "timestamp(4)[]",
]
MORE = [("SELECT $1::" + t + " AS val") for t in TYPES] + [
    "SELECT $1::int::text", "SELECT $1::bigint, $1::int, $1::numeric(5,1)",
    "SELECT $1::integer * 3, $1 IS NOT NULL", "SELECT $1::bool, $1 OR false",
    "SELECT $1::int, $2::int, $1+$2 AS n", "SELECT $1::integer WHERE $1>0",
    "SELECT $1::date, $2::date, $1 = $2", "SELECT $1::int + 1 WHERE $2 AND true",
    "SELECT $1::text, $1::integer", "SELECT $1::int + 1, $1 + 2",
]
DECLARED = [
    (INFERRED.split(" AS ", 1)[1], "(int)"),
    ("SELECT $2::int, $1::text", "(bigint)"),
    ("SELECT $1, $3::int", "(int)"),
    ("SELECT $2::uuid, $1, $3::int", "(boolean)"),
    ("SELECT $1, $2, $3::date", "(integer, text)"),
    ("SELECT $1::int, $2::text, $3::int", "(bigint, integer)"),
]


def command(db, sql):
    try:
        with db.transaction():
            db.execute(sql, prepare=False)
        return "00000"
    except psycopg.Error as exc:
        return exc.sqlstate


def analyze(db, name, values):
    query = values[0]
    declaration = values[1] if name == "sort_analysis" else ""
    run = name in PHASES or (name in FLAGS and values[1])
    stage = command(db, "PREPARE inspected" + declaration + " AS " + query)
    desc = dict(prepare=stage, plan=None, execute=None, parameterTypes=None, outputTypes=None,
                missingParameter=None, deallocate=None)
    if stage == "42P18":
        supplied = declaration.count(",") + 1 if declaration else 0
        indexes = set(range(1, supplied + 1)) | {int(x) for x in re.findall(r"\$(\d+)", query)}
        desc["missingParameter"] = next(n for n in range(1, max(indexes)) if n not in indexes)
    else:
        require(stage == "00000", (name, values, stage))
        probe = db.pgconn.describe_prepared(b"inspected")
        require(probe.status == psycopg.pq.ExecStatus.COMMAND_OK, probe.error_message)
        params, = db.execute("""SELECT ARRAY(SELECT t::text FROM unnest(parameter_types) t)
            FROM pg_prepared_statements WHERE name='inspected'""", prepare=False).fetchone()
        desc["parameterTypes"] = params
        desc["outputTypes"] = [db.execute("SELECT format_type(%s::oid,%s::int4)",
            [probe.ftype(i), probe.fmod(i)], prepare=False).fetchone()[0] for i in range(probe.nfields)]
        if name in PHASES:
            desc["plan"] = command(db, "EXPLAIN " + query)
            require(desc["plan"] == "42P02", (query, desc))
        if run:
            desc["execute"] = command(db, "EXECUTE inspected")
            require(desc["execute"] == "42601", (query, desc))
        desc["deallocate"] = "handler" if run and name not in PHASES else "normal"
        db.execute("DEALLOCATE inspected", prepare=False)
    desc["returned"] = ({k: desc[k] for k in ("prepare", "plan", "execute")} if name in PHASES
                        else desc["execute"] or stage)
    return desc


def samples(binary):
    programs = [(name, forms) for name, kind, forms, _ in pairs(binary) if kind == "prepare"]
    require(len(programs) == 11, "changed wrapper population")
    for name, forms in programs:
        for i, q in enumerate(COMMON):
            for extra in ([[True], [False]] if name in FLAGS else [[""]] if name == "sort_analysis" else [[]]):
                args = [q, *extra]
                yield name, forms, args, environment(args, i % 2 == 0)
        if name == "sort_analysis":
            for i, args in enumerate(DECLARED):
                yield name, forms, list(args), environment(args, i % 2 == 0)
        if name == "values_stages":
            for i, q in enumerate(MORE):
                yield name, forms, [q], environment([q], i % 2 == 0)


def compare(args, path, forms, env, expected):
    path.write_text(json.dumps(env))
    plan = re.search(r"'PREPARE (\w+)", forms[0])[1]
    for form in forms:
        for tier, status, evidence in [("contract", "valid", "declarative-derivation"),
                                       ("checked", "checked", "checker-acceptance")]:
            body = assurance(args.binary, form, tier, path)
            require(body.pop("creationAssurance")["status"] == "unsupported"
                    and body["stage"] == "plpgsql-body", (form, env, body))
            if args.baseline:
                require(body["status"] == "unsupported" and body["diagnostic"]["code"] == "plpgsql_dynamic_sql"
                        and "preparedParameters" not in body, (form, env, body))
            else:
                require(body["status"] == status and body["evidence"] == evidence and body["externalConditions"]
                        and body.get("dynamicCommandBinding") == "prepared-statement"
                        and body.get("preparedName") == plan and body.get("preparedParameters") == expected,
                        (form, env, expected, body))
            if tier == "contract":
                require(typed(args.binary, form, path)["static"]["bodyAssurance"] == body, (form, env, body))


def controls(binary, path, population, baseline=False):
    progs = {name: forms[0] for name, forms, *_ in population}
    q = "SELECT $1::int"
    env = environment([q], False)
    f = progs["values_stages"]
    bad = [
        {}, dict(plpgsqlInitialCatalog=False), dict(env, plpgsqlInitialCatalog=False),
        dict(env, routineInvocationNulls=[True]), dict(env, routineInvocationArguments=[]),
        dict(env, plpgsqlCommandText="SELECT $1::text"), dict(env, preparedState=[]),
    ]
    probes = [(f, {"tables": [], **e}) for e in bad]
    for text in ["SELECT $1", "SELECT $1, $1::int", "SELECT $1 IS NULL", "SELECT $1 + $2",
                 "SELECT $1::int FROM missing", "SELECT $1::int; SELECT 1",
                 "SELECT $0::int", "SELECT $257::int", "SELECT $1::not_a_type"]:
        probes.append((f, environment([text], True)))
    for before, after in [("EXPLAIN ", "EXPLAIN ANALYZE "), ("RETURN observed", "RETURN NULL"),
                          ("DEALLOCATE values_guard", "DEALLOCATE wrong")]:
        require(before in f, before)
        probes.append((f.replace(before, after), env))
    for before, after in [("IF execute_it", "IF NOT execute_it"), ("name='set_probe'", "name='wrong'"),
                          ("EXECUTE set_probe", "EXECUTE wrong"), ("result := SQLSTATE", "result := NULL")]:
        g = progs["set_stage"]
        require(before in g, before)
        probes.append((g.replace(before, after), environment([q, True], True)))
    for form, data in probes:
        path.write_text(json.dumps(data))
        doc = assurance(binary, form, "contract", path)
        if not baseline and form == f and data == {"tables": []}:
            # Two checked commands establish conditional entry. Neither
            # supplies the missing caller or infers its prepared parameters.
            registration = doc["creationAssurance"]
            require(registration["status"] == "valid" and registration["stage"] == "plpgsql-creation"
                    and "preparedParameters" not in doc and doc["commandContext"]["rule"] == "prepare"
                    and doc["commandContext"]["bindings"] == [
                        dict(tables=[], plpgsqlInitialCatalog=True, plpgsqlCommandText=f"SELECT {n} AS a")
                        for n in (3, 7)], doc)
            doc = command_caller(doc)
            require(doc["staticContract"]["specialization"] == dict(
                binding="prepared-statement", callerSupplied=False, initialCatalog=True,
                routine="values_stages", schema="pg_temp"), doc)
        require(doc["status"] == "unsupported" and "preparedParameters" not in doc, (form, data, doc))
    return len(probes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    population = list(samples(args.binary))
    keys = {(forms[1], tuple(values)) for _, forms, values, _ in population}
    require(len(population) == len(keys), "duplicate call")
    inputs = digest(encoded(population))
    print("Prepared input", len(population), inputs)
    require(len(keys) == 413 and inputs == INPUTS, "invocation inputs changed")
    observations, counts = [], Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "parameters.json"
        for name, forms, values, env in population:
            expected = analyze(db, name, values)
            for form in forms:
                returned = observe(db, form, name, values)
                require(returned == expected["returned"], (name, values, returned, expected))
            compare(args, path, forms, env, expected)
            observations.append((forms, values, expected))
            counts[expected["prepare"], expected["plan"] or "-", expected["execute"] or "-"] += 1
        held = controls(args.binary, path, population, args.baseline)
    native = digest(encoded(observations))
    print("PL/pgSQL prepared parameters", len(population), dict(sorted(counts.items())), "guards", held, native)
    require(native == NATIVE and held == 23, "changed PostgreSQL observations")


if __name__ == "__main__":
    main()
