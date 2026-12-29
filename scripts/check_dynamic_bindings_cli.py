#!/usr/bin/env python3
"""Replay caller-selected PL/pgSQL command families and check failure isolation."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_dynamic_entry_cli import declarations, native, valid
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance, typed
from check_plpgsql_session_commands_cli import FLAGS, PHASES
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import COMMIT, require
from plpgsql_dynamic_context import command_caller


def request(commands):
    return dict(tables=[], plpgsqlCommandBindings=commands)


def environments(name, rule):
    for value in (29, 11):
        env = dict(tables=[], plpgsqlCommandText=f"SELECT {value} AS a")
        if rule in ("prepare", "view", "stock-probe"):
            env["plpgsqlInitialCatalog"] = True
        if name == "frame_observe":
            env["plpgsqlCommandText"] = f"SELECT 6 AS id, {value} AS val"
        elif name in FLAGS:
            env["plpgsqlCommandSecondArgument"] = value == 11
        elif name == "sort_analysis":
            env.update(plpgsqlCommandText="SELECT $2 AS a", plpgsqlCommandSecondArgument="(text, integer)")
            if value == 11:
                env.update(plpgsqlCommandText="SELECT $1 AS a", plpgsqlCommandSecondArgument="(bigint)")
        elif rule == "jsonb-capture":
            env["plpgsqlCommandText"] = f"SELECT true AS ok, {value} AS n"
        elif rule == "discard":
            env["plpgsqlCommandText"] = f"SELECT {value} + 2 AS x"
        yield env


def expected(sql, name, rule, n):
    if name == "test_tag":
        return "42704"
    if name == "inspect_foreign":
        return ["00000", []]
    if rule == "jsonb-capture":
        return {"sqlstate": "00000", "rows": [dict(ok=True, n=n)]}
    if name in PHASES:
        return dict(prepare="00000", plan="00000", execute="00000")
    if rule != "view":
        return "00000"
    if name == "describe_sql":
        return "00000|integer"
    if name == "frame_observe":
        return ["00000", "val", "integer", None, "00000", [n]]
    if name == "inspect_sql":
        return ["00000", [dict(name="a", type="integer", nullable=True, collation=None)], "00000", [dict(a=n)]]
    if "PREPARE observed" in sql:
        return ["00000", "a", "integer", "00000", str(n)]
    return ["00000", "a", "integer", None, "00000", str(n)]


def script(binary, path, sql):
    result = subprocess.run([binary, "--postgres-typed", "--schema", path], input=sql, text=True,
                            capture_output=True, timeout=30, check=True)
    require(not result.stderr, result.stderr)
    return [i["static"] for i in json.loads(result.stdout)["statements"]]


def check(binary, path, sql, doc, admitted):
    path.write_text(json.dumps(doc))
    for tier in ("contract", "checked"):
        result = assurance(binary, sql, tier, path)
        creation = result.pop("creationAssurance")
        require(creation["status"] == "unsupported" and creation["stage"] == "plpgsql-creation", creation)
        if tier == "contract":
            only, = script(binary, path, sql)
            require(only == dict(creation, bodyAssurance=result), (doc, only, result))
        if admitted:
            valid(result, tier)
            command_caller(result, doc["plpgsqlCommandBindings"])
        else:
            require(result["status"] == "unsupported" and result["evidence"] == "none" and
                    result["diagnostic"]["code"] == "plpgsql_command_bindings" and
                    "commandContext" not in result, (doc, result))


def controls(binary, path, selected):
    sql = selected[0][2][0]
    one, two = environments("observe", "discard")
    bad = dict(one, plpgsqlCommandText="SELECT $1")
    checks = [
        request([]), request(None), request([None]), request([bad, two]), request([one, bad]),
        request([one, bad, two]), request([one, dict(two, tables=[dict(name="t", columns=[])])]),
        request([dict(one, plpgsqlCommandText="SELECT 1; SELECT 2")]),
        request([dict(one, plpgsqlCommandText=15)]), request([dict(one, unknown=True)]),
        dict(request([one]), plpgsqlCommandText="SELECT 3 AS a"), dict(request([one]), rawModeVariables=[]),
    ]
    for doc in checks:
        check(binary, path, sql, doc, False)
    for commands in ([two], [two, one, two]):
        check(binary, path, sql, request(commands), True)
    # Success on a preceding statement cannot discharge the following request.
    path.write_text(json.dumps(dict(statementContexts=[request([two]), request([two, bad])])))
    first, second = script(binary, path, sql.rstrip().rstrip(";") + ";\n" + sql)
    command_caller(first["bodyAssurance"], [two])
    require(second["bodyAssurance"]["diagnostic"]["code"] == "plpgsql_command_bindings", second)
    return len(checks) + 3


def installations(binary, path, db):
    """Vary the function, input name and namespace independently of the frozen sample."""
    commands = [dict(tables=[], plpgsqlCommandText=q) for q in
                ("SELECT 9 * 4 AS cost", "SELECT 4::int AS a", "SELECT 'a'::text AS label")]
    sites = {"": "public", "public.": "public", "pg_temp.": "temporary",
             "enum_test.": "supplied-schema", "pg_forbidden.": None, "pg_catalog.": None}
    for prefix, site in sites.items():
        schema = prefix.rstrip(".") or "public"
        src = f"""CREATE FUNCTION {prefix}sqlean_report_state(query_text text) RETURNS text
                  LANGUAGE plpgsql AS $$
                  BEGIN EXECUTE query_text; RETURN '00000';
                  EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE;
                  END $$"""
        original = typed(binary, src)
        canonical = original["canonical"]
        require(original["ast"] == typed(binary, canonical)["ast"], prefix)
        for sql in (src, canonical):
            check(binary, path, sql, request(commands), site is not None)
            for tier in ("contract", "checked"):
                initial = assurance(binary, sql, tier)
                if site is None:
                    require(initial["status"] == "unsupported" and "commandContext" not in initial, initial)
                    continue
                command_caller(initial)
                for answer in (initial, assurance(binary, sql, tier, path)):
                    ctx = answer["commandContext"]
                    require(ctx["installation"] == site and ctx["schema"] == schema, ctx)
                creation = initial["creationAssurance"]
                if site == "supplied-schema":
                    require(creation["diagnostic"]["code"] == "postgresql.3F000", creation)
                else:
                    require(creation["status"] == ("valid" if tier == "contract" else "checked"), creation)
            if site is not None:
                for env in commands:
                    result = native(db, sql, schema, "sqlean_report_state", env)
                    require(result == "00000", (prefix, env, result))
    return sites


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    inputs = (args.binary, args.local_bin / "postgres")
    hashes = [digest(p.read_bytes()) for p in inputs]
    selected = declarations(args.binary)
    rows = []
    counts = Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "bindings.json"
        extra = controls(args.binary, path, selected)
        sites = installations(args.binary, path, db)
        for literal, pos, forms, name, rule in selected:
            schema = "enum_test" if "enum_test.observe" in forms[0] else "pg_temp"
            envs = list(environments(name, rule))
            # The last substitution may not be silently skipped.
            bad = dict(envs[1], plpgsqlCommandText="SELECT definitely_missing_entry_column")
            answers = [expected(forms[0], name, rule, n) for n in (29, 11)]
            for sql in forms:
                check(args.binary, path, sql, request(envs), True)
                check(args.binary, path, sql, request([*envs, bad]), False)
                for env, answer in zip(envs, answers, strict=True):
                    found = native(db, sql, schema, name, env)
                    if rule == "view" and name != "describe_sql":
                        found = json.loads(found)
                    require(encoded(found) == encoded(answer), (name, env, found, answer))
            rows.append(dict(sqlSha256=literal, position=pos, bindings=envs, native=answers))
            counts[rule] += 1
    require(counts == {"discard": 17, "jsonb-capture": 2, "stock-probe": 2, "prepare": 10, "view": 5}, counts)
    require(hashes == [digest(p.read_bytes()) for p in inputs], "replay inputs changed")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in inputs}, "refusing to overwrite inputs")
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        report = dict(parserSha256=hashes[0], postgresSha256=hashes[1], postgresCommit=COMMIT, serverVersion=160015,
                      rules=counts, controls=extra, installations=sites, pairs=rows)
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("Checked 36 explicit families, 72 paired native inputs, 36 incomplete families,",
          extra, "controls and", len(sites), "namespace cases")


if __name__ == "__main__":
    main()
