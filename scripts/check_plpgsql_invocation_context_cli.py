#!/usr/bin/env python3
"""Check dynamic-command families independently of registration and any unknown caller.

Only reviewed CREATE statements and pinned argument tuples run in private,
rollback-only sessions. The enclosing driver scripts are parsed as data.
"""
import argparse
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_cli_literal_contexts import sources
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_dynamic_entry_cli import bindings, expected, native, valid
from check_dynamic_obligations_cli import helpers
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_sql_source_bodies import typed_script
from plpgsql_dynamic_context import command_caller

ARCHIVE = (Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37" /
           "2026-12-27-statement-contexts")
SELECTED = "3bfcf68e60e02456962808b117f24da51ee3a8fcb8981f5f32217be3ad3dd365"
COMMANDS = "33df3f7f22d8ef944b8948e441c3a3b2e79e8bf15d8e8e4008aefdeb24f4a2cf"
FRESH = "f025fcec07447d550d73b6b84e0cc5c8b5d1943d70fcb773d3cda47e92cbc787"
COMPACT = "00880dcfa38f1fa690cba70a9993a5c41ff7398fbee5f3a973f27e6f8650b6ef"
RICH = "f4eebe6efe2a91829b2caf12023a774cdf3ec67b2f03cec067c1903e528089e7"


def declarations(binary):
    with (ARCHIVE / "literal-contexts-deferred.tsv").open() as f:
        rows = [r for r in csv.DictReader(f, delimiter="\t") if r["explicitBodyReason"] == "plpgsql_dynamic_sql"]
    require(len(rows) == 39 and fingerprint(rows) == SELECTED, "unreviewed dynamic entry cohort")
    index = {sha(text): text for text in sources(ARCHIVE / "literal-contexts.tsv")[0]}
    functions = {sql.strip().removesuffix(";").rstrip(): (name, rule) for name, rule, sql in helpers()}
    result = []
    for r in rows:
        query = index[r["sqlSha256"]]
        item = typed_script(binary, query)["statements"][int(r["ordinal"]) - 1]
        source, form = item["source"], item["canonical"]
        require(sha(source) == r["statementSha256"] and sha(form) == r["canonicalSha256"]
                and fingerprint(item["ast"]) == r["astSha256"], ("unreviewed declaration", r))
        definition = item["ast"]["routine"]["definition"]
        if definition["result"] == "procedure":
            name, rule = "p", "procedure-discard"
        else:
            name, rule = functions[source.strip().removesuffix(";").rstrip()]
        require(name == definition["name"], r)
        result.append((r, (source, form), name, rule, definition["schema"] or "public", bindings(name, rule)))
    require(fingerprint([x[-1] for x in result]) == COMMANDS, "unreviewed invocation arguments")
    return result


def prior(row):
    caller = dict(command_caller(row["bodyAssurance"]))
    del caller["staticContract"]
    return dict(row, bodyAssurance=caller)


def inspect(binary, path, data):
    texts = [d[1][i] for i in (0, 1) for d in data]
    stock, compact, richer = [[x["static"] for x in typed(binary, path, texts, schema)]
                              for schema in (None, {"tables": []}, {"tables": [], "rawModeVariables": ["x"]})]
    require(fingerprint(richer) == RICH and fingerprint(list(map(prior, compact))) == COMPACT,
            "changed richer context, compact registration or unresolved caller")
    saved = []
    path.write_text('{"tables":[]}')
    for j, (row, forms, name, rule, schema, environments) in enumerate(data * 2):
        sql = texts[j]
        fresh, model = stock[j], compact[j]
        body = model["bodyAssurance"]
        context = body["commandContext"]
        require(model["status"] == "valid" and model["stage"] == "plpgsql-creation" and
                fresh["bodyAssurance"] == body and fresh["status"] == row["fresh"] and
                context["bindings"] == environments and context["rule"] == rule and context["schema"] == schema,
                (name, context))
        plan = command_caller(body)["staticContract"]
        procedure = rule == "procedure-discard"
        require(plan["specialization"]["routine"] == name and
                plan["routineKind"] == ("procedure" if procedure else "function") and
                (not procedure or plan["resultTypes"] == []), (name, plan))
        saved.append(prior(fresh) if procedure else fresh)
        creation = {k: v for k, v in model.items() if k != "bodyAssurance"}
        for tier in ("contract", "checked"):
            answer = assurance(binary, sql, tier, path)
            registered = answer.pop("creationAssurance")
            valid(answer, tier)
            command_caller(answer)
            require(answer["commandContext"] == context and
                    answer["invocationAssurance"]["staticContract"] == plan, (name, tier))
            if tier == "contract":
                require(registered == creation and answer == body, (name, "direct compact drift"))
            else:
                require(registered["status"] == "checked" and registered["stage"] == "plpgsql-creation"
                        and registered.get("staticContract") == creation.get("staticContract"),
                        (name, "checked registration"))
    require(fingerprint(saved) == FRESH, "changed stock creation, earlier dynamic entry or previous caller")


def procedure_controls(binary, path, forms, environments):
    for text in forms:
        for commands in (environments, [], environments + [dict(tables=[], plpgsqlCommandText="SELECT $1")],
                         [dict(environments[0], plpgsqlInitialCatalog=True)]):
            path.write_text(json.dumps(dict(tables=[], plpgsqlCommandBindings=commands)))
            for tier in ("contract", "checked"):
                row = assurance(binary, text, tier, path)
                if commands == environments:
                    command_caller(row, commands)
                else:
                    require(row["status"] == "unsupported" and "commandContext" not in row
                            and row["diagnostic"]["code"] == "plpgsql_command_bindings", row)
        for argument in (None, environments[0]["plpgsqlCommandText"]):
            path.write_text(json.dumps(dict(tables=[], routineInvocationArguments=[argument])))
            row = assurance(binary, text, "contract", path)
            require("commandContext" not in row and row["dynamicCommandBinding"] == "invocation" and
                    (row["status"] == "valid" if argument else
                     row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql.22004"), row)


def call(db, text, arg):
    import psycopg
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL statement_timeout = '5s'")
        db.execute(text)
        try:
            db.execute("CALL public.p(%s::text)", (arg,))
        except psycopg.Error as exc:
            return exc.sqlstate
        return "00000"


def replay(binary, path, local_bin):
    data = declarations(binary)
    inspect(binary, path, data)
    results = []
    with local_cluster(local_bin) as db:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        for row, forms, name, rule, schema, environments in data:
            observations = []
            if rule == "procedure-discard":
                procedure_controls(binary, path, forms, environments)
                for text in forms:
                    require(call(db, text, None) == "22004", "NULL command must raise null_value_not_allowed")
            for env in environments:
                command = env["plpgsqlCommandText"]
                wanted = expected(name, rule, forms[0], command)
                for text in forms:
                    if rule == "procedure-discard":
                        answer = call(db, text, command)
                    else:
                        answer = native(db, text, schema, name, env)
                        if rule == "view" and name != "describe_sql":
                            answer = json.loads(answer)
                    require(fingerprint(answer) == fingerprint(wanted), (name, env, answer, wanted))
                observations.append(dict(binding=env, observed=wanted))
            results.append(dict(statementSha256=row["statementSha256"], ordinal=int(row["ordinal"]),
                                scriptSha256=row["sqlSha256"], name=name, schema=schema, rule=rule,
                                caller="unsupported", evidence=observations))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    before = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp:
        results = replay(args.binary, Path(tmp) / "schema.json", args.local_bin)
    require(before == sha256(args.binary.read_bytes()).hexdigest(), "parser changed")
    report = dict(postgres=160015, parserSha256=before, declarationsSha256=SELECTED,
                  argumentsSha256=COMMANDS, priorFresh=FRESH, priorCompact=COMPACT, richer=RICH,
                  rules=Counter(row["rule"] for row in results), records=results)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("PASS", len(results), "PL/pgSQL declarations, both forms,",
          sum(len(x["evidence"]) for x in results), "conditional invocations and NULL procedure control")


if __name__ == "__main__":
    main()
