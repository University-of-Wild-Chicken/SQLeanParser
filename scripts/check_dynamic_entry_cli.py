#!/usr/bin/env python3
"""Check PL/pgSQL dynamic entry judgments independently of CREATE and concrete calls."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_dynamic_obligations_cli import BINDING, helpers, supplied
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance, typed
from check_literal_statement_coverage import INDEX, INDEX_SHA256, inputs
from check_plpgsql_session_commands_cli import PHASES
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import COMMIT, require
from check_sql_source_bodies import typed_script

# Include literal identity, statement position, extracted CREATE and rendering.
DECLARATIONS = "157d0a32ee15853340791677d7e78f2d840ae3c4a6f9d7a089c4bbd681e55bd7"
BINDINGS = "2749919bf5a2991d83cfde9c74fb4cac00b9860b719fb603e013e678c3595125"
PRESERVED = "0c9f4a4fbd3d2428d1a9e771f45c387788fce77cc4020da795f7c74bd7f70a3e"
TIERS = {"contract": ("valid", "declarative", "declarative-derivation"),
         "checked": ("checked", "executable", "checker-acceptance")}


def declarations(binary):
    # The enclosing scripts are parsed only. A digest fixes both spellings
    # before any CREATE statements are sent to the private database.
    selected = []
    for row in inputs():
        for pos, (_, _, before) in enumerate(row["previous"]):
            if before == ["unsupported", "plpgsql_dynamic_sql"]:
                item = typed_script(binary, row["sql"])["statements"][pos]
                selected.append((row["id"], pos, item["source"], item["canonical"]))
    require(len(selected) == 36 and digest(encoded(selected)) == DECLARATIONS, "dynamic literal cohort drift")

    def key(sql):
        return sql.strip().removesuffix(";").rstrip()

    reviewed = {key(s): (n, r) for n, r, s in list(helpers())[:36]}
    require(len(reviewed) == 36 and set(reviewed) == {key(s) for _, _, s, _ in selected},
            "dynamic helpers differ from the frozen literals")
    return [(literal, pos, (source, canonical), *reviewed[key(source)])
            for literal, pos, source, canonical in selected]


def bindings(name, rule):
    first = list(supplied(name, rule))
    changed = {"SELECT 3 AS a": "SELECT 7 AS a", "SELECT 1 AS id, 3 AS val": "SELECT 1 AS id, 7 AS val"}
    second = [dict(e, plpgsqlCommandText=changed[e["plpgsqlCommandText"]])
              for e in first if e["plpgsqlCommandText"] in changed]
    return first + second


def valid(body, tier):
    require((body["status"], body["assurance"], body["evidence"]) == TIERS[tier]
            and body["stage"] == "plpgsql-body" and body["profile"] == "sqlean-pg16-routine-body-v0.1"
            and body["externalConditions"] and "diagnostic" not in body, (tier, body))


def inspect(args, path, forms, name, rule, context):
    path.write_text('{"tables":[]}')
    items = [typed(args.binary, sql) for sql in forms]
    require(items[0]["ast"] == items[1]["ast"] and all(x["canonical"] == forms[1] for x in items),
            ("changed typed tree", name))
    saved = []
    for sql, item in zip(forms, items, strict=True):
        creation = dict(item["static"])
        body = creation.pop("bodyAssurance")
        pending = body if args.baseline else body["invocationAssurance"]
        proof = pending["staticContract"]
        require(pending["status"] == "unsupported" and pending["diagnostic"]["code"] == "plpgsql_dynamic_sql"
                and proof["kind"] == "dynamic" and proof["rule"] == rule and proof["conditions"]
                and proof["specialization"]["callerSupplied"] is False, (name, pending))
        missing = context["schema"] == "enum_test"
        require(creation["stage"] == "plpgsql-creation" and creation["status"] == ("invalid" if missing else "valid")
                and (creation["diagnostic"]["code"] == "postgresql.3F000" if missing else
                     creation["outputRoutine"]["schema"] == "pg_temp"), (sql, creation))
        for tier, (_, level, _) in TIERS.items():
            unbound = assurance(args.binary, sql, tier, path)
            if args.baseline:
                require(unbound["status"] == "unsupported" and unbound["diagnostic"]["code"] == "plpgsql_dynamic_sql"
                        and "commandContext" not in unbound and "dynamicCommandBinding" not in unbound,
                        ("empty schema", sql, unbound))
            answer = assurance(args.binary, sql, tier)
            expected = dict(creation)
            if tier == "checked":
                expected.update(status="rejected" if missing else "checked", assurance=level)
                if not missing:
                    expected.update(evidence="checker-acceptance", typePrecision="family")
            require(encoded(answer.pop("creationAssurance")) == encoded(expected), ("CREATE", sql, tier))
            caller = dict(pending, assurance=level)
            if args.baseline:
                caller.pop("staticContract")
                require(answer == caller, ("prior caller", sql))
            else:
                valid(answer, tier)
                compact_creation = unbound.pop("creationAssurance")
                require(compact_creation["status"] == TIERS[tier][0] and
                        compact_creation["stage"] == "plpgsql-creation" and
                        "outputRoutine" not in compact_creation and unbound == answer,
                        ("compact conditional entry", sql, tier))
                conditions = answer["externalConditions"]
                require(any("commandContext.bindings" in c for c in conditions) and
                        (any("empty writable schema" in c for c in conditions) if missing else
                         any("pg_temp" in c for c in conditions)), ("missing installation conditions", sql))
                require(encoded(answer["invocationAssurance"]) == encoded(caller)
                        and encoded(answer["commandContext"]) == encoded(context)
                        and "dynamicCommandBinding" not in answer, (sql, tier, answer))
                if tier == "contract":
                    require(encoded(answer) == encoded(body), ("script body", sql))
        saved.append(dict(creation, bodyAssurance=pending))
    return saved


def expected(name, rule, sql, command):
    value = 7 if "7 AS" in command else 3
    if name == "test_tag":
        return "42704"  # The subsequent DROP EVENT TRIGGER finds no probe.
    if name == "inspect_foreign":
        return ["00000", []]
    if rule == "jsonb-capture":
        return dict(sqlstate="00000", rows=[dict(a=value)])
    if name in PHASES:
        return dict(prepare="00000", plan="00000", execute="00000")
    if rule != "view":
        return "00000"
    if name == "describe_sql":
        return "00000|integer"
    if name == "frame_observe":
        return ["00000", "val", "integer", None, "00000", [value]]
    if name == "inspect_sql":
        return ["00000", [dict(name="a", type="integer", nullable=True, collation=None)], "00000", [dict(a=value)]]
    if "PREPARE observed" in sql:
        return ["00000", "a", "integer", "00000", str(value)]
    return ["00000", "a", "integer", None, "00000", str(value)]


def native(cluster, sql, schema, name, env):
    import psycopg
    from psycopg.sql import Identifier, Placeholder, SQL

    params = [env[k] for k in ("plpgsqlCommandText", "plpgsqlCommandSecondArgument") if k in env]
    query = SQL("SELECT {}({})").format(Identifier(schema, name), SQL(", ").join(Placeholder() for _ in params))
    with (psycopg.connect(cluster.info.dsn, autocommit=True, prepare_threshold=None) as db,
          db.transaction(force_rollback=True)):
        db.execute("SET LOCAL statement_timeout = '5s'")
        db.execute("SET LOCAL check_function_bodies = on")
        if schema == "enum_test":
            db.execute("CREATE SCHEMA enum_test")
        db.execute(sql)
        result, = db.execute(query, params).fetchone()
        free, = db.execute("""SELECT NOT EXISTS (SELECT FROM pg_prepared_statements)
                          AND NOT EXISTS (SELECT FROM pg_class WHERE relnamespace=pg_my_temp_schema()
                                          AND relkind='v')""").fetchone()
        require(free, ("leaked plan or view", name, params))
    return result


def stock_failure(db, sql):
    import psycopg
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql)
        except psycopg.errors.InvalidSchemaName:
            return
        raise AssertionError(("expected stock 3F000", sql))


def bound(args, path, sql, env, rule):
    path.write_text(json.dumps(env))
    for tier in TIERS:
        answer = assurance(args.binary, sql, tier, path)
        valid(answer, tier)
        require("commandContext" not in answer and "invocationAssurance" not in answer
                and answer["dynamicCommandBinding"] == BINDING.get(rule, "argument")
                and answer["creationAssurance"]["status"] == "unsupported" and "sessionFailure" not in answer,
                (sql, env, answer))


def replay(args, db, path, literal, pos, forms, name, rule):
    schema = "enum_test" if "enum_test.observe" in forms[0] else "pg_temp"
    contexts = bindings(name, rule)
    context = dict(kind="dynamic", policy="checked-bindings", schema=schema, rule=rule, bindings=contexts,
                   installation="temporary" if schema == "pg_temp" else "supplied-schema")
    saved = inspect(args, path, forms, name, rule, context)
    if schema == "enum_test":
        for sql in forms:
            stock_failure(db, sql)
    results = []
    for env in contexts:
        wanted = expected(name, rule, forms[0], env["plpgsqlCommandText"])
        for sql in forms:
            bound(args, path, sql, env, rule)
            result = native(db, sql, schema, name, env)
            if rule == "view" and name != "describe_sql":
                result = json.loads(result)
            require(encoded(result) == encoded(wanted), (name, env, result, wanted))
        results.append(wanted)
    return saved, dict(sqlSha256=literal, position=pos, routine=name, context=context, native=results)


def controls(args, db, path, selected):
    # Mutated declarations are checked by the CLI only.
    mutations = [
        (0, "EXECUTE q;", "EXECUTE q USING 1;"), (0, "EXECUTE q;", "EXECUTE absent;"),
        (5, "DROP EVENT TRIGGER probe", "DROP EVENT TRIGGER IF EXISTS probe"),
        (12, "|| declarations ||", "|| q ||"), (24, "IF execute_it", "IF NOT execute_it"),
        (27, "to_jsonb(item)", "to_jsonb(command)"), (34, "ORDER BY id", "ORDER BY other"),
    ]
    for index, before, after in mutations:
        source = selected[index][2][0]
        require(before in source, (index, before))
        changed = source.replace(before, after)
        for sql in (changed, typed(args.binary, changed)["canonical"]):
            result = typed(args.binary, sql)["static"]
            require(result["status"] == "valid", ("changed control registration", sql))
            for answer in [result["bodyAssurance"], *(assurance(args.binary, sql, t) for t in TIERS)]:
                require(answer["status"] == "unsupported" and "commandContext" not in answer
                        and "staticContract" not in answer, (sql, answer))
    # Missing names in PREPARE and CREATE TEMP VIEW are caught by the wrapper.
    caught = [3, 13, 15, 28, 34]
    for index in caught:
        _, _, forms, name, rule = selected[index]
        env = dict(bindings(name, rule)[0], plpgsqlCommandText="SELECT missing")
        path.write_text(json.dumps(env))
        for sql in forms:
            result = native(db, sql, "pg_temp", name, env)
            for tier in TIERS:
                reply = assurance(args.binary, sql, tier, path)
                valid(reply, tier)
                failure = reply["sessionFailure"]
                require("commandContext" not in reply and failure["commandState"] == "42703"
                        and failure["stage"] == "analysis" and failure["returned"] == result, (sql, reply, result))
    unsupported = [
        (0, dict(routineInvocationNulls=[True])), (0, dict(routineInvocationArguments=["SELECT 7 AS a"])),
        (5, dict(plpgsqlInitialCatalog=False)), (7, dict(plpgsqlCommandText="SELECT missing")),
        (12, dict(plpgsqlCommandSecondArgument=True)), (24, dict(plpgsqlCommandSecondArgument="true")),
        (27, dict(plpgsqlCommandText=None)), (34, dict(plpgsqlCommandText="SELECT 3 AS val")),
    ]
    for index, patch in unsupported:
        _, _, forms, name, rule = selected[index]
        path.write_text(json.dumps({**bindings(name, rule)[0], **patch}))
        for sql in forms:
            for tier in TIERS:
                reply = assurance(args.binary, sql, tier, path)
                require(reply["status"] == "unsupported" and reply["diagnostic"]["code"] == "plpgsql_dynamic_sql"
                        and "commandContext" not in reply and "dynamicCommandBinding" not in reply, (sql, patch, reply))
    return dict(mutations=len(mutations), caught=len(caught), unsupported=len(unsupported))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    files = (args.binary, args.local_bin / "postgres", INDEX)
    hashes = [digest(p.read_bytes()) for p in files]
    selected = declarations(args.binary)
    require(digest(encoded([bindings(n, r) for _, _, _, n, r in selected])) == BINDINGS,
            "changed command texts or entry inputs")
    preserved, records = [], []
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        path = Path(tmp) / "arguments.json"
        for item in selected:
            before, record = replay(args, db, path, *item)
            preserved.append(before)
            records.append(record)
        require(digest(encoded(preserved)) == PRESERVED, "changed CREATE or unresolved invocation")
        extra = controls(args, db, path, selected)
    counts = Counter(r["context"]["rule"] for r in records)
    calls = sum(len(r["native"]) for r in records)
    require(counts == {"discard": 17, "prepare": 10, "view": 5, "stock-probe": 2, "jsonb-capture": 2}
            and calls == 77 and all(len(r["native"]) >= 2 for r in records), (counts, calls))
    require([digest(p.read_bytes()) for p in files] == hashes, "replay inputs changed")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in files}, "refusing to overwrite inputs")
        report = dict(parserSha256=hashes[0], postgresSha256=hashes[1], indexSha256=INDEX_SHA256,
                      serverVersion=160015, postgresCommit=COMMIT, baseline=args.baseline, controls=extra,
                      declarationsSha256=DECLARATIONS, bindingsSha256=BINDINGS, preservedSha256=PRESERVED,
                      counts=counts, callsPerSpelling=calls, occurrences=records)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Dynamic PL/pgSQL", "baseline unsupported" if args.baseline else "conditional entries",
          dict(counts), f"{calls} bindings per spelling", extra)


if __name__ == "__main__":
    main()
