#!/usr/bin/env python3
"""Compare schema-qualified PL/pgSQL command calls with PostgreSQL 16.15.

Replay just the reviewed declarations and fixed argument vectors. Both
the SQL caller and the stored program are parsed by the public interface.
No enclosing corpus script or user-provided command is executed.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_collation_inspection_cli import FAILURES, INPUTS, normalized, review
from check_domain_production_pairs_cli import typed
from check_dynamic_entry_cli import expected
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_plpgsql_invocation_context_cli import declarations
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance
from check_sql_source_bodies import typed_script

INSPECT = "collation-inspection"
PROC = "procedure-discard"


def cases(binary):
    for row, forms, name, rule, schema, environments in declarations(binary):
        for env in environments:
            items = [env[k] for k in ("plpgsqlCommandText", "plpgsqlCommandSecondArgument") if k in env]
            yield forms, schema, name, rule, items
        if rule == PROC:
            yield forms, schema, name, rule, [None]
    _, src, rendered = review(binary)[0]
    for sql, path in INPUTS + [(s, "pg_catalog") for s, _, _ in FAILURES]:
        yield (src, rendered), "pg_temp", "collation_boundary_analysis", INSPECT, [sql, path]


def caller(schema, name, rule, items, cast):
    from psycopg.sql import SQL, Identifier, Literal
    args = []
    for value in items:
        suffix = ("::boolean" if isinstance(value, bool) else "::text") if cast else ""
        args.append(Literal(value) + SQL(suffix))
    keyword = "CALL" if rule == PROC else "SELECT"
    return SQL("{} {}({})").format(SQL(keyword), Identifier(schema, name), SQL(", ").join(args)).as_string()


def records(binary):
    data = list(cases(binary))
    require(len({forms for forms, *_ in data}) == 40, "unexpected declaration set")
    return [(forms, schema, name, rule, vs, [caller(schema, name, rule, vs, cast) for cast in (False, True)])
            for forms, schema, name, rule, vs in data]


def controls(binary, path, data):
    forms, _, _, _, _, _ = next(r for r in data if r[3] == PROC)
    query = "CALL public.p('SELECT 1')"
    exact = dict(tables=[], routineNamedCall=query)
    tests = [dict(exact, routineNamedCall=s) for s in (
        "CALL p('SELECT 1')", "SELECT public.p('SELECT 1')", "CALL other.p('SELECT 1')",
        "CALL public.q('SELECT 1')", "CALL public.p(21)", "CALL public.p($1)",
        "CALL public.p('SELECT ' || '1')", "CALL public.p('SELECT 1', 3)",
        "CALL public.p(q => 'SELECT 1')", query + "; SELECT 2")]
    tests += [dict(exact, **{k: v}) for k, v in [
        ("routineInvocationArguments", ["SELECT 2"]), ("routineInvocationNulls", [True]),
        ("plpgsqlCommandText", "SELECT 2"), ("plpgsqlCommandBindings", []),
        ("rawModeVariables", ["q"]), ("routineRegistry", {"definitions": []})]]
    results = []
    for env in tests:
        path.write_text(json.dumps(env))
        for tier in ("contract", "checked"):
            result = assurance(binary, forms[0], tier, path)
            require("commandInvocation" not in result, (env, result))
            results.append(result)
    return results


def native(cluster, text, call, name, schema, rule, items):
    import psycopg

    with (psycopg.connect(cluster.info.dsn, autocommit=True, prepare_threshold=None) as db,
          db.transaction(force_rollback=True)):
        db.execute("SET LOCAL statement_timeout = '5s'")
        db.execute("SET LOCAL check_function_bodies = on")
        if schema == "enum_test":
            db.execute("CREATE SCHEMA enum_test")
        db.execute(text)
        try:
            cursor = db.execute(call)
        except psycopg.Error as exc:
            require(rule == PROC and items == [None] and exc.sqlstate == "22004", (name, call, exc))
            return {"sqlstate": exc.sqlstate}
        require(items != [None], "null command succeeded")
        value = "00000" if rule == PROC else cursor.fetchone()[0]
        free, = db.execute("""SELECT NOT EXISTS (SELECT FROM pg_prepared_statements)
                               AND NOT EXISTS (SELECT FROM pg_class WHERE relnamespace=pg_my_temp_schema()
                                               AND relkind='v')""").fetchone()
        require(free, ("session resource leak", name, call))
        if rule == INSPECT:
            if tuple(items) in INPUTS:
                return dict(columns=[f["name"] for f in normalized(value)])
            failure, = [(p, v) for s, p, v in FAILURES if items[0] == s]
            require(value == dict(prepare=failure[0], view=failure[1], columns=None), (items, value))
            return dict(caughtCommand=dict(prepare=failure[0], view=failure[1]))
        if rule == "view" and name != "describe_sql":
            value = json.loads(value)
        require(fingerprint(value) == fingerprint(expected(name, rule, text, items[0])), (name, items, value))
        return {"observed": value}


def inspect(binary, path, text, call, schema, name, rule, items, observed):
    context = dict(tables=[], routineNamedCall=call)
    outer = typed(binary, path, [text], context)[0]["static"]
    body = outer.pop("bodyAssurance")
    expected_kind = "procedure" if rule == PROC else "function"
    site = {"public": "public", "pg_temp": "temporary", "enum_test": "supplied-schema"}[schema]
    evidence = dict(rule=rule, schema=schema, routine=name, arguments=items, kind=expected_kind,
                    caller=call, installation=site)
    if "columns" in observed:
        evidence["viewColumns"] = observed["columns"]
    if "caughtCommand" in observed:
        evidence["caughtCommand"] = observed["caughtCommand"]
    bad = observed.get("sqlstate") == "22004"
    for tier, ok, rejected in [("contract", "valid", "invalid"), ("checked", "checked", "rejected")]:
        result = assurance(binary, text, tier, path)
        creation = result.pop("creationAssurance")
        require(creation["status"] == ok and creation["stage"] == "plpgsql-creation"
                and creation["outputRoutine"]["schema"] == schema and creation["externalConditions"], creation)
        require(result["stage"] == "plpgsql-body" and result["status"] == (rejected if bad else ok)
                and result.get("commandInvocation") == evidence and result["externalConditions"]
                and "invocationAssurance" not in result and "commandContext" not in result, (call, result))
        require(result["diagnostic"]["code"] == "postgresql.22004" if bad else "diagnostic" not in result, result)
        if tier == "contract":
            require(result == body and creation == outer, ("direct vs script", call, result, body))
    node, = typed_script(binary, call)["statements"]
    return dict(call=call, astSha256=fingerprint(node["ast"]), statementSha256=sha(text),
                status=body["status"], bodySha256=fingerprint(body), creationSha256=fingerprint(outer))


def main():
    args = arguments()
    binary = args.binary
    before = digest(binary)
    data = records(binary)
    require(fingerprint(data) == "53000f5100eefce7ee4a967715dfe98b97528031baef6263ed02625e91588dc5",
            "unreviewed declaration, input or caller")
    rows = []
    with TemporaryDirectory() as root, local_cluster(args.local_bin) as cluster:
        require(cluster.info.server_version == 160015, "expected PostgreSQL 16.15")
        path = Path(root) / "context.json"
        guards = controls(binary, path, data)
        require(fingerprint(guards) == "2f89c6a83c358da950ffcdf980b620a9c2bd3f2dbad86701b87b0b6e1c0371c8", "changed prior controls")
        for forms, schema, name, rule, items, calls in data:
            variants = []
            for text, call in zip(forms, calls, strict=True):
                observed = native(cluster, text, call, name, schema, rule, items)
                variants.append(inspect(binary, path, text, call, schema, name, rule, items, observed))
                if len(variants) == 1:
                    first = observed
                else:
                    require(first == observed, ("different native answers", name, items))
            rows.append(dict(rule=rule, schema=schema, routine=name, arguments=items,
                             native=first, variants=variants))
    require(before == digest(binary), "parser changed")
    report = dict(binarySha256=before, driverSha256=digest(Path(__file__)), serverVersion=160015,
                  postgresSha256=digest(args.local_bin / "postgres"), invocationsSha256=fingerprint(data),
                  priorControlsSha256=fingerprint(guards), controls=len(guards), declarations=40,
                  rules=Counter(row["rule"] for row in rows), nativeCalls=2*len(rows),
                  assuranceChecks=4*len(rows), cases=rows)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("PASS", len(rows), "PL/pgSQL command cases across 40 declarations,",
          report["nativeCalls"], "native calls,", report["assuranceChecks"], "assurance checks,",
          len(guards), "unchanged controls")


if __name__ == "__main__":
    main()
