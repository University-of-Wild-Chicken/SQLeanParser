#!/usr/bin/env python3
"""Check first-use dynamic SQL under a supplied command or a local text initializer."""
import argparse
import ast
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES, ROOT, invoke
from check_plpgsql_query_cli import function
from check_postgresql_cli import connection, sql_literal
from check_postgresql_grammar_cli import require, strict_json
from check_procedure_call_cli import canonical, native
from plpgsql_dynamic_context import command_caller

# The files supply the literal standalone test declarations. No test module
# is evaluated. Both SQL texts must match the reviewed digest before use.
SOURCES = (
    ("check_aggregate_cli.py", "observe"),
    ("check_assertion_cli.py", "observed"),
    ("check_catalog_casts_cli.py", "try_sql"),
    ("check_event_trigger_cli.py", "test_tag"),
    ("check_explain_cli.py", "explain_state"),
    ("check_foreign_definitions_cli.py", "inspect_foreign"),
    ("check_foreign_definitions_cli.py", "try_foreign_ddl"),
    ("check_mutation_contract_cli.py", "observe"),
    ("check_mutation_wrappers_cli.py", "command"),
    ("check_plpgsql_cli.py", "observe"),
    ("check_prepared_cli.py", "state"),
    ("check_routine_cli.py", "routine_state"),
    ("check_routine_creation_cli.py", "observe"),
    ("check_set_returning_cli.py", "prepare_state"),
    ("check_signed_literals_cli.py", "signed_capture"),
    ("check_table_ddl_cli.py", "ddl"),
    ("check_typed_raw_modes_cli.py", "body_state"),
    ("check_values_queries_cli.py", "values_capture"),
    ("check_written_type_modifiers_cli.py", "test"),
)
PAIR_SHA = "fd40cb9a66252e4e238ca8ed9ba6ef364c04d711e3df0e67ff6141879495d374"
COMMAND = "SELECT 3 AS a"
STOCK = {"test_tag", "inspect_foreign"}


def declarations():
    pairs = []
    for file, name in SOURCES:
        tree = ast.parse((ROOT / "scripts" / file).read_text())
        marker = "CREATE FUNCTION pg_temp." + name + "("
        texts = {n.value.strip() for n in ast.walk(tree) if isinstance(n, ast.Constant) and
                 isinstance(n.value, str) and n.value.strip().startswith(marker)}
        text, = texts
        pairs.append([text, canonical(text)])
    require(len(pairs) == 19 and sha256(json.dumps(pairs, separators=(",", ":")).encode()).hexdigest()
            == PAIR_SHA, "changed dynamic helper declarations")
    return pairs


def check(path, text, expected, *, family=None):
    from check_plpgsql_creation_actions_cli import check_registration
    for tier in ("contract", "checked"):
        result = invoke(["--assurance", tier, "--schema", str(path)], stdin=text)
        row = strict_json(result.stdout)
        state = ("valid" if tier == "contract" else "checked") if expected or family else "unsupported"
        refused = isinstance(expected, tuple)
        if refused:
            state = "invalid" if tier == "contract" else "rejected"
            require(row["diagnostic"]["code"] == "postgresql." + expected[1], (text, row))
        binding = expected[0] if refused else expected
        require(result.returncode == EXIT_CODES[state] and row["status"] == state and
                row["stage"] == "plpgsql-body" and row.get("dynamicCommandBinding") == binding, (text, row))
        check_registration(EXE, path, text, row["creationAssurance"])
        if family:
            # Only the reviewed helper frames get a conditional judgment.
            # A single caller without its own command still has no binding.
            schema, name = family.split(".")
            rule = ("stock-probe" if name in STOCK else
                    "jsonb-capture" if name in ("signed_capture", "values_capture") else "discard")
            environments = [dict(tables=[], plpgsqlCommandText=q) for q in (COMMAND, "SELECT 7 AS a")]
            if name in STOCK:
                for env in environments:
                    env["plpgsqlInitialCatalog"] = True
            caller = command_caller(row)
            plan = caller["staticContract"]
            require(expected is None and row["commandContext"]["bindings"] == environments
                    and plan["rule"] == rule and plan["specialization"]["schema"] == schema
                    and plan["specialization"]["routine"] == name
                    and "dynamicCommandBinding" not in caller, (family, row))
        elif refused:
            require(row["evidence"] == "none" and row["externalConditions"], (text, row))
        elif expected:
            require(row["externalConditions"] and row["evidence"] ==
                    ("declarative-derivation" if tier == "contract" else "checker-acceptance"), (text, row))
        else:
            require(row["diagnostic"]["code"] == "plpgsql_dynamic_sql", (text, row))
        if tier == "contract":
            script = invoke(["--postgres-typed", "--schema", str(path)], stdin=text)
            item, = strict_json(script.stdout)["statements"]
            require({k: v for k, v in item["static"].items() if k != "bodyAssurance"} == row["creationAssurance"] and
                    item["static"]["bodyAssurance"] == {k: v for k, v in row.items() if k != "creationAssurance"},
                    (text, item["static"], row))


def replay(pg, pairs):
    require(native(pg, "SELECT NOT EXISTS (TABLE pg_event_trigger) AND NOT EXISTS (TABLE pg_foreign_table)") == "t",
            "expected fresh stock catalog")
    for (_, name), pair in zip(SOURCES, pairs, strict=True):
        for text in pair:
            sql = "BEGIN;" + text.rstrip(";") + ";SELECT pg_temp." + name + "('" + COMMAND + "');ROLLBACK;"
            value = native(pg, sql)
            if name == "test_tag":
                require(value == "42704", (name, value))
            elif name == "inspect_foreign":
                require(strict_json(value) == ["00000", []], (name, value))
            elif name in {"signed_capture", "values_capture"}:
                require(strict_json(value) == {"sqlstate": "00000", "rows": [{"a": 3}]}, (name, value))
            else:
                require(value == "00000", (name, value))


def embedded(pg, supplied, empty):
    # Extract exactly the CREATE command, preserving the original body
    # literal even when the surrounding script contains other statements.
    cases = [("check_enum_ddl_cli.py", "enum_test.observe", "CREATE SCHEMA enum_test;"),
             ("check_pg_expression_forms_cli.py", "pg_temp.state", "")]
    pairs = []
    for file, target, _ in cases:
        marker = "CREATE FUNCTION " + target + "("
        tree = ast.parse((ROOT / "scripts" / file).read_text())
        script, = {n.value for n in ast.walk(tree) if isinstance(n, ast.Constant)
                   and isinstance(n.value, str) and marker in n.value}
        item, = [stmt for stmt in strict_json(invoke(["--postgres-typed"], stdin=script).stdout)["statements"]
                 if stmt["source"].strip().startswith(marker)]
        pairs.append([item["source"].strip(), item["canonical"]])
    require(sha256(json.dumps(pairs, separators=(",", ":")).encode()).hexdigest() ==
            "d0b5fe02b9dc9767069f5a76503021933aeebefde3896e9e6603bd0612581276", "embedded helpers changed")
    for (_, target, setup), pair in zip(cases, pairs, strict=True):
        for text in pair:
            check(empty, text, None, family=target)
            check(supplied, text, "argument")
            reply = native(pg, "BEGIN;" + setup + text.rstrip(";") +
                           ";SELECT " + target + "(" + sql_literal(COMMAND) + ");ROLLBACK;")
            require(reply == "00000", (target, reply))


def controls(pg, supplied, empty):
    for body, result in (
        ("BEGIN RETURN QUERY EXECUTE src; END", "SETOF int"),
        ("BEGIN RETURN QUERY EXECUTE $1; END", "SETOF int"),
    ):
        source = function("src text", result, body)
        for text in (source, canonical(source)):
            check(supplied, text, "argument")
            check(empty, text, None)
            require(native(pg, "BEGIN;" + text + "; SELECT * FROM f('" + COMMAND + "');ROLLBACK;") == "3", text)
    local = "DECLARE v int; q text := 'SELECT 3'; BEGIN EXECUTE q INTO v; RETURN v; END"
    for body in (local, local.replace("q text", "q CONSTANT text"),
                 local.replace("EXECUTE q INTO v;", "FOR v IN EXECUTE q LOOP RETURN v; END LOOP;")):
        source = function("", "int", body)
        for text in (source, canonical(source)):
            check(empty, text, "initializer")
            require(native(pg, "BEGIN;" + text + "; SELECT f();ROLLBACK;") == "3", text)
    # The last assignment supersedes the initializer.
    reassigned = function("", "int", local.replace("BEGIN", "BEGIN q := 'SELECT 9';"))
    for text in (reassigned, canonical(reassigned)):
        check(empty, text, "locals")
        require(native(pg, "BEGIN;" + text + "; SELECT f();ROLLBACK;") == "9", text)
    check(supplied, function("q text", "int", local), None)
    source = function("src text", "SETOF int", "BEGIN RETURN QUERY EXECUTE src; END")
    for raw, state in (("SELECT true", "42804"), ("SELECT NULL::text", "42804"),
                       ("SELECT 42::bigint", "42804"), ("SELECT missing", "42703"),
                       ("SELECT $1", "42P02"), ("SELECT $2", "42P02"), ("", "42601"),
                       ("SELECT (", "42601"), ("SELECT 1; /* unterminated", "42601")):
        supplied.write_text(json.dumps({"tables": [], "plpgsqlCommandText": raw}))
        for text in (source, canonical(source)):
            check(supplied, text, ("argument", state))
            native(pg, "BEGIN;" + text + ";SELECT * FROM f(" + sql_literal(raw) + ");ROLLBACK;", state)
    for raw in ("SELECT 1; SELECT 2", "SELECT 1; /* ; */ SELECT 2;;"):
        supplied.write_text(json.dumps({"tables": [], "plpgsqlCommandText": raw}))
        for text in (source, canonical(source)):
            check(supplied, text, "argument")
            actual = native(pg, "BEGIN;" + text + ";SELECT * FROM f(" + sql_literal(raw) + ");ROLLBACK;")
            require(actual == "1\n2", (text, actual))
    for facts in ({"routineInvocationArguments": ["SELECT 2"]}, {"routineInvocationNulls": [True]}):
        supplied.write_text(json.dumps({"tables": [], "plpgsqlCommandText": COMMAND, **facts}))
        check(supplied, source, None)
    for raw in (None, 3):
        supplied.write_text(json.dumps({"tables": [], "plpgsqlCommandText": raw}))
        check(supplied, source, None)


def guarded(pairs, path):
    # Changing the supplied catalog or the first command invalidates the
    # two rules relying on a stock event-trigger and relation inventory.
    probes = {name: pair for (_, name), pair in zip(SOURCES, pairs, strict=True) if name in STOCK}
    stock = {"tables": [], "plpgsqlCommandText": COMMAND, "plpgsqlInitialCatalog": True}
    for extra in ({"plpgsqlInitialCatalog": "yes"}, {"plpgsqlCommandText": "SELECT 1/0"},
                  {"plpgsqlInitialCatalog": False}, {"tableFunctions": []}):
        path.write_text(json.dumps({**stock, **extra}))
        for pair in probes.values():
            check(path, pair[0], None)
    path.write_text(json.dumps(stock))
    for key, before, after in [
        ("test_tag", "DROP EVENT TRIGGER probe", "DROP EVENT TRIGGER IF EXISTS probe"),
        ("test_tag", "DROP EVENT TRIGGER probe", "DROP TRIGGER probe ON absent"),
        ("inspect_foreign", "a.attname", "a.missing"),
        ("inspect_foreign", "a.attrelid=c.oid", "a.attrelid=other.oid"),
        ("inspect_foreign", "pg_get_expr(ad.adbin,ad.adrelid)", "pg_get_expr(ad.adrelid,ad.adbin)"),
        ("inspect_foreign", "ORDER BY a.attnum", "ORDER BY ft.ftrelid"),
        ("inspect_foreign", "adnum=a.attnum", "oid=a.attnum"),
        ("inspect_foreign", "INTO observed", "INTO missing"),
    ]:
        source = probes[key][0]
        changed = source.replace(before, after)
        require(changed != source, (key, before))
        check(path, changed, None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    pairs = declarations()
    with TemporaryDirectory() as tmp, connection(args) as pg:
        require(native(pg, "SHOW server_version_num") == "160015", "expected PostgreSQL 16.15")
        empty, supplied = Path(tmp) / "empty.json", Path(tmp) / "bound.json"
        empty.write_text('{"tables":[]}')
        supplied.write_text(json.dumps({"tables": [], "plpgsqlCommandText": COMMAND}))
        stock = Path(tmp) / "stock.json"
        stock.write_text(json.dumps({"tables": [], "plpgsqlCommandText": COMMAND, "plpgsqlInitialCatalog": True}))
        vector = Path(tmp) / "vector.json"
        for (_, name), pair in zip(SOURCES, pairs, strict=True):
            context = {"tables": [], "routineInvocationArguments": [COMMAND], "routineInvocationNulls": [False]}
            if name in STOCK:
                context["plpgsqlInitialCatalog"] = True
            vector.write_text(json.dumps(context))
            for text in pair:
                check(empty, text, None, family="pg_temp." + name)
                check(supplied, text, None if name in STOCK else "argument")
                check(vector, text, "invocation")
                if name in STOCK:
                    check(stock, text, "argument")
        guarded(pairs, stock)
        replay(pg, pairs)
        embedded(pg, supplied, empty)
        controls(pg, supplied, empty)
    print(f"PASS {len(pairs)} standalone and two embedded bound declarations including {len(STOCK)} requiring the stock catalog, "
          "plus initializer, argument and scope controls")


if __name__ == "__main__":
    main()
