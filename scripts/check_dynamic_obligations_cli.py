#!/usr/bin/env python3
"""Check symbolic dynamic-command frames and replay the supplied entry contracts."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import re
import subprocess

from check_assurance_cli import EXE
from plpgsql_dynamic_context import command_caller
from check_embedded_statement_shapes_cli import sources as embedded_sources
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_invocation_supplements_cli import source
from check_plpgsql_command_binding_cli import COMMAND, SOURCES, STOCK
from check_plpgsql_session_commands_cli import FLAGS, PHASES, VIEWS, inputs
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_procedure_call_cli import native

# Extract just the reviewed CREATE statements. Surrounding fixture SQL
# never runs. The two supplementary wrappers form a separately pinned pair.
ADDITIONAL = (("check_create_population_cli.py", "observe_create", "discard"),
              ("check_extended_types_cli.py", "analyze_literal", "prepare"))
DIGEST = "9eb44c7b1fb2a9e88c893455c056daad7673aeb9df9d8ab64136837ff7f4dea2"
EXTRA_DIGEST = "b0087d87fd06319ab18162ddd343506015dd89f0aa06ef1c503311d2d56b8261"
BINDING = {"prepare":"prepared-statement", "view":"temporary-view"}


def helpers():
    for file, name in SOURCES:
        rule = "discard"
        if name in STOCK:
            rule = "stock-probe"
        if name in ("values_capture", "signed_capture"):
            rule = "jsonb-capture"
        yield name, rule, source(file, "pg_temp."+name+"(")
    yield "observe", "discard", source("check_enum_ddl_cli.py", "enum_test.observe(")
    yield "state", "discard", source("check_pg_expression_forms_cli.py", "pg_temp.state(")
    for sql, kind in embedded_sources():
        if kind == "routine":
            name = re.match(r"CREATE FUNCTION pg_temp\.(\w+)\(", sql).group(1)
            yield name, "view" if name in VIEWS else "prepare", sql
    for file, name, rule in ADDITIONAL:
        yield name, rule, source(file, "pg_temp."+name+"(")


def pairs(binary):
    items = []
    for name, rule, sql in helpers():
        original = typed(binary, sql)
        printed = typed(binary, original["canonical"])
        require(original["ast"] == printed["ast"] and original["canonical"] == printed["canonical"],
                ("source/render AST mismatch", name))
        items.append((name, rule, (sql,original["canonical"]), (original,printed)))
    texts = [pair for _,_,pair,_ in items]
    require(len(items) == 38 and fingerprint(texts[:36]) == DIGEST and fingerprint(texts[36:]) == EXTRA_DIGEST,
            "changed helper declarations")
    require(Counter(rule for _,rule,_,_ in items[:36]) ==
            {"discard":17,"stock-probe":2,"jsonb-capture":2,"prepare":10,"view":5},
            "changed dynamic frame groups")
    return items


def unbound(name, rule, item):
    registration = item["static"]
    definition = item["ast"]["routine"]["definition"]
    missing = definition["schema"] == "enum_test"
    require(registration["status"] == ("invalid" if missing else "valid") and
            registration["stage"] == "plpgsql-creation" and
            (not missing or registration["diagnostic"]["code"] == "postgresql.3F000"),
            ("registration must stay independent", name, registration))
    entry = registration["bodyAssurance"]
    body = command_caller(entry)
    for env in supplied(name, rule):
        require(env in entry["commandContext"]["bindings"], ("missing command binding", name, env))
    require(body["status"] == "unsupported" and body["diagnostic"]["code"] == "plpgsql_dynamic_sql"
            and body["evidence"] == "none" and "dynamicCommandBinding" not in body, (name, body))
    contract = body["staticContract"]
    binding = BINDING.get(rule,"argument")
    slots = [{"position":i,"name":a["name"],"type":"boolean" if a["type"]["name"] == "bool" else "text",
              "field":"plpgsqlCommandText" if i == 1 else "plpgsqlCommandSecondArgument"}
             for i,a in enumerate(definition["arguments"],1)]
    result = "jsonb" if name in PHASES | {"signed_capture","values_capture","inspect_foreign"} else "text"
    require(contract["kind"] == "dynamic" and contract["stage"] == "conditional-plpgsql-body" and
            contract["rule"] == rule and contract["inputs"] == slots and contract["conditions"] and
            contract["resultTypes"] == [result] and contract["routineKind"] == "function" and
            contract["specialization"] == dict(routine=name, schema=definition["schema"], binding=binding,
                initialCatalog=rule in {"stock-probe","prepare","view"}, callerSupplied=False), (name,contract))
    expected = {"registered-declaration","non-null-inputs","command-resolution"}
    detail = contract["derivation"]
    if rule == "discard":
        expected.add("typed-command-without-using")
        require(detail == dict(destination="discard", continuation="compiled", fallthrough=False), detail)
    elif rule == "jsonb-capture":
        expected.update(["query-without-parameters","serializable-row"])
        require(detail["accumulator"] == "jsonb" and detail["destination"] == "record", detail)
    elif rule == "stock-probe":
        expected.update(["fresh-stock-catalog","single-int4-literal-query"])
        require(detail["continuation"] == ("caught-42704" if name == "test_tag" else "catalog-jsonb"), detail)
    elif rule == "prepare":
        expected.update(["fresh-session","prepared-query"])
        if name in FLAGS:
            expected.add("boolean-flag")
        if name in PHASES:
            expected.add("explain-same-query")
        if name in FLAGS | PHASES:
            expected.add("execute-without-arguments")
        if name == "sort_analysis":
            expected.add("parameter-type-declarations")
        require(detail["checksExecute"] == (name in FLAGS | PHASES) and
                detail["checksExplain"] == (name in PHASES) and detail["cleanup"] == "deallocate", detail)
    else:
        expected.update(["fresh-session","view-query","readable-view-columns"])
        if name == "describe_sql":
            mode = "first-type"
            expected.add("first-column")
            require(detail["aliases"] == ["r"], detail)
        elif name == "inspect_sql":
            mode = "json-records"
            expected.add("no-column-shadowing-row-alias")
        elif name == "frame_observe":
            mode = "ordered-values"
            expected.add("columns-id-val")
        else:
            mode = "prepared-read" if "PREPARE observed" in item["source"] else "first-row"
            expected.add("one-column")
            if mode == "prepared-read":
                expected.update(["prepared-query","execute-without-arguments"])
        require(detail["inspection"] == mode and detail["cleanup"] == "drop-view", detail)
    require(set(contract["obligations"]) == expected, (name,contract))
    return contract


def supplied(name, rule):
    if rule in BINDING:
        yield from inputs(name)
    else:
        env = dict(tables=[], plpgsqlCommandText=COMMAND)
        if name in STOCK:
            env["plpgsqlInitialCatalog"] = True
        yield env


def checked(binary, sql, path, name, rule, contract):
    for env in supplied(name,rule):
        path.write_text(json.dumps(env))
        row = assurance(binary,sql,"contract",path)
        require(row["status"] == "valid" and row["stage"] == "plpgsql-body" and
                row["dynamicCommandBinding"] == contract["specialization"]["binding"] and
                row["creationAssurance"]["status"] == "unsupported" and "staticContract" not in row, (name,row))
        detail = contract["derivation"]
        if rule == "prepare":
            require(all(row[k] == detail[k] for k in ("preparedName","checksExecute","checksExplain")), (name,row))
        if rule == "view":
            require(row["temporaryViewName"] == detail["temporaryViewName"], (name,row))


def guards(binary, items, path):
    src = {name:pair[0] for name,_,pair,_ in items}
    for name, before, after in [
        ("observe_create","EXECUTE src","EXECUTE absent"),
        ("observe_create","BEGIN EXECUTE","DECLARE src text; BEGIN EXECUTE"),
        ("observe_create","EXECUTE src","EXECUTE src USING 1"),
        ("observe_create","RETURN SQLSTATE","RETURN absent"),
        ("signed_capture","to_jsonb(item)","to_jsonb(command)"),
        ("test_tag","DROP EVENT TRIGGER probe","DROP EVENT TRIGGER IF EXISTS probe"),
        ("analyze_literal","PREPARE literal_probe AS","PREPARE wrong AS"),
        ("sort_analysis","|| declarations ||","|| q ||"),
        ("cte_stage","IF execute_it","IF NOT execute_it"),
        ("values_stages","EXPLAIN ","EXPLAIN ANALYZE "),
        ("frame_observe","ORDER BY id","ORDER BY other"),
        ("describe_sql","DROP VIEW probe","DROP VIEW different"),
        ("inspect_sql","pg_temp.observed","pg_temp.other"),
    ]:
        require(before in src[name],(name,before))
        sql = src[name].replace(before,after)
        item = typed(binary,sql)
        for row in (item,typed(binary,item["canonical"])):
            require(not {"staticContract","commandContext"}.intersection(row["static"].get("bodyAssurance",{})),
                    (sql,row["static"]))
    path.write_text('{"tables":[]}')
    for name in ["observe_create","analyze_literal","signed_capture","test_tag","frame_observe"]:
        item, = json.loads(subprocess.check_output([binary,"--postgres-typed","--schema",path],
                                                  input=src[name], text=True, timeout=30))["statements"]
        require("staticContract" not in item["static"]["bodyAssurance"], (name,item["static"]))
        path2 = path.with_name("unbound.json")
        path2.write_text(json.dumps({"tables":[],"plpgsqlCommandText":"SELECT missing",
                                     "plpgsqlInitialCatalog":True}))
        row = assurance(binary,src[name],"contract",path2)
        if name in {"analyze_literal", "frame_observe"}:
            # Both first commands fail before installation. The checked
            # handlers return normally, once as text and once as JSON text.
            plan = name == "analyze_literal"
            expected = dict(command="PREPARE" if plan else "CREATE TEMP VIEW",
                            name="literal_probe" if plan else "framed",
                            stage="analysis", commandState="42703",
                            returned="42703" if plan else '["42703"]')
            require(row["status"] == "valid" and row["evidence"] == "declarative-derivation"
                    and row["dynamicCommandBinding"] == BINDING["prepare" if plan else "view"]
                    and row["sessionFailure"] == expected and row["externalConditions"], (name,row))
            path2.write_text(json.dumps({"tables": [], "plpgsqlCommandText": "SELECT missing"}))
            row = assurance(binary,src[name],"contract",path2)
        require(row["status"] != "valid" and "dynamicCommandBinding" not in row, (name,row))


def additional(pg, items):
    require(native(pg,"SHOW server_version_num") == "160015", "expected PostgreSQL 16.15")
    for name,_,pair,_ in items:
        for sql in pair:
            command = "BEGIN; SET LOCAL check_function_bodies=on;" + sql.rstrip(";") + ";"
            for query in ["SELECT 3 AS a","SELECT missing"]:
                command += "SELECT pg_temp." + name + "('" + query + "');"
            command += "SELECT count(*) FROM pg_prepared_statements; ROLLBACK;"
            require(native(pg,command).splitlines() == ["00000","42703","0"], (name,sql))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    items = pairs(args.binary)
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"schema.json"
        for name,rule,pair,rows in items:
            contracts = [unbound(name,rule,item) for item in rows]
            require(contracts[0] == contracts[1], (name,contracts))
            for sql in pair:
                checked(args.binary,sql,path,name,rule,contracts[0])
        guards(args.binary,items,path)
    # The command-binding and session-command gates replay the first 36
    # helpers with PostgreSQL. This one also covers two embedded declarations.
    with connection(args) as pg:
        additional(pg,items[36:])
    print("Checked 36 dynamic helpers and two additional declarations in both forms, with supplied invocations.")


if __name__ == "__main__":
    main()
