#!/usr/bin/env python3
"""Compare six installed polymorphic functions with their original two-target callers.

The standalone query and an invocation supplied with a declaration use
different API inputs. Preserve both observations and distinguish a valid
PL/pgSQL installation from a checked invocation of its body.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_language_routines_cli import SNAPSHOT_SQL
from check_polymorphic_search_path_cli import assurance, context, statements, typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_cli import sql_identifier
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import observe

INPUTS = "61e0cc767c2a05f486f79505fafb92efd311ec50055c5e626574011fa7b62439"

# Source language, definition line, SELECT line, expected ordered output values.
PAIRS = (
    ("sql", 6, 10, ["43", "5.5"]),
    ("sql", 15, 19, ["{43,44}", "{5.5,6.5}"]),
    ("sql", 23, 27, ["2", "4.5"]),
    ("plpgsql", 1575, 1580, ["{43,44}", "{5.5,6.5}"]),
    ("plpgsql", 1584, 1589, ["2", "4.5"]),
    ("plpgsql", 1595, 1600, ["{2,4}", "{4.5,7.7}"]),
)


def programs():
    for lang, line, use, values in PAIRS:
        name, file = ("polyf", "polymorphism.sql") if lang == "sql" else ("f1", "plpgsql.sql")
        source = "src/test/regress/sql/" + file
        rows = dict(statements(source))
        suffix = "[]" if values[0].startswith("{") else ""
        fields = [["int", "integer" + suffix], ["num", "numeric" + suffix]]
        yield dict(language=lang, name=name, source=source, definitionLine=line, callerLine=use,
                   definition=rows[line], caller=rows[use],
                   native=dict(sqlstate="00000", fields=fields, rows=[values]))


def snapshot(db):
    state, = db.execute(SNAPSHOT_SQL.format(existing="p.proname IN ('polyf','f1')")).fetchone()
    require(not state["existing"] and not state["libraries"] and state["creationSchema"] == "public"
            and state["searchPath"] == ["pg_catalog", "public"] and state["checkFunctionBodies"], state["existing"])
    state.update(closedLanguages=[lang["name"] for lang in state["languages"]], closedRoutines=["polyf", "f1"],
                 absentInternal=[], absentLibraries=[], transformTypeIds=[], transforms=[],
                 closedTransforms=False, libraries=[])
    return state


def reports(binary, tmp, schema, sql):
    tmp.write_text(json.dumps(schema))
    row = typed(binary, sql, tmp)
    contract, checked = [assurance(binary, sql, level, tmp) for level in ("contract", "checked")]
    require(row["static"] == contract, ("contract differs from typed report", sql, row["static"], contract))
    return row, contract, checked


def status(doc):
    return dict(status=doc["status"], code=doc.get("diagnostic", {}).get("code"), evidence=doc["evidence"])


def verify_caller(contract, checked, expected):
    if contract["status"] == "valid":
        columns = [(x["name"], x["type"]) for x in contract["outputColumns"]]
        normalized = [(name, "int32" if t == "integer" else t) for name, t in expected]
        require(columns == normalized and checked["status"] == "checked"
                and checked["outputColumns"] == contract["outputColumns"], (columns, expected))
    else:
        require(contract["status"] == "unsupported" and contract["evidence"] == "none"
                and contract["diagnostic"]["code"] == "function_signature"
                and checked["status"] == "rejected" and checked["diagnostic"]["code"] == "expanded.rejected",
                (contract, checked))


def verify_invocation(contract, checked, case):
    if case["language"] == "plpgsql":
        require(contract["stage"] == "plpgsql-creation" and contract["status"] == "valid"
                and checked["status"] == "checked", (contract, checked))
        contract, checked = contract["bodyAssurance"], checked["bodyAssurance"]
        if contract["status"] == "unsupported":
            require(contract["diagnostic"]["code"] == "routine_polymorphic_invocation"
                    and checked["status"] == "unsupported" and contract["evidence"] == checked["evidence"] == "none",
                    (contract, checked))
            return status(contract)
    require(contract["status"] == "valid" and checked["status"] == "checked"
            and contract["targetList"] == checked["targetList"], (contract, checked))
    targets = contract["targetList"]["targets"]
    require([[t["selectedCall"]["name"], t["selectedCall"]["type"]] for t in targets] == case["native"]["fields"]
            and all(t["routineLookup"]["name"] == case["name"] and t["routineLookup"]["schema"] == "public"
                    and t["routineLookup"]["searchPath"] == ["pg_catalog", "public"] for t in targets),
            (case, targets))
    return status(contract)


def installed_definition(binary, case):
    written = typed(binary, case["definition"])["canonical"]
    name = sql_identifier(case["name"])
    installed = written.replace(name, "public." + name, 1)
    require(installed != written, (case, written))
    return written, installed


def registration_controls(binary, tmp, state, case, installed):
    """A valid CREATE alone must never discharge a caller obligation."""
    lang = case["language"]
    if lang == "sql":
        state = dict(state, registerSql=True)
    doc = dict(context(case["caller"], [installed]), languageRoutineState=state)
    registry = doc["routineRegistry"]
    different = installed.replace("+ 1", "+ 2", 1)
    require(different != installed and " STRICT" not in installed, installed)
    variants = {
        "disabled": dict(languageRoutineState=dict(state, checkFunctionBodies=False)),
        "absent": dict(routineRegistry=dict(registry, definitions=[])),
        "strict": dict(routineRegistry=dict(registry, definitions=[installed.rstrip(";") + " STRICT;"])),
        "program": dict(routineRegistry=dict(registry, definitions=[different])),
        "path": dict(routineRegistry=dict(registry, searchPath=["pg_catalog"])),
        "extra": dict(unknownKey=True),
        "noCaller": {},
    }
    for key, update in variants.items():
        schema = dict(doc, **update)
        if key == "noCaller":
            del schema["routineNamedCall"]
        _, left, right = reports(binary, tmp, schema, case["definition"])
        for result, expect in ((left, "valid"), (right, "checked")):
            require(result["status"] == expect and result["outputRoutine"]["name"] == case["name"], (key, result))
            if key == "disabled":
                require(all(k not in result for k in ("bodyAssurance", "registeredCaller", "targetList")), (key, result))
            else:
                body = result["bodyAssurance"]
                require(result["stage"] == lang + "-creation" and body["status"] == "unsupported" and
                        body["evidence"] == "none" and
                        body["diagnostic"]["code"] == "routine_polymorphic_invocation" and
                        "registeredCaller" not in body and "targetList" not in body, (key, result))
        yield lang, key, left, right


def run(binary, bins, tmp, *, require_decisions=False):
    parser, server = digest(binary), digest(bins / "postgres")
    cases = list(programs())
    require(fingerprint(cases) == INPUTS, "changed upstream definition, caller or expected output")
    findings, syntax, checks, registered, controls = [], [], [], [], []
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, db.info.server_version)
        db.execute("SET LOCAL search_path TO public")
        state = snapshot(db)
        for case in cases:
            decl, query = case["definition"], case["caller"]
            written, installed = installed_definition(binary, case)
            printed = typed(binary, query)["canonical"]
            if require_decisions and case["definitionLine"] in (6, 1575):
                controls.extend(registration_controls(binary, tmp, state, case, installed))
            observations = []
            for definition, caller in ((decl, query), (written, printed)):
                native = observe(db, definition, caller)
                require(native == case["native"], ("changed native invocation", case, native))
                schema = context(caller, [installed])
                registry = dict(tables=[], routineRegistry=schema["routineRegistry"])
                stmt, direct, direct_checked = reports(binary, tmp, registry, caller)
                verify_caller(direct, direct_checked, native["fields"])
                if case["language"] == "plpgsql":
                    schema["languageRoutineState"] = state
                routine, result, checked = reports(binary, tmp, schema, definition)
                body = verify_invocation(result, checked, case)
                require(stmt["canonical"] == printed and routine["canonical"] == written, ("changed rendering", case))
                observations.append((stmt["ast"], routine["ast"], status(direct), status(direct_checked),
                                     status(result), body))
                checks.append((direct, direct_checked, result, checked))
                if require_decisions:
                    require(direct["status"] == body["status"] == "valid", (case, direct, body))
                    invoked = result.get("bodyAssurance", result)
                    require(direct["targetList"] == direct_checked["targetList"] == invoked["targetList"],
                            ("different target bindings", case, direct, invoked))
                    if case["language"] == "sql":
                        live = dict(schema, languageRoutineState=dict(state, registerSql=True))
                        _, result, checked = reports(binary, tmp, live, definition)
                    require(result["stage"] == case["language"] + "-creation" and result["status"] == "valid" and
                            checked["status"] == "checked" and result["outputRoutine"] == checked["outputRoutine"],
                            ("failed registration", case, result, checked))
                    row = result["outputRoutine"]
                    for creation in (result, checked):
                        nested = creation["bodyAssurance"]
                        require(nested["status"] == creation["status"] and
                                nested["stage"] == case["language"] + "-body" and
                                nested["targetList"] == direct["targetList"] and
                                nested["registeredCaller"] == dict(schema="public", name=case["name"], targets=2,
                                    inputOids=row["args"], resultOid=row["result"], strict=row["strict"]),
                                ("mismatched registry entry", case, nested))
                    registered.append((result, checked))
            require(observations[0] == observations[1], ("changed invocation on round trip", case))
            query_ast, decl_ast, direct, executable, declaration, body = observations[0]
            syntax.append((query_ast, decl_ast, written, printed))
            findings.append(dict(**case, installed=installed, standalone=direct, executable=executable,
                                 declaration=declaration, invocation=body))
    require(digest(binary) == parser and digest(bins / "postgres") == server, "changed executables")
    return dict(serverVersion=160015, binarySha256=parser, postgresSha256=server, driverSha256=digest(Path(__file__)),
                pairs=len(cases), inputsSha256=fingerprint(cases), syntaxSha256=fingerprint(syntax),
                reportsSha256=fingerprint(checks), nativeChecks=2*len(cases),
                assuranceChecks=8*len(cases) + (2*len(cases) if require_decisions else 0),
                **(dict(registeredSha256=fingerprint(registered), registeredSpellings=len(registered),
                        registrationControls=len(controls), controlsSha256=fingerprint(controls))
                   if registered else {}),
                standalone=Counter(x["standalone"]["status"] for x in findings),
                invocation=Counter(x["invocation"]["status"] for x in findings), findings=findings)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--report-json", type=Path)
    cli.add_argument("--require-decisions", action="store_true")
    args = cli.parse_args()
    with TemporaryDirectory() as folder:
        result = run(args.binary, args.local_bin, Path(folder) / "catalog.json",
                     require_decisions=args.require_decisions)
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["pairs"], "source pairs, standalone", result["standalone"], "invocation", result["invocation"])
