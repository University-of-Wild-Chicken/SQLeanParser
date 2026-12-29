#!/usr/bin/env python3
"""PostgreSQL 16 CALL argument analysis before routine lookup."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import checked_report
from check_assurance_cli import EXE
from check_initial_call_arguments_cli import describe
from check_initial_routine_options_cli import assurance
from check_initial_scalar_calls_cli import typed
from check_plpgsql_creation_actions_cli import inspect_creation, previous as previous_creation
from check_postgresql_cli import connection
from check_postgresql_production_pairs_cli import probes
from check_routine_removal_effects_cli import inspect as inspect_removal
from check_typed_production_incidence_cli import EMPTY

FINGERPRINT = "1d22de8794eae88cc566013b3d678d12583d4723ec35dca5c5040b1c51f08d7a"
NAME = "witness_1"


def inputs():
    grammar = probes() + probes(True)
    ids = [48, 480, 3535, 3536, 3541, 3546, 13732,
           *[start+i for start in (13767, 13832, 13897) for i in range(30) if i not in (4, 21)],
           13797, 13862, 18394, 18395, 18396]
    rows = [(str(i), grammar[i]["sql"]) for i in sorted(ids)]
    assert len(rows) == 96 and hashlib.sha256(json.dumps(rows).encode()).hexdigest() == FINGERPRINT
    return [q for _, q in rows]


def declarations():
    return ["CREATE PROCEDURE public.witness_1() LANGUAGE SQL AS $$SELECT 1$$",
            "CREATE PROCEDURE public.witness_1(witness_1 numeric) LANGUAGE SQL AS $$SELECT 1$$",
            *[f"CREATE FUNCTION public.witness_1({', '.join(['int'] * n)}) RETURNS int LANGUAGE SQL AS $$SELECT 1$$"
              for n in (1, 2, 3)]]


def wrapper(q, kind):
    if kind == "do":
        return "DO $$BEGIN " + q.rstrip(";") + "; END$$"
    if kind == "sql":
        return "CREATE PROCEDURE test_runner() LANGUAGE SQL AS $$" + q.rstrip(";") + "$$"
    return "CREATE PROCEDURE test_runner() LANGUAGE plpgsql AS $$BEGIN " + q.rstrip(";") + "; END$$"


def observation(db, q, kind):
    if kind == "call":
        return describe(db, q)
    with db.transaction(force_rollback=True):
        # The PL/pgSQL wrapper must install successfully. Only its invocation
        # can supply the expected deferred CALL argument error.
        if kind == "plpgsql":
            db.execute(q)
            q = "CALL test_runner()"
        try:
            db.execute(q)
            return "00000"
        except psycopg.Error as exc:
            return exc.sqlstate


def environment(definitions):
    return dict(EMPTY, routineRegistry=dict(searchPath=["public"], definitions=definitions,
                dropConditions=dict(mayDropAll=True, noDependents=True)))


def expected_code(report):
    code = report.get("diagnostic", {}).get("code")
    return {"call_missing": "42883", "drop_routine_missing": "42883",
            "drop_routine_kind": "42809"}.get(code, (code or "00000").removeprefix("postgresql."))


def verify_plpgsql(sql, result, checked, expected, supplied):
    creation = {k: v for k, v in result.items() if k != "bodyAssurance"}
    if supplied:
        # The supplied CALL registry alone lacks the validator snapshot.
        assert creation == previous_creation(dict(assurance="declarative")), (sql, creation)
        compiled = dict(creation, assurance="executable")
    else:
        # The compact profile can certify conditional installation separately.
        assert inspect_creation(creation) == dict(schema="public", name="test_runner", args=[],
                                                 kind="p", result=2278, set=False), (sql, creation)
        assert creation["staticContract"]["effect"]["replaceRequested"] is False
        assert creation["assurance"] == "declarative" and creation["status"] == "valid" and \
            creation["evidence"] == "declarative-derivation" and creation["typePrecision"] == "exact", (sql, creation)
        compiled = dict(creation, assurance="executable", status="checked", evidence="checker-acceptance",
                        typePrecision="family")
    messages = {"42601": "DEFAULT is not allowed in a CALL argument",
                "0A000": "A CALL argument cannot contain a subquery",
                "42703": "The CALL argument name has no visible binding"}
    body = dict(assurance="declarative", stage="plpgsql-body", profile="sqlean-pg16-routine-body-v0.1",
                status="invalid", evidence="none",
                diagnostic=dict(code="postgresql." + expected, message=messages[expected]))
    assert result["bodyAssurance"] == body, (sql, body, result)
    assert checked == dict(body, assurance="executable", status="rejected", creationAssurance=compiled), (sql, checked)


def verify(sql, kind, result, checked, expected, supplied):
    if kind == "plpgsql":
        return verify_plpgsql(sql, result, checked, expected, supplied)
    body = result.get("bodyAssurance", result)
    if kind == "do" and "inlineCompilation" in result:
        assert result["inlineCompilation"]["status"] == "valid"
    if not supplied and expected not in ("42601", "0A000", "42703"):
        if kind == "call" and sql.replace(" ", "").rstrip(";").endswith("(*)"):
            assert body["status"] == "invalid" and checked["status"] == "rejected"
            for report in (body, checked):
                assert report["refutation"] == "all-call-registries"
                assert report["diagnostic"]["code"] == "call.aggregate_form"
            return
        assert kind == "call" and expected == "42883"
        assert body["roleRoutineLookup"]["priorDiagnostic"]["code"] == "call_environment"
        assert body["roleRoutineLookup"] == checked["roleRoutineLookup"]
    for doc, yes, no in [(body, "valid", "invalid"), (checked, "checked", "rejected")]:
        assert doc["status"] == (yes if expected == "00000" else no), (sql, expected, doc)
        assert expected_code(doc) == expected, (sql, expected, doc)
        if expected == "00000" and kind == "call":
            assert doc["resolvedProcedure"]["name"] == NAME
            assert doc["resolvedProcedure"]["schema"] == "public"


def statements():
    for q in inputs():
        yield "drop" if q.startswith("DROP ") else "call", q
        if "DEFAULT" in q or "NOT BETWEEN" in q:
            for kind in ("sql", "plpgsql", "do"):
                yield kind, wrapper(q, kind)


def matrix(server, path):
    rows = list(statements())
    assert len(rows) == 357
    counts = Counter()
    for declared in ([], declarations()):
        with server.transaction(force_rollback=True):
            for ddl in declared:
                server.execute(ddl)
            path.write_text(json.dumps(environment(declared)))
            sources = [sql for _, sql in rows]
            first = list(typed(EXE, sources, path))
            renderings = [r["canonical"] for r in first]
            second = list(typed(EXE, renderings, path))
            for (kind, sql), a, b in zip(rows, first, second, strict=True):
                assert a["ast"] == b["ast"] and a["canonical"] == b["canonical"], (sql, a, b)
                for form, doc in [(sql, a), (a["canonical"], b)]:
                    with server.transaction(force_rollback=True):
                        code = observation(server, form, kind)
                    counts[code] += 1
                    verify(form, kind, doc["static"], assurance(EXE, form, "checked", path), code, True)
                    if not declared:
                        path.write_text(json.dumps(EMPTY))
                        item, = typed(EXE, [form], path)
                        if kind == "drop":
                            inspect_removal(item)
                            checked_report(EXE, path, form, item["static"])
                        else:
                            verify(form, kind, item["static"], assurance(EXE, form, "checked", path), code, False)
                        path.write_text(json.dumps(environment(declared)))
    assert counts == {"42601": 1296, "0A000": 48, "42703": 48,
                      "42883": 18, "00000": 14, "42809": 4}, counts
    return counts


def controls(server, path):
    path.write_text(json.dumps(EMPTY))
    for sql, code in [
        ("CALL p(true, DEFAULT IS NULL)", "42601"),
        ("CALL p((SELECT 1), DEFAULT IS NULL)", "0A000"),
        ("CALL p(DEFAULT IS NULL, (SELECT 1))", "42601"),
        ("CALL p(1 AND DEFAULT IS NULL)", "42804"),
        ("CALL p(DEFAULT::missing_type IS NULL)", "42704"),
        ("CALL p(no_function(), DEFAULT IS NULL)", "42883"),
        ("CALL p('bad'::integer, DEFAULT IS NULL)", "22P02"),
    ]:
        with server.transaction(force_rollback=True):
            assert observation(server, sql, "call") == code
        doc = assurance(EXE, sql, "contract", path)
        if code in ("42704", "42883", "22P02"):
            assert doc["roleRoutineLookup"]["priorDiagnostic"]["code"] == "call_environment"
            assert doc["externalConditions"]
        assert doc["status"] == "invalid" and expected_code(doc) == code
    # A bound boolean resolves the argument type. Only stock lookup rules
    # let us conclude that the target procedure does not exist.
    rich = path.with_name("variables.json")
    rich.write_text(json.dumps(dict(EMPTY, rawModeVariables=["v"])))
    for sql in [
        "DO $$DECLARE flag boolean; BEGIN CALL p(NOT flag); END$$",
        "CREATE PROCEDURE f(flag boolean) LANGUAGE SQL AS $$CALL p(NOT flag)$$",
        "CREATE PROCEDURE f(flag boolean) LANGUAGE plpgsql AS $$BEGIN CALL p(NOT flag); END$$",
        "DO $$BEGIN CALL p(NOT found); END$$",
    ]:
        deferred = "LANGUAGE plpgsql" in sql
        with server.transaction(force_rollback=True):
            if deferred:
                server.execute(sql)
            try:
                server.execute("CALL f(false)" if deferred else sql)
            except psycopg.Error as error:
                assert error.sqlstate == "42883", (sql, error)
            else:
                raise AssertionError(sql)
        stage = "sql-body" if "LANGUAGE SQL" in sql else "plpgsql-body"
        operand = "found" if "NOT found" in sql else "flag"
        for tier in ("contract", "checked"):
            pending = assurance(EXE, sql, tier, rich)
            assert pending["status"] == "unsupported" and "routineAnalysis" not in pending
            assert pending["diagnostic"]["code"] == "call_environment"
            result = assurance(EXE, sql, tier, path)
            assert result["status"] == ("invalid" if tier == "contract" else "rejected")
            assert result["diagnostic"]["code"] == "postgresql.42883"
            assert result["priorDiagnostic"] == pending["diagnostic"] and result["externalConditions"]
            assert result["routineAnalysis"] == dict(
                rule="boolean-call", stage=stage, sqlstate="42883",
                facts=dict(argumentOids=[16], operand=operand, target="p"))
            if deferred:
                assert result["creationAssurance"]["status"] == ("valid" if tier == "contract" else "checked")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    with connection(parser.parse_args()) as pg, TemporaryDirectory() as tmp, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
            autocommit=True, prepare_threshold=None) as db:
        assert db.info.server_version == 160015
        path = Path(tmp) / "schema.json"
        counts = matrix(db, path)
        controls(db, path)
    print("PostgreSQL 16.15 CALL argument and routine comparisons", dict(counts))


if __name__ == "__main__":
    main()
