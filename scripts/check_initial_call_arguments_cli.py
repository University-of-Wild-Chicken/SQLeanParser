#!/usr/bin/env python3
"""Check initial CALL diagnostics by Parse and Describe only, with no Bind or Execute."""
import argparse
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_expressions_cli import typed
from check_initial_relation_audit_cli import check_tiers, public
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require


PROFILE = "sqlean-pg16-procedure-call-v0.1"


def expressions():
    """Cover positional, := and => forms of each PostgreSQL grammar family."""
    for test in ["IS NULL", "ISNULL", "IS NOT NULL", "NOTNULL",
                 "IS TRUE", "IS NOT TRUE", "IS FALSE", "IS NOT FALSE",
                 "IS UNKNOWN", "IS NOT UNKNOWN", "IS DISTINCT FROM DEFAULT",
                 "IS NOT DISTINCT FROM DEFAULT", "BETWEEN 1.25 AND DEFAULT",
                 "NOT BETWEEN 1.25 AND DEFAULT", "BETWEEN SYMMETRIC 1.25 AND DEFAULT",
                 "NOT BETWEEN SYMMETRIC 1.25 AND DEFAULT", "IN (DEFAULT)", "NOT IN (DEFAULT)",
                 "LIKE ANY (DEFAULT)", "IS DOCUMENT", "IS NOT DOCUMENT",
                 "IS NORMALIZED", "IS NFC NORMALIZED", "IS NOT NORMALIZED",
                 "IS NOT NFC NORMALIZED", "IS JSON", "IS NOT JSON"]:
        yield f"DEFAULT {test}", "42601"
    yield "DEFAULT LIKE ANY (SELECT)", "0A000"
    yield "NOT between", "42703"


def cases():
    yield "CALL no_matching_proc(*)", "42883"
    for expr, state in expressions():
        for label in ("", "arg := ", "arg => "):
            yield f"CALL no_matching_proc({label}{expr})", state
    yield from [
        ("CALL pg_catalog.count(*)", "42809"),
        ("CALL public.count(*)", "42883"),
        ("CALL no_schema.no_matching_proc(*)", "3F000"),
        ("CALL no_schema.no_matching_proc(a => 1, a => 2)", "42601"),
        ("CALL no_matching_proc(a => 1, 2)", "42601"),
        ("CALL no_matching_proc(x => 1, x => NOT missing_name)", "42703"),
        ("CALL no_matching_proc(DISTINCT 1)", "42883"),
        ("CALL no_matching_proc(ALL 1)", "42883"),
        ("CALL no_matching_proc(VARIADIC ARRAY[1,2])", "42883"),
        ("CALL no_matching_proc(1 ORDER BY missing_name)", "42883"),
        ("CALL no_matching_proc(1/0, DEFAULT IS TRUE)", "42601"),
        ("CALL no_matching_proc((SELECT no_column), DEFAULT IS NULL)", "0A000"),
        ("CALL no_matching_proc(DEFAULT IS NULL, (SELECT 1))", "42601"),
        ("CALL no_matching_proc('bad'::int, DEFAULT IS FALSE)", "22P02"),
        ("CALL no_matching_proc(DEFAULT::missing_type IS NULL)", "42704"),
        ("CALL no_matching_proc(unknown_col, DEFAULT IS TRUE)", "42703"),
        ("CALL no_matching_proc(1, NOT t.unknown_col)", "42P01"),
        ("CALL no_matching_proc(unknown_col IN (SELECT 1))", "0A000"),
        ("CALL no_matching_proc(unknown_col LIKE ANY (ARRAY[1]))", "42703"),
        ("CALL no_matching_proc(ARRAY(SELECT 1))", "0A000"),
        ("CALL no_matching_proc(EXISTS(SELECT 1))", "0A000"),
        ("CALL no_matching_proc(DEFAULT = ANY(SELECT 1))", "0A000"),
        ("CALL no_matching_proc(1 + (SELECT 1))", "0A000"),
        ("CALL no_matching_proc(" + "1," * 100 + "1)", "54023"),
        ("CALL no_matching_proc(" + "1," * 100 + "DEFAULT IS FALSE)", "42601"),
    ]


# Earlier argument placement and lookup must win over a later DEFAULT.
# All six previous gaps are now checked, including the inferred cast.
EARLY = [
    ("CALL no_matching_proc(sum(1), DEFAULT IS TRUE)", "42803"),
    ("CALL no_matching_proc(unnest(ARRAY[1]), DEFAULT IS TRUE)", "0A000"),
    ("CALL no_matching_proc(1 AND DEFAULT IS NULL)", "42804"),
    ("CALL no_matching_proc(unknown_func(), DEFAULT IS NULL)", "42883"),
    ("CALL int4(1)", "42809"),
    ("CALL widen($1::integer)", "42883"),
    ("CALL pg_catalog.int4(1)", "42809"),
    ("CALL public.int4(1)", "42883"),
    ("CALL absent(1, pg_catalog.unnest(ARRAY[1,2]), DEFAULT)", "0A000"),
    ("CALL absent(true, MIN(42))", "42803"),
    ("CALL absent(2 OR no_such_column)", "42804"),
    ("CALL absent(public.absent(), DEFAULT)", "42883"),
    ("CALL absent(DEFAULT IS NULL, AVG(1))", "42601"),
    ("CALL absent(AVG(1), DEFAULT IS NULL)", "42803"),
    ("CALL absent(MAX(DISTINCT 1))", "42803"),
    ("CALL absent(count(42))", "42803"),
    ("CALL absent(count(*))", "42803"),
    ("CALL absent(SUM('x'))", "42725"),
    ("CALL absent(AVG('12'))", "42725"),
    ("CALL absent(SUM(NULL))", "42725"),
    ("CALL absent(AVG(NULL))", "42725"),
    ("CALL absent(SUM(DISTINCT '12'), DEFAULT)", "42725"),
    ("CALL absent(42, SUM(3), unknown_func())", "42803"),
]


def describe(conn, sql):
    from psycopg import pq
    prepared = conn.pgconn.prepare(b"", sql.encode())
    if prepared.status == pq.ExecStatus.FATAL_ERROR:
        return prepared.error_field(pq.DiagnosticField.SQLSTATE).decode()
    require(prepared.status == pq.ExecStatus.COMMAND_OK, sql)
    require(conn.pgconn.describe_prepared(b"").status == pq.ExecStatus.COMMAND_OK, sql)
    return "00000"


def bound_cast(binary,conn,explicit):
    from psycopg import pq
    # Parse the same operand separately to check parameter inference.
    # Failed CALL analysis has no RowDescription to inspect.
    prepared = conn.pgconn.prepare(b"", b"SELECT $1::integer")
    require(prepared.status == pq.ExecStatus.COMMAND_OK,"failed to prepare the operand")
    operand = conn.pgconn.describe_prepared(b"")
    require(operand.status == pq.ExecStatus.COMMAND_OK and operand.nparams==1
            and operand.param_type(0)==23, "wrong inferred parameter OID")
    sql = "CALL widen($1::integer)"
    fresh,canonical = typed(binary,sql)
    require(fresh["inferredParameterTypes"]==["integer"] and "Extended protocol" in fresh["externalConditions"][-1],
            fresh)
    path = explicit.with_name("registry.json")
    path.write_text(json.dumps({"tables":[],"routineRegistry":{"searchPath":["public"],"definitions":[
        "CREATE PROCEDURE public.widen(bigint) LANGUAGE SQL AS 'SELECT 1'"]}}))
    for form in (sql,canonical):
        for schema in (None,path):
            cmd = [binary,"--assurance","contract","--param-types","int"]
            if schema:
                cmd.extend(["--schema",schema])
            proc = subprocess.run(cmd,input=form,text=True,capture_output=True,timeout=30)
            report = json.loads(proc.stdout)
            if schema:
                require(proc.returncode==0 and report["status"]=="valid"
                        and report["resolvedProcedure"]["inputTypes"]==["BIGINT"],report)
            else:
                require(proc.returncode==3 and report["status"]=="unsupported"
                        and report["diagnostic"]["code"]=="call_environment",report)


def controls(binary, conn, explicit):
    explicit.write_text('{"tables":[]}')
    invalid = list(cases())
    require(len(invalid) == len(set(invalid)) == 113, "incomplete CALL controls")
    require(len(EARLY)==23 and len(set(invalid+EARLY))==136,"incomplete first-error controls")
    for source, expected in invalid + EARLY:
        contract, canonical = typed(binary, source)
        second, again = typed(binary, canonical)
        require(contract == second and canonical == again, (source, contract, second))
        for form in dict.fromkeys([source, canonical]):
            require(describe(conn, form) == expected, (form, expected))
            result = {"status": "invalid", "profile": PROFILE, "code": "postgresql." + expected}
            check_tiers(public(binary, form, canonical, True), result, {"columns": []}, True, form)
    # Argument transformation can reject an expression even when no
    # declaration inventory or implicit built-in search path was supplied.
    independent = {
        "CALL no_matching_proc(DEFAULT IS NULL)": "42601",
        "CALL no_matching_proc(DEFAULT LIKE ANY (SELECT))": "0A000",
        "CALL no_matching_proc(NOT between)": "42703",
        "CALL no_matching_proc(1 AND DEFAULT IS NULL)": "42804",
        "CALL absent(2 OR no_such_column)": "42804",
        "CALL absent(DEFAULT IS NULL, AVG(1))": "42601",
    }
    for source in dict.fromkeys(["CALL no_matching_proc(*)", *independent, *(sql for sql,_ in EARLY)]):
        scoped, _ = typed(binary, source, explicit)
        if source in independent:
            require(scoped["status"] == "invalid" and
                    scoped["diagnostic"]["code"] == "postgresql." + independent[source], (source, scoped))
        elif source == "CALL no_matching_proc(*)":
            require(scoped["status"] == "invalid" and scoped["diagnostic"]["code"] == "call.aggregate_form"
                    and scoped["refutation"] == "all-call-registries" and "resolvedProcedure" not in scoped,
                    (source, scoped))
        elif source == "CALL widen($1::integer)":
            from check_initial_standalone_objects_cli import restore as prior_object
            prior = prior_object(scoped, "42883")
            require(prior["diagnostic"]["code"] == "call_environment"
                    and scoped["standaloneObjects"]["parameterOids"] == [23], (source, scoped))
        else:
            from check_role_routine_lookup_cli import restore
            prior = restore(scoped, dict(EARLY)[source])
            require(prior["diagnostic"]["code"] == "call_environment", (source, scoped))
    bound_cast(binary,conn,explicit)
    return len(invalid)+len(EARLY)


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory(prefix="sqlean-initial-call-") as tmp:
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
                             autocommit=True, options="-c default_transaction_read_only=on") as conn:
            require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
            count = controls(args.binary, conn, Path(tmp) / "explicit.json")
    print(f"PASS {count} initial CALL diagnostics, parameter inference and explicit schema opt-out")


if __name__ == "__main__":
    main()
