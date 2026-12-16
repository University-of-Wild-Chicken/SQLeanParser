#!/usr/bin/env python3
"""Compare ALTER DATABASE option order, binary casts and foreign table checks
in a rollback-only local PostgreSQL 16.15 database. No cluster creation,
removal or database moves are issued as SQL. Qualified view/index diagnostics
are checked separately by the existing guarded cast-input gate.
"""
import argparse
from pathlib import Path
import json
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_cast_inputs_cli import CASES as CASTS
from check_initial_database_transitions_cli import CASES as DATABASES, local_cluster
from check_initial_definitions_cli import typed
from check_initial_routine_options_cli import fingerprint, assurance
from check_postgresql_grammar_cli import require


PROFILE = "sqlean-pg16-catalog-checks-v0.1"
PIN = "65b4c5c179b710b91eaaeb7f8894e3c38a3f80ab87e1ba9a3015a0ff50bbb349"
FLAGS = [(q, c) for q, c in DATABASES if q.startswith("ALTER DATABASE") and
         (c == "42601" or c == "22023" and "LIMIT -" in q)]
TYPES = [(q, c) for q, c in CASTS if q.startswith(("CREATE CAST", "CREATE FOREIGN TABLE"))
         and c in ("42P17", "42701", "42804")]
LIMITS = [
    ("ALTER DATABASE some_absent_database CONNECTION LIMIT -2147483648", "42601"),
    ("ALTER DATABASE some_absent_database CONNECTION LIMIT -2147483647", "22023"),
    ("ALTER DATABASE some_absent_database CONNECTION LIMIT 2147483648", "42601"),
    ("ALTER DATABASE some_absent_database CONNECTION LIMIT -7 CONNECTION LIMIT 1", "42601"),
    ("ALTER DATABASE some_absent_database ALLOW_CONNECTIONS TRUE ALLOW_CONNECTIONS FALSE", "42601"),
]
OUTSIDE = [
    "ALTER DATABASE some_absent_database CONNECTION LIMIT -1",
    "CREATE CAST (regclass AS regtype) WITHOUT FUNCTION",
    "CREATE CAST (date AS uuid) WITH INOUT",
    "TRUNCATE pg_catalog.pg_class",
    "TRUNCATE pg_indexes",
    "CREATE FOREIGN TABLE IF NOT EXISTS f (d date DEFAULT 0, d integer) SERVER absent_server",
]
EMPTY = {"tables": []}
SHADOW = {"tables": [{"name": "f", "schema": "public", "exposeUnqualified": True,
                      "columns": [{"name": "id", "type": "int"}]}]}


def controls():
    for sql, code in FLAGS + TYPES + LIMITS:
        yield sql, code, EMPTY, ""
    for sql, code in TYPES:
        if sql.startswith("CREATE FOREIGN TABLE f ("):
            yield sql, ("42P07" if code == "42804" else code), SHADOW, ""
    for statement, code in FLAGS[:2] + [("CREATE CAST (numeric AS uuid) WITHOUT FUNCTION", "42P17"),
                                        ("CREATE FOREIGN TABLE f (d date DEFAULT 0, d integer) SERVER absent_server",
                                         "42701")]:
        for head, call in [("FUNCTION f() RETURNS void", "SELECT f()"), ("PROCEDURE p()", "CALL p()")]:
            yield "CREATE " + head + " LANGUAGE SQL AS $$" + statement + "$$", code, EMPTY, call


def check(result, state, call="", checked=False, conditional=False):
    if conditional or call:
        require(result["status"] == "unsupported", result)
        contract = result["staticContract"]
        require(contract["conditions"] and contract["obligations"] and contract["kind"] == "utility"
                and contract["status"] == "invalid" and contract["stage"] == ("sql-body" if call else "statement")
                and contract["failurePhase"] == ("invocation" if call else "catalog-check"), contract)
        if call:
            require(result["diagnostic"]["code"] == "language_routine.catalog", result)
        result = contract
    else:
        require(result["status"] == ("rejected" if checked else "invalid") and
                result["externalConditions"] and result["refutation"] == "catalog-check", result)
    require(result["profile"] == PROFILE and result["diagnostic"]["code"] == "postgresql." + state, result)


def native(conn, sql, state, context, call):
    import psycopg
    with conn.transaction(force_rollback=True):
        if context == SHADOW:
            conn.execute("CREATE TABLE public.f(id int)")
        if call:
            conn.execute(sql)
        try:
            conn.execute(call or sql)
        except psycopg.Error as exc:
            require(exc.sqlstate == state, (sql, call, state, exc.sqlstate))
            return
        raise AssertionError(("unexpected success", sql, call))


def run(binary, bins):
    cases = [(case, typed(binary, case[0])[1]) for case in controls()]
    require(fingerprint([(case[0], canonical) for case, canonical in cases]) == PIN,
            "unreviewed catalog check controls")
    with TemporaryDirectory() as tmp, local_cluster(bins) as conn:
        path = Path(tmp) / "snapshot.json"
        with conn.transaction(force_rollback=True):
            # The catalog already contains these casts. Physical compatibility
            # is checked before a duplicate entry can be reported.
            for sql, code in TYPES:
                if code == "42P17":
                    require(sql.endswith(" WITHOUT FUNCTION"), sql)
                    conn.execute(sql.removesuffix(" WITHOUT FUNCTION") + " WITH INOUT")
            for (source, state, context, call), canonical in cases:
                path.write_text(json.dumps(context))
                for sql in (source, canonical):
                    result, form = typed(binary, sql, path)
                    require(form == canonical and result == assurance(binary, sql, "contract", path), sql)
                    for checked, item in [(False, result), (True, assurance(binary, sql, "checked", path))]:
                        check(item, state, call, checked, state == "42804")
                    native(conn, sql, state, context, call)
        path.write_text(json.dumps(EMPTY))
        for source in OUTSIDE:
            for sql in (source, typed(binary, source)[1]):
                r, _ = typed(binary, sql, path)
                if source == "TRUNCATE pg_indexes":
                    # A bare relation still uses the supplied table resolution
                    # profile. Only explicitly qualified views get a kind check.
                    require(r["status"] == "invalid" and r["diagnostic"]["code"] == "truncate_target", r)
                else:
                    require(r["status"] == "unsupported", (sql, r))
                require("staticContract" not in r and r["profile"] != PROFILE, (sql, r))
    print(f"Passed {len(cases)} catalog check pairs and {len(OUTSIDE)} exclusions")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    run(args.binary, args.local_bin)
