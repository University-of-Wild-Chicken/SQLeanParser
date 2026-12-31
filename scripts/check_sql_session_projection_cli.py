#!/usr/bin/env python3
"""Project SQL-body session commands without supplying a session snapshot."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import checked_report
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_sql_bodies_cli import digest, invocation_receipt
from check_postgresql_grammar_cli import require
from check_sql_signature_obligations_cli import pinned


# Every key in the SQL session plan, with a legal value and where applicable
# a value rejected by its PostgreSQL check.
VALUES = (
    ("work_mem", "128kB", "63kB"),
    ("maintenance_work_mem", "2MB", "1023kB"),
    ("client_min_messages", "warning", "bogus"),
    ("search_path", "s", None),
    ("application_name", "projection", None),
    ("statement_timeout", "9s", "-1"),
    ("lock_timeout", "9s", "-1"),
    ("enable_nestloop", "off", "invalid"),
    ("enable_hashjoin", "off", "invalid"),
    ("extra_float_digits", "2", "4"),
    ("enable_seqscan", "off", "invalid"),
    ("synchronous_commit", "local", "invalid"),
)


def projection(body, tail="SELECT $1"):
    return "CREATE FUNCTION f(i int) RETURNS int LANGUAGE SQL AS $$" + body + "; " + tail + "$$;"


def cases():
    source = dict(zip(*pinned(), strict=True))[1]
    yield source, "upstream", "search_path", "s", "00000"
    for key, value, bad in VALUES:
        body = f"SET LOCAL {key}='{value}'; SHOW {key}"
        yield projection(body), "local", key, value, "00000"
        yield projection(body + f"; RESET {key}; SHOW {key}"), "restore", key, value, "00000"
        if bad:
            yield projection(body + f"; SET {key}='{bad}'; SHOW unbound.guc"), "refuse", key, bad, "22023"
    yield projection("SET work_mem='63kB'", "SHOW unbound.guc"), "missing", "work_mem", None, "42P13"


def execute(db, sql, kind, key, value, quote):
    phase = "validation"
    try:
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL quote_all_identifiers = " + quote)
            db.execute("SET LOCAL work_mem = '17MB'" if quote == "on" else "SET LOCAL work_mem = '3MB'")
            db.execute(sql)
            phase = "execution"
            call, expected = ("SELECT public.setter()", True) if kind == "upstream" else ("SELECT public.f(67)", 67)
            require(db.execute(call).fetchone() == (expected,), (sql, call))
            current, = db.execute("SHOW " + key).fetchone()
            if kind == "restore":
                db.execute("RESET " + key)
                require(current == db.execute("SHOW " + key).fetchone()[0], (sql, current))
            else:
                expected = '"s"' if key == "search_path" and quote == "on" else value
                require(current == expected, (key, quote, current, expected))
            return "00000", None
    except psycopg.Error as err:
        if kind == "refuse":
            require(err.diag.context == 'SQL function "f" statement 3', (sql, err.diag.context))
        return err.sqlstate, phase


def verify(args, db, path, sql, kind, key, value, expected):
    left, = typed(args.binary, path, [sql], {"tables": []})
    rendered = left["canonical"]
    right, = typed(args.binary, path, [rendered], {"tables": []})
    require(all(left[k] == right[k] for k in ("ast", "canonical", "static")), (sql, left, right))
    if kind == "upstream":
        review = invocation_receipt(digest(sql), digest(rendered), expected)
        require(review and review["query"] == "SELECT public.setter(); SHOW search_path", sql)
    doc = left["static"]
    phase = {"42P13": "validation", "22023": "execution", "00000": None}[expected]
    for form in (sql, rendered):
        checked_report(args.binary, path, form, doc)
        for quote in ("on", "off"):
            observed = execute(db, form, kind, key, value, quote)
            require(observed == (expected, phase), (kind, form, observed, expected, phase))
    require("changedSettings" not in doc and "sessionCommands" not in doc, doc)
    if args.baseline:
        require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "routine_utility_execution", doc)
        return doc["status"]
    require(doc["stage"] == "sql-body" and doc["externalConditions"] and
            doc.get("failurePhase") == phase and doc.get("failedStatement") == (3 if kind == "refuse" else None), doc)
    if phase:
        require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + expected, doc)
    else:
        require(doc["status"] == "valid", doc)
    if kind == "missing":
        require("settingPlan" not in doc, doc)
        return doc["status"]
    plan = doc["settingPlan"]
    sequence = {"upstream": ["SET"], "local": ["SET", "SHOW"],
                "restore": ["SET", "SHOW", "RESET", "SHOW"], "refuse": ["SET", "SHOW", "SET"]}[kind]
    require([(step["command"], step["key"]) for step in plan] == [(tag, key) for tag in sequence], doc)
    require(plan[0]["local"] == (kind != "upstream"), doc)
    if kind == "refuse":
        require(plan[-1]["action"] == dict(kind="refuse", sqlState=expected), doc)
    if kind == "restore":
        require(plan[2]["action"] == dict(kind="restore"), doc)
    if key == "search_path":
        require(plan[0]["action"] == dict(kind="identifier", name="s"), doc)
    elif kind != "refuse":
        require(plan[0]["action"] == dict(kind="display", value=value), doc)
    return doc["status"]


def stock_control(db, sql, item, failed, value):
    # The empty catalog also admits the stock validator. A successful
    # definition and a failed invocation are separate judgments here.
    creation = item["static"]
    require(creation["status"] == "valid" and creation["stage"] == "sql-creation" and
            creation["registration"] == "stock-sql-validator" and creation["externalConditions"] and
            "settingPlan" not in creation and "sessionCommands" not in creation, creation)
    body = creation["bodyAssurance"]
    commands = [] if failed == 1 else [dict(command="SET", rows=[])]
    if value == "1MB":
        commands.append(dict(command="SHOW", rows=[[value]]))
    require(body["stage"] == "sql-body" and body["externalConditions"] and "settingPlan" not in body
            and body["sessionCommands"] == commands and body.get("failedStatement") == failed, body)
    if failed:
        require(body["status"] == "invalid" and body["diagnostic"]["code"] == "postgresql.42704"
                and "changedSettings" not in body, body)
    else:
        require(body["status"] == "valid" and body["changedSettings"] == {
            "work_mem": dict(current=value, onCommit="4MB", onRollback="4MB")}, body)
    with db.transaction(force_rollback=True):
        require(db.execute("SHOW work_mem").fetchone() == ("4MB",), "unexpected stock work_mem")
        db.execute(sql)
        try:
            result = db.execute("SELECT public.f(67)").fetchone()
        except psycopg.Error as exc:
            require(failed and exc.sqlstate == "42704" and
                    exc.diag.context == f'SQL function "f" statement {failed}', (item, exc))
        else:
            require(not failed and result == (67,) and db.execute("SHOW work_mem").fetchone() == (value,), item)


def controls(args, path, db):
    binary = args.binary
    form = projection("SET LOCAL work_mem='1MB'; SHOW work_mem")
    probes = [projection("SHOW unbound.guc; SET work_mem='63kB'"),
              projection("SET LOCAL work_mem='1MB'; SHOW unbound.guc"),
              projection("SET work_mem FROM CURRENT"), projection("SHOW work_mem", "SELECT $2"),
              projection("SHOW work_mem", "SELECT 'invalid'"), form.replace("f(", "other.f("),
              form.replace("CREATE FUNCTION", "CREATE OR REPLACE FUNCTION")]
    stock = {} if args.baseline else {0: (1, None), 1: (2, None), 2: (None, "4MB"), 6: (None, "1MB")}
    for i, item in enumerate(typed(binary, path, probes, {"tables": []})):
        if i in stock:
            rendered, = typed(binary, path, [item["canonical"]], {"tables": []})
            require(all(item[k] == rendered[k] for k in ("ast", "canonical", "static")), (item, rendered))
            for sql in (probes[i], item["canonical"]):
                stock_control(db, sql, item, *stock[i])
            continue
        require(item["static"]["status"] == "unsupported" and "settingPlan" not in item["static"], item)
    for env in (dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[])),
                dict(tables=[dict(name="t", columns=[dict(name="i", type="int")])])):
        item, = typed(binary, path, [form], env)
        require(item["static"]["status"] == "unsupported" and "settingPlan" not in item["static"], item)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin", type=Path, required=True)
    ap.add_argument("--binary", type=Path, default=EXE)
    ap.add_argument("--baseline", action="store_true")
    args = ap.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        counts = Counter(verify(args, db, path, *case) for case in cases())
        controls(args, path, db)
    expected = {"unsupported": 36} if args.baseline else {"valid": 25, "invalid": 11}
    require(counts == expected, counts)
    print("One vendored and 35 generated SQL session bodies, both spellings, two session images, nine controls", counts)


if __name__ == "__main__":
    main()
