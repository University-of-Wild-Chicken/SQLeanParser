#!/usr/bin/env python3
"""Replay inline commands in a private PostgreSQL 16.15 cluster."""

import re

from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_plpgsql_control_entry_cli import REBOUND
from check_select_dependencies_cli import EMPTY
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance
from transition_replay import changed_inputs, execute, replay


INDICES = [8634, 8661, 8662, 8663, 8664, 8665, 29134, 29135, 29136, 29137, 29143]
GENERATED = []
PINS = (
    "b10549c383f3f3b68fb18aa091d7cbca1f8b73c9af06cb21315506f0d9b876b3",
    "d58d914057e35dc9aa2d3ce941b55d9694339dead83eb569d01a91b594bf833c",
    "420bf7f0b21573a8964187e5243d47615151c0f5c4b0aa6e30f90cc790dc3f9e",
    "fedc9391e6f98653eb62775ba447623efc838ebd7b7e26555e4e7f6013adaf08",
)


def changed():
    return changed_inputs(INDICES, {"42P01": [8634], "42704": [8661]})


def previous(row):
    requirement = row["inlineTransition"]["requirements"]
    message = ("This literal requires another SQL template grammar" if requirement["kind"] == "explained-population"
               else "The command text requires runtime evaluation")
    original = dict(assurance="declarative", diagnostic=dict(code="plpgsql_dynamic_sql", message=message),
                    evidence="none")
    if "inlineCompilation" in row:
        original["inlineCompilation"] = row["inlineCompilation"]
    original.update(profile=row["profile"], staticContract=requirement, status="unsupported")
    return original


def normalized(row):
    return {k: v for k, v in row.items() if k != "inlineCompilation"}


def spellings(binary, path, pairs, docs, baseline):
    for env in [EMPTY, dict(EMPTY, rawModeVariables=[])]:
        for n in (1, 2):
            rows = typed(binary, path, [pair[n] for pair in pairs], env)
            for a, b in zip(docs, rows, strict=True):
                expected = normalized(a["static"])
                if baseline and env != EMPTY:
                    del expected["staticContract"]
                require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] and
                        expected == normalized(b["static"]), ("changed command", a["source"]))
                comp = b["static"]["inlineCompilation"]
                require(comp["status"] == "valid" and comp["stage"] == "plpgsql-inline-compilation" and
                        comp["source"] and comp["source"].replace("'", "''") in b["source"]
                        if n == 2 else comp == a["static"]["inlineCompilation"], comp)


def both_tiers(binary, path, pairs, rows):
    direct(binary, path, pairs, list(map(normalized, rows)))


def temporary(db):
    name, column, text = db.execute("""
        SELECT relname, attname, pg_get_expr(conbin, conrelid) FROM pg_constraint
        JOIN pg_class ON conrelid=pg_class.oid JOIN pg_attribute ON attrelid=conrelid AND attnum=1
        WHERE conrelid='pg_temp.temptest'::regclass AND relpersistence='t' AND contype='c'
          AND atttypid='text'::regtype""").fetchone()
    match = re.fullmatch(r"\(col < '([^']+)'::text\)", text)
    require(match, text)
    draws = [s.split(":") for s in match[1].split("|")]
    require(sorted(int(i) for i, _ in draws) == list(range(1, 101)) and
            all(0 <= float(n) < 1 for _, n in draws), text)
    return dict(table=name, column=column, count=len(draws), dropAtCommit=True)


def observe(db, ast, query):
    # Both spellings are pinned before execution. No handler or validator
    # exists on either wrapper, and the private server has no TCP listener.
    upper = query.upper()
    temp = "TEMP TABLE" in upper
    with db.transaction(force_rollback=not temp):
        if " SERVER " in upper:
            wrapper = "dblink_fdw" if "DBLINK_FDW" in upper else "postgres_fdw"
            db.execute(f"CREATE FOREIGN DATA WRAPPER {wrapper} NO HANDLER NO VALIDATOR")
            if "ALTER SERVER" in upper:
                db.execute("CREATE SERVER loopback FOREIGN DATA WRAPPER postgres_fdw OPTIONS (dbname 'template1')")
        result = dict(state=execute(db, query))
        if result["state"] != "00000":
            return result
        if " SERVER " in upper:
            result["servers"] = [dict(name=n, wrapper=w, owner=o, options=[s.split("=", 1) for s in opts])
                                 for n, w, o, opts in db.execute("""
                SELECT srvname, fdwname, pg_get_userbyid(srvowner), srvoptions FROM pg_foreign_server
                JOIN pg_foreign_data_wrapper ON srvfdw=pg_foreign_data_wrapper.oid ORDER BY srvname""")]
        elif "COLLATION" in upper:
            row, = db.execute("""
                SELECT collname, nspname, pg_get_userbyid(collowner), collprovider, collisdeterministic,
                  CASE WHEN collencoding>=0 THEN pg_encoding_to_char(collencoding) END,
                  collcollate, collctype, colliculocale FROM pg_collation
                JOIN pg_namespace ON collnamespace=pg_namespace.oid WHERE nspname='public'""").fetchall()
            keys = ["name", "schema", "owner", "provider", "deterministic", "encoding", "collate", "ctype", "icu"]
            result["collation"] = dict(zip(keys, row, strict=True))
        else:
            require(temp, query)
            result["temporary"] = temporary(db)
    if temp:
        require(db.execute("SELECT to_regclass('pg_temp.temptest')").fetchone() == (None,), "ON COMMIT DROP")
    return result


def inspect(row, native):
    action = row["inlineTransition"]
    require((action["sqlstate"] or "00000") == native["state"], action)
    if "servers" in native:
        servers = action["outputForeignState"]["servers"]
        require([{k: s[k] for k in ("name", "wrapper", "owner", "options")} for s in servers] == native["servers"]
                and action["serverCommands"]["failedAt"] is None, action)
    elif "temporary" in native or "collation" in native:
        require(all(action[k] == v for k, v in native.items() if k != "state"), action)
    elif native["state"] == "42P01":
        require(action["failedAt"] == 1 and action["completed"] == 0 and action["missingRelation"] == "int8_tbl", action)
    else:
        require(action["missingRole"] == "regress_priv_group2", action)


def controls(args, db, path):
    query = "DO $$BEGIN EXECUTE current_setting('application_name'); END$$"
    doc, = typed(args.binary, path, [query], EMPTY)
    row = doc["static"]
    if args.baseline:
        require(row["status"] == "unsupported" and "inlineTransition" not in row, row)
        return
    require(row["status"] == "valid" and row["controlRule"] == "empty-setting-command"
            and row["priorDiagnostic"]["code"] == "plpgsql_dynamic_sql"
            and row["current"] == "" and row["setting"] == "application_name"
            and row["procedureOid"] == 2077 and row["externalConditions"], row)
    require(db.execute("SELECT current_setting('application_name')").fetchone() == ("",), "startup override")
    for text in (query, doc["canonical"]):
        require(execute(db, text) == "00000", text)
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL application_name = 'SELECT absent_column'")
            require(execute(db, text) == "42703", text)
    for schema in (None, EMPTY):
        command, cursor = typed(args.binary, path, [query, REBOUND], schema)
        require(command["static"] == row, command)
        failed = cursor["static"]
        require(failed["status"] == "invalid" and failed["diagnostic"]["code"] == "postgresql.34000"
                and failed["priorDiagnostic"]["code"] == "plpgsql_portal_rebinding"
                and failed["plpgsqlOpenPortals"] == [] and failed["absentPortal"] == "missing"
                and failed["externalConditions"], failed)
        for sql, item in [(query, command), (REBOUND, cursor)]:
            for spelling in (sql, item["canonical"]):
                for tier in ("contract", "checked"):
                    actual = assurance(args.binary, spelling, tier, path if schema else None)
                    original = item["static"]
                    status = original["status"]
                    if tier == "checked":
                        status = {"valid": "checked", "invalid": "rejected"}[status]
                    require(actual["status"] == status and actual["controlRule"] == original["controlRule"]
                            and actual.get("diagnostic") == original.get("diagnostic"), (spelling, tier, actual))
    # Rebinding looks up an existing cursor by name, even if the variable
    # originally pointed to the unnamed portal opened inside this block.
    for spelling in (REBOUND, cursor["canonical"]):
        require(execute(db, spelling) == "34000", spelling)
        with db.transaction(force_rollback=True):
            db.execute("DECLARE missing CURSOR FOR SELECT 42")
            require(execute(db, spelling) == "00000", spelling)
            require(db.execute("FETCH NEXT FROM missing").fetchall() == [], "other portal was not consumed")
        other, = typed(args.binary, path, [spelling], dict(EMPTY, plpgsqlOpenPortals=["missing"]))
        require(other["static"]["status"] == "unsupported" and
                other["static"]["diagnostic"]["code"] == "plpgsql_portal_rebinding", other)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls,
           spelling_check=spellings, direct_check=both_tiers)
