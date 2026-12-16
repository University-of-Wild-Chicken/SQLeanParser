#!/usr/bin/env python3
"""Catalog-independent utility checks against a private PostgreSQL 16.15 backend.

Execute only pinned, malformed maintenance options. Every definition,
setting and invocation runs in a rollback-only transaction. Negative
controls for unknown context are checked in SQLean alone.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_initial_definitions_cli import typed
from check_initial_routine_options_cli import assurance, fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes


PROFILE = "sqlean-pg16-utility-options-v0.1"
REVIEWED = "06f2e745a08fc9db9e71bccc062bc824f62897a104556fb4cdb99d7308510833"
PRODUCTIONS = {
    "00000": [137],
    "22007": [616, 617, 645, 646, 652],
    "22023": [621],
    "42601": [270, 332, 2058, 4227, 4231, 4233, 4236, 4817, 4819, 18202, 18221,
              18222, 18223, 18224, 18229, 18231],
    "42P17": [330],
    "42P13": [2791, 2792],
    "0A000": [2265],
}
INTERVALS = [
    (f"SET TIME ZONE INTERVAL 'mystery_{n}'" + field, state)
    for field, limit in [("", 9223372036854), (" HOUR", 2562047788),
                         (" MINUTE", 153722867280), (" HOUR TO MINUTE", 153722867280)]
    for n, state in [(limit, "22007"), (limit + 1, "22015")]
]
EXTRA = [
    *INTERVALS,
    ("CREATE TEXT SEARCH DICTIONARY e (Stem=true, alt=12)", "42P17"),
    ("SET TIME ZONE INTERVAL 'mystery_7' MINUTE", "22007"),
    ("SET NAMES 'bogus_8'", "22023"),
    ("CLUSTER (FORMAT csv) unknown_relation", "42601"),
    ("SET LOCAL NAMES 'not_an_encoding'", "22023"),
    ("SET SESSION TIME ZONE INTERVAL 'bogus_8' HOUR", "22007"),
    ("REINDEX (CONCURRENTLY, FORMAT) TABLE missing", "42601"),
    ("REINDEX (CONCURRENTLY, VERBOSE 2) SYSTEM", "42601"),
    ("CLUSTER (VERBOSE 'yes') work.a", "42601"),
    ("CLUSTER (VERBOSE, CONCURRENTLY) no_table", "42601"),
    ("CREATE TEXT SEARCH DICTIONARY d (word)", "42P17"),
    ("CREATE TEXT SEARCH CONFIGURATION d (bad, alt=12)", "42601"),
    ("CREATE FOREIGN TABLE x (LIKE missing INCLUDING ALL) SERVER no_server", "0A000"),
    ("CREATE SEQUENCE seq CACHE 2 CACHE 3", "42601"),
    ("CREATE SEQUENCE fresh START WITH 5 START 6", "42601"),
    ("CREATE SEQUENCE another INCREMENT 3 INCREMENT 7", "42601"),
    ("CREATE SEQUENCE witness_1 MINVALUE 0 NO MINVALUE", "42601"),
    ("CREATE SEQUENCE witness_1 INCREMENT 0 CYCLE NO CYCLE", "42601"),
    ("CREATE SEQUENCE witness_1 MAXVALUE 1 NO MAXVALUE", "42601"),
    ("CREATE SEQUENCE witness_1 AS SMALLINT AS INTEGER", "42601"),
    ("CREATE SEQUENCE witness_1 RESTART RESTART 2", "42601"),
    ("CREATE SEQUENCE absent.s AS text", "22023"),
    ("CREATE SEQUENCE absent.s INCREMENT 0", "22023"),
    ("CREATE SEQUENCE s INCREMENT 9223372036854775808", "22003"),
    ("CREATE SEQUENCE s AS text", "22023"),
    ("CREATE SEQUENCE x AS smallint MAXVALUE 60000", "22023"),
    ("CREATE AGGREGATE foo (extra=NONE, other=NONE)", "42P13"),
    ("CREATE AGGREGATE witness_1 ( * ) ( witness_1 , witness_1 );", "42P13"),
]
BODIES = [
    ("SHOW ALL", "00000"),
    ("SHOW server_version", "00000"),
    ("SET TIME ZONE INTERVAL 'mystery_2562047789' HOUR", "22015"),
    ("SET NAMES 'bogus_8'", "22023"),
    ("SET TIME ZONE INTERVAL 'mystery_7' MINUTE", "22007"),
    ("SHOW ALL; SET NAMES 'bogus_8'", "22023"),
    ("REINDEX (FORMAT) INDEX x", "42601"),
    ("CLUSTER (FORMAT) missing", "42601"),
    ("CREATE SEQUENCE witness_1 CYCLE CYCLE", "42601"),
    ("CREATE FOREIGN TABLE f (LIKE absent) SERVER no_server", "0A000"),
    ("CREATE TEXT SEARCH CONFIGURATION c (bad)", "42601"),
]
OUTSIDE = [
    "CLUSTER (VERBOSE false) missing",
    "REINDEX (TABLESPACE nowhere, FORMAT) INDEX missing",
    "CREATE SEQUENCE IF NOT EXISTS witness_1 CYCLE CYCLE",
    "CREATE SEQUENCE IF NOT EXISTS absent.s AS text",
    "CREATE SEQUENCE x AS unseen_type",
    "CREATE FOREIGN TABLE IF NOT EXISTS witness_1 (LIKE absent) SERVER no_server",
    "CREATE TYPE choice AS ENUM ('a', 'a')",
    "CREATE TYPE t AS RANGE (unknown)",
    "SET TIME ZONE INTERVAL 'year_5'",
    "SET NAMES 'latin_1'",
    "SET NAMES 'win_1252'",
    "SHOW unknown_setting",
    "SHOW trace_sort",
    "RESET ALL",
    "CREATE FUNCTION f() RETURNS void LANGUAGE sql AS $$RESET ALL$$",
    "CREATE FUNCTION f() RETURNS void LANGUAGE sql AS $$SET NAMES 'utf8'$$",
]
EMPTY = {"tables": []}
SHADOW = {"tables": [{"name": "witness_1", "columns": [{"name": "id", "type": "int"}]}]}
COLUMNS = [{"name": name, "type": "text", "nullable": name != "name"}
           for name in ("name", "setting", "description")]


def cases():
    inputs = probes() + probes(True)
    for state, ids in PRODUCTIONS.items():
        for index in ids:
            row = inputs[index]
            require(row["mode"] == "default", index)
            yield (row["sql"], state, "standalone", "", 1)
    for sql, state in EXTRA:
        yield (sql, state, "standalone", "", 1)
    for body, state in BODIES:
        site = "body" if body.startswith(("SHOW", "SET")) else "pending"
        for header, call in [("FUNCTION u() RETURNS void", "SELECT u()"),
                             ("PROCEDURE u()", "CALL u()")]:
            yield ("CREATE " + header + " LANGUAGE SQL AS $$" + body + "$$",
                   state, site, call, body.count(";") + 1)
        yield ("CREATE FUNCTION u() RETURNS int LANGUAGE SQL AS $$" + body + "$$",
               "42P13", site, "", body.count(";") + 1)
        yield ("CREATE FUNCTION u() RETURNS void LANGUAGE SQL BEGIN ATOMIC " + body + "; END",
               "0A000", "atomic", "", body.count(";") + 1)


def pairs(binary):
    rows = [(case, typed(binary, case[0])[1]) for case in cases()]
    controls = [(case[0], canonical) for case, canonical in rows]
    require(fingerprint(controls) == REVIEWED, ("unreviewed utility pairs", fingerprint(controls)))
    return rows


def native(db, text, call, site):
    import psycopg
    with db.transaction(force_rollback=True):
        try:
            cursor = db.execute(text)
        except psycopg.Error as err:
            require(not call, (text, "unexpected failure at creation", err.sqlstate))
            return err.sqlstate
        if call:
            try:
                db.execute(call)
            except psycopg.Error as err:
                return err.sqlstate
        elif site == "standalone":
            cols = [(d.name, d.type_code) for d in cursor.description or []]
            require(cols == [(c["name"], 25) for c in COLUMNS] and cursor.fetchall(), (text, cols))
        return "00000"


def check(model, case, checked=False):
    sql, state, site, call, index = case
    status = ("checked" if checked else "valid") if state == "00000" else ("rejected" if checked else "invalid")
    if site == "pending":
        require(model["status"] == "unsupported" and
                model["diagnostic"]["code"] == "language_routine.catalog", (sql, model))
        require("outputLanguageRoutines" not in model, model)
        model = model["staticContract"]
        require(model["kind"] == "utility" and model["obligations"] and model["conditions"], model)
        status = "valid" if state == "00000" else "invalid"
    require(model["status"] == status, (sql, model))
    if state != "00000":
        require(model["diagnostic"]["code"] == "postgresql." + state, (sql, model))
    if site == "atomic":
        return
    require(model["profile"] == PROFILE, (sql, model))
    if site != "pending":
        require(model["externalConditions"], model)
    if site == "standalone":
        if state == "00000":
            require(model["outputColumns"] == COLUMNS and model["commandTag"] == "SHOW" and
                    model["catalogUnchanged"] and "resultRows" not in model, model)
        return
    require(model["stage"] == "sql-body" and model["utilityStatement"] == index, model)
    if state == "00000":
        require(not model["outputColumns"] and "failurePhase" not in model, model)
    else:
        require(model["failurePhase"] == ("invocation" if call else "validation"), model)


def run(binary, bins):
    controls = pairs(binary)
    for case, canonical in controls:
        if case[:2] in INTERVALS:
            for text in (case[0], canonical):
                for tier in ("contract", "checked"):
                    item = assurance(binary, text, tier)
                    require(item["diagnostic"]["code"] == "postgresql." + case[1], (text, item))
    with TemporaryDirectory() as tmp, local_cluster(bins) as db:
        path = Path(tmp) / "tables.json"
        require(db.execute("SHOW check_function_bodies").fetchone() == ("on",), "validator disabled")
        for context in (EMPTY, SHADOW):
            path.write_text(json.dumps(context))
            with db.transaction(force_rollback=True):
                if context == SHADOW:
                    db.execute("CREATE TABLE witness_1(id int)")
                    db.execute("CREATE TEXT SEARCH DICTIONARY witness_1 (TEMPLATE=pg_catalog.simple)")
                    db.execute("CREATE TEXT SEARCH CONFIGURATION witness_1 (COPY=pg_catalog.simple)")
                    db.execute("CREATE FUNCTION witness_1(int) RETURNS int LANGUAGE sql RETURN 1")
                for case, canonical in controls:
                    for sql in (case[0], canonical):
                        item, rendered = typed(binary, sql, path)
                        require(rendered == canonical and item == assurance(binary, sql, "contract", path), sql)
                        check(item, case)
                        check(assurance(binary, sql, "checked", path), case, True)
                        state = native(db, sql, case[3], case[2])
                        require(state == case[1], (sql, state, item))
            for source in OUTSIDE:
                for text in (source, typed(binary, source)[1]):
                    item = typed(binary, text, path)[0]
                    require(item["status"] == "unsupported" and "staticContract" not in item, (text, item))
        path.write_text(json.dumps({"tables": [], "routineRegistry": {"definitions": [], "searchPath": ["public"]}}))
        require(typed(binary, "SHOW ALL", path)[0]["status"] == "unsupported", "non-table context")
    print("PASS: two catalog contexts, both spellings and tiers", dict(Counter(c[2] for c, _ in controls)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    run(args.binary, args.local_bin)
