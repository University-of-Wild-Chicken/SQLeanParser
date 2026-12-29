#!/usr/bin/env python3
"""Compare Handler grammar pairs against isolated PostgreSQL 16.15 catalogs."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_production_pairs_cli import probes

IDS = [55, 59, 305, *range(2134, 2144), 2446, 2447, 4811, 4812, 4813]
PIN = "5d7448da5850679fd5edc52ce334aa28d8745e4861ab29fd0b0238169c41ad04"
EXCLUDED = {59, 4811, 4812, 4813}
OUTCOMES = {
    "absent": "1e055ed6c5fa11bc8e5617464d3b274d68b0c3c75f01d08a94044fa6d7725611",
    "language": "cf932f01aac8fd09e0d08e84d5697ed24b86cd7c7ed5c374c266bb5d84dfde95",
    "replace": "7c6562e9ea0fb3e9afb62be402d5bad112b9ea4c2324609cdf65a0e00b481786",
    "index": "ffec2c3a0a75e3b9068b28056371d7809d8ec44fe03dca59cef1b02f06adcfda",
    "table": "286ae479e7efb29abd2706e04f005e5c20697eef75fe91123728fd274b0546ec",
    "observer": "f1e50995e24bf9a83f05e591aed3514b134dd692894007a64502fcec95a6d934",
    "local_database": "500532739bedbe457a5930aa5fc8857118c9ecf6838dbdbb4ffd90f94ed46312"
}


def authorize(pairs):
    if digest(pairs) != PIN or [i for i, _, _ in pairs] != IDS:
        raise AssertionError("Unreviewed Handler statements")


# The handlers are PostgreSQL's installed PL/pgSQL and AM entry points.
# The gate registers their signatures without invoking the new language.
PL = """CREATE SCHEMA witness_1;
    SET LOCAL search_path TO witness_1,pg_catalog,public;
    CREATE FUNCTION witness_1.witness_1() RETURNS language_handler AS '$libdir/plpgsql','plpgsql_call_handler' LANGUAGE C;
    CREATE FUNCTION witness_1.witness_1(internal) RETURNS void AS '$libdir/plpgsql','plpgsql_inline_handler' LANGUAGE C;
    CREATE FUNCTION witness_1.witness_1(oid) RETURNS void AS '$libdir/plpgsql','plpgsql_validator' LANGUAGE C"""
SCENARIOS = {
    "absent": "",
    "language": PL,
    "replace": PL + "; CREATE LANGUAGE witness_1 HANDLER witness_1",
    "index": """CREATE SCHEMA witness_1; SET LOCAL search_path TO witness_1,pg_catalog,public;
        CREATE FUNCTION witness_1.witness_1(internal) RETURNS index_am_handler AS 'bthandler' LANGUAGE internal""",
    "table": """CREATE FUNCTION public.witness_1(internal) RETURNS table_am_handler
        AS 'heap_tableam_handler' LANGUAGE internal""",
    "observer": "CREATE ROLE reader; SET LOCAL ROLE reader",
}


def scenarios(db):
    for mode, setup in SCENARIOS.items():
        with db.transaction(force_rollback=True):
            if setup:
                db.execute(setup)
            yield mode, db
    expected, = db.execute("SELECT current_setting('data_directory')").fetchone()
    db.execute("CREATE DATABASE witness_1")
    with psycopg.connect(host=db.info.host, port=db.info.port, user=db.info.user, dbname="witness_1",
                         autocommit=True, prepare_threshold=None) as conn:
        if conn.execute("""SELECT current_setting('data_directory')=%s AND current_setting('listen_addresses')=''
            AND inet_server_addr() IS NULL AND inet_client_addr() IS NULL AND current_database()='witness_1'
            AND current_user=session_user AND current_user='sqlean_test'""", (expected,)).fetchone() != (True,):
            raise AssertionError("Unexpected server or database")
        conn.execute("SET statement_timeout='8s'")
        with conn.transaction(force_rollback=True):
            conn.execute(PL)
            yield "local_database", conn


def inventory(db):
    from check_handler_cli import ROLES, SQL_AM, SQL_LANG
    state, = db.execute(ROLES).fetchone()
    state["closedFunctions"] = ["witness_1"]
    state["catalogSchemas"] = [n for n, in db.execute("SELECT nspname FROM pg_namespace ORDER BY nspname")]
    state["functions"] = [row for row, in db.execute("""SELECT json_build_object('oid',p.oid::bigint,
        'schema',n.nspname,'name',p.proname,'kind',p.prokind,
        'args',array(SELECT a::bigint FROM unnest(p.proargtypes) a),'result',p.prorettype::bigint,
        'setResult',p.proretset,'volatility',p.provolatile,'owned',pg_has_role(p.proowner,'USAGE'),
        'executable',has_function_privilege(p.oid,'EXECUTE'),'pinned',p.oid < 12000)
        FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace WHERE p.proname='witness_1' ORDER BY p.oid""")]
    state["languages"], = db.execute(SQL_LANG).fetchone()
    state["methods"], = db.execute(SQL_AM).fetchone()
    # Only this conversion name is involved, and no pair in the cohort
    # denotes a valid encoding, so no default-conversion lookup can succeed.
    assert not db.execute("SELECT 1 FROM pg_conversion WHERE conname='witness_1'").fetchall()
    state["conversions"] = []
    return dict(tables=[], handlerState=state)


def controls(mode, state):
    if mode == "language":
        legacy = deepcopy(state)
        del legacy["handlerState"]["catalogSchemas"]
        yield "CREATE LANGUAGE lang HANDLER witness_1", legacy, "valid"
        yield "CREATE LANGUAGE lang HANDLER missing.witness_1", legacy, "unsupported"
        damaged = deepcopy(state)
        damaged["handlerState"]["catalogSchemas"].remove("witness_1")
        yield "CREATE LANGUAGE lang HANDLER witness_1", damaged, "invalid"
        yield "CREATE LANGUAGE lang HANDLER witness_1", dict(tables=[], unrelated=[]), "unsupported"


def observe(db, sql):
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql)
        except psycopg.Error as exc:
            return exc.sqlstate, None
        return "00000", inventory(db)


def compact(i, item):
    doc = item["static"]
    from check_handler_registration_cli import GENERATED, inspect
    if i in GENERATED:
        state = {2137: "3F000", 2140: "0A000", 2447: "3F000"}.get(i, "42883")
        assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + state
        assert doc["externalConditions"]
        inspect(doc, dict(state=state))
    spec = doc["staticContract"]
    (op, attrs), = item["ast"]["handlerDDL"]["cmd"].items()
    assert spec["kind"] == "handler-prerequisites" and spec["operation"] == op
    assert "handlerState" in spec["obligations"] and spec["conditions"]
    assert all(spec[k] == v for k, v in attrs.items())
    assert "outputHandlerState" not in doc
    if i in EXCLUDED:
        assert doc["status"] == "invalid" and doc["refutation"] == "all-handler-catalogs"
        assert spec["obstruction"] == doc["diagnostic"]["code"] == "handler.encoding"
    else:
        if i not in GENERATED:
            assert doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "handler.catalog"
        assert spec["obstruction"] is None


def compare(i, doc, observed):
    code, after = observed
    assert "staticContract" not in doc
    if code == "00000":
        assert doc["status"] == "valid", (i, doc)
        result = deepcopy(doc["outputHandlerState"])
        for key in ("languages", "methods"):
            result[key].sort(key=lambda row: row["name"])
        assert result == after["handlerState"], (i, result, after)
    else:
        assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code, (i, code, doc)
        assert "outputHandlerState" not in doc


def run(path, db):
    catalog = probes() + probes(True)
    assert all(catalog[i]["mode"] == "default" for i in IDS)
    sql = [catalog[i]["sql"] for i in IDS]
    left = typed(EXE, path, sql, {"tables": []})
    canonical = [r["canonical"] for r in left]
    pairs = list(zip(IDS, sql, canonical, strict=True))
    authorize(pairs)
    right = typed(EXE, path, canonical, {"tables": [], "rawModeVariables": []})
    for (i, s, _), a, b in zip(pairs, left, right, strict=True):
        assert a["ast"] == b["ast"] and a["static"] == b["static"], i
        compact(i, a)
        checked_report(EXE, path, s, a["static"])
    fresh = typed(EXE, path, sql + canonical, None)
    successes = set()
    for mode, conn in scenarios(db):
        state = inventory(conn)
        for text, env, expected in controls(mode, state):
            item, = typed(EXE, path, [text], env)
            assert item["static"]["status"] == expected
        left = typed(EXE, path, sql, state)
        right = typed(EXE, path, canonical, state)
        results = []
        for n, ((i, s, c), a, b) in enumerate(zip(pairs, left, right, strict=True)):
            actual = observe(conn, s)
            assert actual == observe(conn, c) and a["static"] == b["static"], (mode, i)
            compare(i, a["static"], actual)
            if mode == "absent":
                for doc in (fresh[n]["static"], fresh[n+len(IDS)]["static"]):
                    assert doc["status"] == a["static"]["status"] and "staticContract" not in doc, (i, doc)
                    if actual[0] != "00000":
                        assert doc["diagnostic"]["code"] == "postgresql." + actual[0], (i, doc, actual)
            if i in {55, 59, 305, 2134, 2140, 2446, 4812}:
                checked_report(EXE, path, c, a["static"])
            if actual[0] == "00000":
                successes.add(i)
            results.append((i, actual[0]))
        assert inventory(conn) == state and digest(results) == OUTCOMES[mode], mode
        print("Handler", mode, dict(Counter(code for _, code in results)))
    assert successes == set(IDS) - EXCLUDED, successes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        run(Path(tmp) / "schema.json", db)


if __name__ == "__main__":
    main()

