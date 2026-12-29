#!/usr/bin/env python3
"""Check PG16 query destinations from namespace, session and storage facts."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg
from psycopg import sql

from check_assurance_cli import EXE
from check_create_schema_cli import STATE
from check_destination_prerequisites_cli import (
    EXEC, IDS, REFRESH, REGISTRY, REVIEWED, WARMUP, digest, probes, replay, tables, typed,
)
from check_postgresql_grammar_cli import require
from check_initial_database_transitions_cli import local_cluster
from table_creation_catalog import NAMESPACE_SQL

OUTCOMES = {
    "free": "e2000ebc2d8fb4b0405dca065a08fe8e3dc860261e54d40aceb62b6dbfa5a542",
    "blocked": "d37629d4346a1567afeb7626f523cb6073fd555bb032462f0a7d25b4331c0006",
    "occupied": "48198d9c908328336d939b15228a729415a89ab984aa3029df75b13e6aa957f9",
    "prepared": "8c2c3e2f4daea649c8d2f0058ff3249e8e4ab634806ac512e00f9945a7c2bfba",
    "parameter": "2a6e6e92e74d439a3c318697f7bc5d16fe8d94e18b2adce3ef1c824245fa8cdb",
}
EXTRA_DIGEST = "34ba2a746ef889d34401fa40e52355083e4cd6a1e2ac6b05e470eca07e3c589e"

PARAMS = dict(statements=[dict(
    sql="PREPARE witness_1(integer) AS SELECT $1 AS value_1",
    parameterTypes=["INTEGER"], outputColumns=[dict(name="value_1", type="int32", nullable=True)],
    outputCollations=[None],
)])
EXTRA = [
    "CREATE TABLE witness_1 AS SELECT 1 AS n, 'value' AS s, true AS b",
    "CREATE TABLE witness_1 (a, b) AS SELECT 1, 2 WITH NO DATA",
    "CREATE TABLE witness_1 AS SELECT 1 AS n, 2 AS n",
    "CREATE TABLE witness_1 (a, b) AS SELECT 1",
    "CREATE UNLOGGED TABLE witness_1 AS SELECT 1 AS n",
    "CREATE TEMP TABLE witness_1 (n) ON COMMIT DROP AS SELECT 2",
    "CREATE TEMP TABLE witness_1 (n) ON COMMIT DELETE ROWS AS SELECT 2",
    "CREATE TABLE witness_1 USING btree AS SELECT 1 AS n",
    "CREATE TABLE witness_1 USING heap WITH (fillfactor=70) AS SELECT 1 AS n",
    "CREATE TABLE witness_1 TABLESPACE pg_global AS SELECT 1 AS n",
    "CREATE TABLE witness_1 WITH (fillfactor=1) AS SELECT 1 AS n",
    "CREATE TABLE missing.witness_1 AS SELECT",
    "CREATE TABLE public.witness_1 AS SELECT 1 AS n",
    "CREATE MATERIALIZED VIEW witness_1 (a) AS SELECT 1",
    "CREATE MATERIALIZED VIEW witness_1 (a) AS SELECT 1 WITH NO DATA",
    "EXPLAIN (FORMAT JSON) CREATE TABLE witness_1 AS SELECT 1 AS n",
    "EXPLAIN (ANALYZE, FORMAT JSON) CREATE TABLE witness_1 AS SELECT 1 AS n",
    "EXPLAIN CREATE TABLE witness_1 WITH (bad_option) AS SELECT",
    "CREATE TABLE IF NOT EXISTS witness_1 USING missing AS SELECT",
    "CREATE TABLE IF NOT EXISTS witness_1 (a) AS SELECT",
    "CREATE TABLE IF NOT EXISTS witness_1 AS EXECUTE missing",
    "CREATE TABLE witness_1 AS EXECUTE witness_1 (8)",
    "CREATE TABLE witness_1 AS EXECUTE witness_1 (NULL)",
    "CREATE TABLE witness_1 AS EXECUTE witness_1 (-6) WITH NO DATA",
    "CREATE TABLE witness_1 AS EXECUTE witness_1 (5 / 0)",
    "CREATE TABLE witness_1 AS EXECUTE witness_1 (2147483647 + 1)",
    "CREATE TEMP TABLE witness_1 (n) AS EXECUTE witness_1 (1 + 2)",
    "CREATE UNLOGGED TABLE witness_1 AS EXECUTE witness_1 (1, 2)",
    "EXPLAIN CREATE TABLE witness_1 AS EXECUTE witness_1 (1)",
    "EXPLAIN ANALYZE CREATE TABLE witness_1 AS EXECUTE witness_1 (5)",
]


def pairs(binary, path):
    source = probes() + probes(True)
    texts = [source[i]["sql"] for i in IDS] + EXTRA
    ids = IDS + [-i for i in range(1, len(EXTRA) + 1)]
    parsed = typed(binary, path, texts, {"tables": []})
    values = [(i, q, v["canonical"]) for i, q, v in zip(ids, texts, parsed, strict=True)]
    require(len(IDS) == 92 and digest(values[:92]) == REVIEWED, "destination witness drift")
    require(digest(values[92:]) == EXTRA_DIGEST, "extended destination drift")
    return values


def inventory(db):
    ns, = db.execute(NAMESPACE_SQL).fetchone()
    roles, = db.execute(STATE).fetchone()
    # Read effective placement facts without requiring any source heap rows.
    site = tables.destinations(db, dict(tables=[], tableNamespace=ns))["executeIntoState"]
    return dict(tables=[], tableNamespace=ns, schemaState=roles, executeIntoState=site)


def objects(db):
    values = {}
    for oid, ns, kind, persistence, owner, populated, method, space, opts, array in db.execute("""
        SELECT c.oid,nspname,relkind,relpersistence,pg_get_userbyid(relowner),relispopulated,
               amname,reltablespace,coalesce(reloptions,'{}'),a.typname
        FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace JOIN pg_am m ON m.oid=relam
          JOIN pg_type t ON t.oid=c.reltype JOIN pg_type a ON a.oid=t.typarray
        WHERE relname='witness_1' AND (nspname='public' OR n.oid=pg_my_temp_schema())"""):
        fields = db.execute("""SELECT attname,upper(format_type(atttypid,atttypmod)),NOT attnotnull,collname
            FROM pg_attribute LEFT JOIN pg_collation ON attcollation=pg_collation.oid
            WHERE attrelid=%s AND attnum>0 AND NOT attisdropped ORDER BY attnum""", (oid,)).fetchall()
        cols = [dict(name=n, type=t, nullable=k, collation=c) for n,t,k,c in fields]
        rows = []
        if populated:
            result = db.execute(sql.SQL("TABLE {}.witness_1").format(sql.Identifier(ns))).pgresult
            for i in range(result.ntuples):
                cells = (result.get_value(i, j) for j in range(result.nfields))
                rows.append([v.decode() if v is not None else None for v in cells])
        values[ns] = dict(owner=owner, columns=cols, rows=rows, persistence=persistence, populated=populated,
                          accessMethod=method, tablespace=space, options=opts, kind=kind, array=array)
    return values


def observe(db, statement):
    try:
        with db.transaction(force_rollback=True):
            cur = db.execute(statement, prepare=False)
            plan = [(d.name, d.type_code) for d in cur.description or ()]
            return "00000", plan, objects(db)
    except psycopg.Error as exc:
        return exc.sqlstate, [], {}


def successor(row, env, before, after, statement, case):
    added = set(after) - set(before)
    require(all(after.get(n) == v for n,v in before.items()), case)
    require(row["catalogUnchanged"] == (not added), case)
    if not added:
        require(all(k not in row for k in ("outputTableNamespace", "createdStores", "outputTablePlacement")), case)
        return
    ns, = added
    native = after[ns]
    store, = row["createdStores"]
    place = row["outputTablePlacement"]
    require(place["schema"] == ns and place["name"] == "witness_1" and
            store["id"] == dict(schema=ns, name="witness_1"), case)
    for key in ["owner", "columns", "rows", "populated"]:
        require(store[key] == native[key], (case, key, store[key], native[key]))
    require((store["definition"] is not None) == (native["kind"] == "m"), case)
    for key in ["persistence", "accessMethod", "tablespace", "options"]:
        require(place[key] == native[key], (case, key, place[key], native[key]))
    expected = "drop" if "ON COMMIT DROP" in statement else "delete" if "ON COMMIT DELETE" in statement else None
    require(place["onCommit"] == expected and native["array"] == "_witness_1", case)
    names = deepcopy(env["tableNamespace"])
    names["relations"].append([ns, "witness_1"])
    names["types"].extend([[ns, "witness_1"], [ns, native["array"]]])
    require(row["outputTableNamespace"] == names, case)


def compare(args, path, db, label, env, selected):
    before = objects(db)
    rows = replay(args.binary, path, selected, env,
                  [] if args.baseline else [56, 113, 365, 5470, -24, -29, -30])
    history = []
    for (i, q, c), row in zip(selected, rows, strict=True):
        status = row["status"]
        case = (label, i, q)
        state, output, after = actual = observe(db, q)
        require(actual == observe(db, c), (case, "native rendering"))
        if args.baseline:
            require(status == "unsupported", (case, row.get("diagnostic")))
        elif status == "unsupported":
            require(label == "occupied" and i in REFRESH and "destinationRegistration" not in row, case)
        else:
            require(row["destinationRegistration"], (case, row.get("diagnostic")))
            if state == "00000":
                require(status == "valid" and row["evidence"] == "declarative-derivation",
                        (case, state, row.get("diagnostic")))
                expect = [dict(name=n, type={25: "text", 114: "json"}[t], nullable=False) for n,t in output]
                require(row["outputColumns"] == expect, (case, row["outputColumns"], expect))
                successor(row, env, before, after, q, case)
            else:
                require(status == "invalid" and row["diagnostic"]["code"] == "postgresql." + state,
                        (case, state, row.get("diagnostic")))
                require("createdStores" not in row and "outputTableNamespace" not in row, case)
        history.append((i, status, state, bool(row.get("createdStores"))))
    if not args.baseline:
        require(digest(history) == OUTCOMES[label], (label, digest(history)))
    print(label, Counter(x[1] for x in history), digest(history), flush=True)
    return history


def guards(binary, path, env):
    sql = "CREATE TABLE witness_1 AS SELECT"
    bad = deepcopy(env)
    bad["schemaState"]["currentUser"] = "unregistered"
    omitted = deepcopy(env)
    del omitted["schemaState"]
    opaque = deepcopy(env)
    opaque["executeIntoState"]["otherPrepared"] = ["opaque"]
    unknown = deepcopy(env)
    unknown["executeIntoState"]["temporarySchema"] = None
    array = deepcopy(env)
    array["tableNamespace"]["types"].append(["public", "_witness_1"])
    for doc, command in [
        (bad, sql), (omitted, sql), (array, sql),
        (env, "CREATE TABLE witness_1 AS SELECT 1 FROM not_registered.missing"),
        (env, "CREATE TABLE witness_1 AS SELECT f(1)"),
        (opaque, "CREATE TABLE witness_1 AS EXECUTE opaque"),
        (unknown, "CREATE TEMP TABLE witness_1 AS SELECT"),
    ]:
        result = typed(binary, path, [command], doc)[0]["static"]
        require(result["status"] == "unsupported" and "destinationRegistration" not in result,
                (command, result.get("diagnostic")))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=EXE)
    ap.add_argument("--baseline", action="store_true")
    ap.add_argument("--local-bin", type=Path, required=True)
    args = ap.parse_args()
    results = []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        db.prepare_threshold = None
        db.execute(WARMUP)
        db.execute("CREATE ROLE limited_writer")
        path = Path(tmp) / "inventory.json"
        all_pairs = pairs(args.binary, path)
        for label, setup, registry in [
            ("free", "", None),
            ("blocked", "SET LOCAL ROLE limited_writer", None),
            ("occupied", "CREATE TABLE public.witness_1(); CREATE TEMP TABLE witness_1()", None),
            ("prepared", "", REGISTRY),
            ("parameter", "", PARAMS),
        ]:
            with db.transaction(force_rollback=True):
                if label == "blocked":
                    db.execute(setup)
                env = inventory(db)
                if label == "free":
                    guards(args.binary, path, env)
                selected = all_pairs
                if label == "occupied":
                    db.execute(setup)
                    env["tableNamespace"], = db.execute(NAMESPACE_SQL).fetchone()
                if registry:
                    stmt, = registry["statements"]
                    db.execute(stmt["sql"])
                    env["preparedState"] = registry
                    selected = [p for p in selected if p[0] in EXEC or " AS EXECUTE" in p[1]]
                try:
                    results.extend(compare(args, path, db, label, env, selected))
                finally:
                    if registry:
                        db.execute("DEALLOCATE witness_1")
    require(len(results) == 434, len(results))
    print("destination registrations", len(results), Counter(x[1] for x in results), sum(x[3] for x in results))


if __name__ == "__main__":
    main()
