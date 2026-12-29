#!/usr/bin/env python3
"""Replay namespace-only decisions for PostgreSQL 16.15 query destinations."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_create_population_cli import PHYSICAL
from check_destination_prerequisites_cli import IDS, REVIEWED, TEMP, WARMUP, digest, direct, probes, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from table_creation_catalog import NAMESPACE_SQL


EXTRA_DIGEST = "b2b92a44e5de3c94cd395f2c8279343033978f43e45ae9b285bdafbed5f74987"
PRIOR_OUTCOMES = {
    "both": "d9b18f4a577c5e7a8b16a0332c4e3c8e82a9b60b04692811d991c48219052062",
    "free": "96249862c82f98c51cf332f90e5c9ea6de0eb092ff9342f8aeb077e7f44eac73",
    "reader": "74960e4a4982e5d47d4fb09fa1086cc39627a2413f2dcbc29ae12f66d478d402",
    "occupied": "e334cc843297bda8e1eb4289e1b3b791bac272eebcd75a4fbfde3ec70097ace5",
    "names": "650e5c59cc14d95338cb5637fe5fcfeca512df0e737d77723a0ef54d27f1df1b",
    "reader_names": "e8aa741c2c7e368f1a3fbbd8b11b742ce8ae70af579396107d6b040fb24d309d",
}
REGISTERED = {
    "both": "a01e901831094983917db726f08eab78bc40ba5e48095d2c36cb662aff8b384f",
    "free": "c712c0c6260ac7aa611ae2dccfcd10bf0aafff135d9c8950b2fb29b4736f2b23",
    "reader": "6da0a35c1001574e9d7a82027851a4f774b70d8720565276519323530004ea24",
    "occupied": "7d0611c3f9573991a8df45eb85382428d8c66f599a8415d89e850f2ae647a8ee",
    "names": "70c5c2f751529d1be7b9463da218c013aeed5217fde88c8b005862f3d97cb315",
    "reader_names": "2b517557f3491dfb7ce522cc6ba2779b79650ca151af86b58b790b00eb5c611c",
}
EXTENDED = [
    "CREATE TABLE missing.witness_1 AS SELECT 1",
    "CREATE TABLE missing.witness_1 AS EXECUTE missing",
    "CREATE TABLE IF NOT EXISTS missing.witness_1 AS SELECT",
    "CREATE MATERIALIZED VIEW missing.witness_1 AS SELECT 1 AS x",
    "CREATE TABLE public.witness_1 AS SELECT 1 AS x",
    "CREATE TABLE IF NOT EXISTS public.witness_1 AS SELECT 1 AS x",
    "CREATE TABLE IF NOT EXISTS public.witness_1 AS EXECUTE missing",
    "CREATE TABLE IF NOT EXISTS witness_1 WITH (unknown_flag) AS SELECT",
    "CREATE TABLE IF NOT EXISTS witness_1 USING missing AS SELECT",
    "CREATE TABLE IF NOT EXISTS witness_1 ON COMMIT DROP AS SELECT",
    "CREATE MATERIALIZED VIEW IF NOT EXISTS witness_1 (a) AS SELECT",
    "EXPLAIN (FORMAT JSON) CREATE TABLE IF NOT EXISTS witness_1 AS SELECT",
    "EXPLAIN ANALYZE CREATE TABLE IF NOT EXISTS witness_1 AS EXECUTE missing",
    "EXPLAIN SELECT INTO TEMP witness_1",
    "EXPLAIN ANALYZE SELECT INTO TEMP witness_1",
    "EXPLAIN CREATE TABLE witness_1 WITH (unknown_flag) AS SELECT",
    "REFRESH MATERIALIZED VIEW public.witness_1",
    "CREATE TABLE IF NOT EXISTS witness_1 AS SELECT 1 FROM missing",
    "CREATE TABLE IF NOT EXISTS witness_1 AS SELECT missing_column",
]


def cases(binary, path):
    values = probes() + probes(True)
    texts = [values[i]["sql"] for i in IDS] + EXTENDED
    ids = IDS + [-i for i in range(1, len(EXTENDED) + 1)]
    parsed = typed(binary, path, texts, {"tables": []})
    pairs = [(i, q, r["canonical"]) for i, q, r in zip(ids, texts, parsed, strict=True)]
    require(digest(pairs[:len(IDS)]) == REVIEWED, "unreviewed generated destinations")
    require(digest(pairs[len(IDS):]) == EXTRA_DIGEST, "unreviewed extended destinations")
    return pairs


def snapshot(db, physical):
    ns, = db.execute(NAMESPACE_SQL).fetchone()
    env = dict(tables=[], tableNamespace=ns)
    if physical:
        store, = db.execute(PHYSICAL).fetchone()
        require(store["tempSchema"] in ns["namespaces"] and store["tempPrivilege"], "unregistered temp")
        env["tableStorage"] = store
    return env


def observe(db, sql):
    try:
        with db.transaction(force_rollback=True):
            cur = db.execute(sql, prepare=False)
            output = [(a.name, a.type_code) for a in cur.description or ()]
            rows = db.execute("""SELECT nspname,relname,relpersistence,relkind,relnatts
                FROM pg_class JOIN pg_namespace n ON n.oid=relnamespace
                WHERE relname='witness_1' ORDER BY 1,2""").fetchall()
            return "00000", output, rows
    except psycopg.Error as exc:
        return exc.sqlstate, [], []


def comparison(args, path, db, tag, env, pairs):
    primary = typed(args.binary, path, [q for _, q, _ in pairs], env)
    rendered = typed(args.binary, path, [q for _, _, q in pairs], env)
    before = observe(db, "DO $$BEGIN END$$")[2]
    outcomes = []
    examples = {}
    for (i, sql, canonical), a, b in zip(pairs, primary, rendered, strict=True):
        row = a["static"]
        require(a["ast"] == b["ast"] and row == b["static"] and a["canonical"] == b["canonical"] == canonical,
                (tag, i, sql, "canonical mismatch"))
        state, output, rows = native = observe(db, sql)
        require(native == observe(db, canonical), (tag, i, "different native observations"))
        status = row["status"]
        diagnostic = row.get("diagnostic", {}).get("code")
        label = row.get("destinationLookup")
        if args.baseline:
            if i in TEMP:
                require(status == "invalid" and diagnostic == "postgresql.3F000" and state != "3F000",
                        (tag, i, state, diagnostic))
            else:
                require(status == "unsupported", (tag, i, sql, row))
        elif status == "valid":
            require(state == "00000" and row["evidence"] == "declarative-derivation", (tag, i, sql, native, row))
            if i in TEMP:
                ns = env["tableStorage"]["tempSchema"]
                require(row["relationPersistence"] == "t" and (ns, "witness_1", "t", "r", 0) in rows and
                        [ns, "witness_1"] in row["outputTableNamespace"]["relations"], (tag, i, rows))
            else:
                require(rows == before and row["catalogUnchanged"] and label in ("if-not-exists", "plan-only"),
                        (tag, i, native, row))
                expect = [{"name": n, "type": {25: "text", 114: "json"}[oid], "nullable": False}
                          for n, oid in output]
                require(row["outputColumns"] == expect, (tag, i, row, expect))
        elif status == "invalid":
            require(state != "00000" and diagnostic == "postgresql." + state and
                    (label is not None or i in TEMP), (tag, i, sql, state, row))
        else:
            require(status == "unsupported" and label is None, (tag, i, row))
        outcomes.append((i, state, status, diagnostic, label))
        examples.setdefault((status, label), ((i, sql, canonical), row))
    if not args.baseline and tag in ("free", "both", "reader"):
        direct(args.binary, path, [p for p, _ in examples.values()], [r for _, r in examples.values()])
    if not args.baseline:
        # Recover both preceding checkpoints including their native SQLSTATEs.
        # Three former missing-method errors depend on the active tablespace.
        registered = []
        for i, state, status, code, label in outcomes:
            if tag == "free" and i in (2012, 2029, -9):
                require((status, code, label) == ("unsupported", "query_materialization.coverage", None),
                        (tag, i, status, code, label))
                status, code, label = "invalid", "postgresql.42704", "missing-method"
            if tag == "names" and i in (113, 2032, 2034, 2035, -17):
                require((status, code, label) == ("invalid", "postgresql.42809", "no-relation-type"),
                        (tag, i, status, code, label))
                status, code, label = "unsupported", "materialization.catalog", None
            registered.append((i, state, status, code, label))
        require(digest(registered) == REGISTERED[tag], (tag, digest(registered)))
        expected = {-18: "missing-source", -19: "missing-column"}
        if tag in ("free", "reader", "reader_names"):
            expected.update(dict.fromkeys([2011, 2028, -11], "too-many-aliases"))
            expected.update(dict.fromkeys([2015, 2016, 2017, -10], "permanent-on-commit"))
        if tag in ("reader", "reader_names"):
            expected.update(dict.fromkeys([2012, 2013, 2018, 2029, 2030, 2031, -8, -9], "schema-create"))
        if tag == "free":
            expected.update(dict.fromkeys([2012, 2029, -9], "missing-method"))
            expected.update(dict.fromkeys([2018, 2031], "missing-tablespace"))
        previous = []
        for i, state, status, code, label in registered:
            if i in expected:
                require(status == "invalid" and label == expected.pop(i), (tag, i, status, label))
                code = "materialization.catalog" if i in (2011, 2028, -11, -18, -19) else "query_materialization.coverage"
                status, label = "unsupported", None
            previous.append((i, state, status, code, label))
        require(not expected and digest(previous) == PRIOR_OUTCOMES[tag], (tag, expected, digest(previous)))
    print(tag, Counter(x[2] for x in outcomes), digest(outcomes), flush=True)
    return outcomes


def guards(binary, path, env):
    partial = deepcopy(env)
    del partial["tableStorage"]
    broken = deepcopy(env)
    broken["tableStorage"]["schemas"].remove(env["tableStorage"]["tempSchema"])
    for catalog, sql in [
        (partial, "SELECT INTO TEMP witness_1"),
        (partial, "EXPLAIN SELECT INTO TEMP witness_1"),
        (partial, "CREATE TABLE IF NOT EXISTS missing.witness_1 AS SELECT"),
        (broken, "CREATE TABLE IF NOT EXISTS witness_1 AS SELECT"),
        (env, "CREATE TABLE IF NOT EXISTS witness_1 AS SELECT unknown_column FROM witness_1"),
        (env, "CREATE TABLE IF NOT EXISTS witness_1 AS SELECT 1 FROM outside_scope.missing"),
    ]:
        row = typed(binary, path, [sql], catalog)[0]["static"]
        require(row["status"] == "unsupported" and "destinationLookup" not in row, (sql, row))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin", required=True, type=Path)
    ap.add_argument("--binary", type=Path, default=EXE)
    ap.add_argument("--baseline", action="store_true")
    args = ap.parse_args()
    values = []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        db.prepare_threshold = None
        db.execute(WARMUP)
        db.execute("CREATE ROLE limited_reader")
        path = Path(tmp) / "catalog.json"
        pairs = cases(args.binary, path)
        for tag, init, physical in [
            ("both", "CREATE TABLE public.witness_1(); CREATE TEMP TABLE witness_1()", True),
            ("free", "", True),
            ("reader", "SET LOCAL ROLE limited_reader", True),
            ("occupied", "CREATE VIEW public.witness_1 AS SELECT 1 AS x", True),
            ("names", "CREATE SEQUENCE public.witness_1", False),
            ("reader_names", "SET LOCAL ROLE limited_reader", False),
        ]:
            with db.transaction(force_rollback=True):
                if init:
                    db.execute(init)
                env = snapshot(db, physical)
                if tag == "both" and not args.baseline:
                    guards(args.binary, path, env)
                selected = [row for row in pairs if physical or row[0] not in TEMP]
                values.extend(comparison(args, path, db, tag, env, selected))
    require(len(values) == 642, len(values))
    print("destination cases", len(values), Counter(x[2] for x in values),
          "direct TEMP", Counter(x[2] for x in values if x[0] in TEMP))


if __name__ == "__main__":
    main()
