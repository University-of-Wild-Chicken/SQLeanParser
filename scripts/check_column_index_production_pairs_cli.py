#!/usr/bin/env python3
"""Standalone CREATE INDEX grammar witnesses on private PostgreSQL 16.15 catalogs."""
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

IDS = [110, 372, 3391, 3392, 3393, *range(3395, 3400), 3403, 3404, *range(3406, 3411),
       3416, *range(3419, 3425), 3432, 3433, 3503, 3506, 3509]
PIN = "99528bcfcc5f941e40958bc3656855a58ef90198b336f37b8811fe32eb1d7bd3"
SCENARIOS = {
    "absent": "",
    "plain": 'CREATE TABLE witness_1(witness_1 int, "abort" int, "between" int)',
    "missing": "CREATE TABLE witness_1(k int)",
    "json": "CREATE TABLE witness_1(witness_1 json)",
    "reserved": """CREATE TABLE witness_1(witness_1 int);
        CREATE VIEW witness_1_witness_1_idx AS SELECT 1 AS x""",
    "text": """CREATE SCHEMA witness_1;
        CREATE COLLATION witness_1.witness_1 FROM pg_catalog."C";
        SET search_path TO public,witness_1;
        CREATE TABLE witness_1(witness_1 text COLLATE "C")""",
    "named": """RESET search_path;
        DROP COLLATION witness_1.witness_1;
        DROP SCHEMA witness_1;
        CREATE ACCESS METHOD witness_1 TYPE INDEX HANDLER pg_catalog.hashhandler;
        CREATE OPERATOR CLASS public.witness_1 DEFAULT FOR TYPE int4 USING witness_1 AS
          OPERATOR 1 = (int4,int4), FUNCTION 1 pg_catalog.hashint4(int4);
        CREATE OPERATOR CLASS public.witness_1 FOR TYPE int4 USING btree AS
          OPERATOR 1 < (int4,int4), OPERATOR 2 <= (int4,int4), OPERATOR 3 = (int4,int4),
          OPERATOR 4 >= (int4,int4), OPERATOR 5 > (int4,int4), FUNCTION 1 pg_catalog.btint4cmp(int4,int4);
        CREATE TABLE public.witness_1(witness_1 int)""",
}
OUTCOMES = {
    "absent": "7631a79cc9abbc98426125ffe00138cf0bf4c0eec8a12d9ef4d7be0c750043b0",
    "plain": "94433d2a29772a5e52a9dcf062b2b7e95176f3f79dda3fb622ca03f56710a84d",
    "missing": "db66f3386296fb3074f00ecfd28d3e946751139dcdd35b7490207b517eb309fa",
    "json": "478155013bf7cf807ae7c762a3ab9470e0eaead1b88034c78e90ff32ca68940c",
    "reserved": "5e38f735c6236dc7cd14ccc78fc8119877b705795c24173ed425d3fc6fe6d888",
    "text": "a5e24c1156393bc03339ef8d7e9c579f3f1f1f4169ff836d9f3588e43d94c33e",
    "named": "d43d6d405a8cbaaac0c0ea232586a6e41fe9240af530c9fa350118cec7754fea"
}


def authorize(pairs):
    if digest(pairs) != PIN or [i for i, _, _ in pairs] != IDS:
        raise AssertionError("Unreviewed CREATE INDEX statements")


def inventory(db):
    def names(query):
        return [v for v, in db.execute(query)]
    database, superuser = db.execute(
        "SELECT current_database(),rolsuper FROM pg_roles WHERE rolname=current_user").fetchone()
    namespaces = names("SELECT nspname FROM pg_namespace ORDER BY nspname")
    methods = names("SELECT amname FROM pg_am WHERE amtype='i' ORDER BY amname")
    used = names("SELECT relname FROM pg_class WHERE relname='witness_1'")
    types = names("SELECT typname FROM pg_type WHERE typname='witness_1'")
    collations = names("SELECT collname FROM pg_collation WHERE collname='witness_1'")
    classes = [list(row) for row in db.execute("""SELECT n.nspname,opcname FROM pg_opclass op
        JOIN pg_namespace n ON n.oid=opcnamespace JOIN pg_am am ON am.oid=opcmethod
        WHERE opcname='witness_1' AND amname='btree'""")]
    int_classes = [dict(schema=ns, name=n, method=m, handler=h, visible=v, isDefault=d)
                   for ns, n, m, h, v, d in db.execute("""SELECT ns.nspname,op.opcname,am.amname,
                       am.amhandler::regproc::text,pg_opclass_is_visible(op.oid),op.opcdefault
                       FROM pg_opclass op JOIN pg_namespace ns ON ns.oid=op.opcnamespace
                       JOIN pg_am am ON am.oid=op.opcmethod
                       WHERE op.opcname='witness_1' AND op.opcintype='int4'::regtype ORDER BY am.amname""")]
    routines = names("SELECT proname FROM pg_proc WHERE proname='witness_1'")
    tables = []
    if used:
        columns = []
        colls = []
        for col, ty, nullable, coll in db.execute("""SELECT a.attname,t.typname,NOT a.attnotnull,c.collname
            FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid
            LEFT JOIN pg_collation c ON c.oid=a.attcollation
            WHERE a.attrelid='public.witness_1'::regclass AND a.attnum>0 AND NOT a.attisdropped
            ORDER BY a.attnum"""):
            columns.append(dict(name=col, type="int" if ty == "int4" else ty, nullable=nullable))
            if coll:
                colls.append(dict(column=col, collation=coll))
        tables.append(dict(schema="public", name="witness_1", exposeUnqualified=True, columns=columns,
                           columnCollations=colls))
    other = [dict(schema="public", name=n) for n in names(
        "SELECT relname FROM pg_class WHERE relnamespace='public'::regnamespace AND relkind='v'")]
    ordinary, = db.execute("""SELECT NOT EXISTS (SELECT 1 FROM pg_class
        WHERE relname='witness_1' AND (relkind<>'r' OR relpersistence<>'p' OR relispartition))""").fetchone()
    state = dict(tables=tables, indexState=dict(indexes=[], otherRelations=other),
                 storedNames=dict(database=database, namespaces=namespaces, usableSchemas=namespaces,
                                  closedNames=["witness_1"], relations=used, types=types, collations=collations,
                                  routines=routines, btreeClasses=classes),
                 indexLookup=dict(methods=methods, ordinaryPermanent=ordinary, authorized=superuser,
                                  allowConcurrent=db.autocommit, intClasses=int_classes))
    if collations:
        entries = [dict(id=n if ns == 'pg_catalog' else "custom:" + n, schema=ns, name=n, exposeUnqualified=v)
                   for ns, n, v in db.execute("""SELECT ns.nspname,c.collname,pg_collation_is_visible(c.oid)
                       FROM pg_collation c JOIN pg_namespace ns ON c.collnamespace=ns.oid
                       WHERE collname IN ('default','C','POSIX','witness_1') ORDER BY c.oid""")]
        state["collations"] = dict(encoding="UTF8", entries=entries)
    return state


def setup(db, mode):
    db.execute("DROP TABLE IF EXISTS public.witness_1")
    db.execute("DROP VIEW IF EXISTS public.witness_1_witness_1_idx")
    if SCENARIOS[mode]:
        db.execute(SCENARIOS[mode])


def observe(db, sql):
    assert db.autocommit
    try:
        db.execute(sql)
        code = "00000"
    except psycopg.Error as exc:
        code = exc.sqlstate
    entries = db.execute("""
    SELECT json_build_object('name',i.relname,'schema',n.nspname,'table',t.relname,
       'unique',x.indisunique,'nullsNotDistinct',x.indnullsnotdistinct,'method',am.amname,'immediate',x.indimmediate,
       'keys', (SELECT json_agg(json_build_object('column',a.attname,'opclass',op.opcname,'collation',CASE
              WHEN c.collname='witness_1' THEN 'custom:'||c.collname ELSE c.collname::text END,
              'descending',(x.indoption[k] & 1)>0,'nullsFirst',(x.indoption[k] & 2)>0) ORDER BY k)
          FROM generate_series(0,x.indnkeyatts-1) k JOIN pg_attribute a ON a.attrelid=t.oid AND a.attnum=x.indkey[k]
          JOIN pg_opclass op ON op.oid=x.indclass[k] LEFT JOIN pg_collation c ON c.oid=x.indcollation[k]),
       'includes', (SELECT coalesce(json_agg(a.attname ORDER BY k),'[]'::json) FROM generate_series(x.indnkeyatts,x.indnatts-1) k
          JOIN pg_attribute a ON a.attrelid=t.oid AND a.attnum=x.indkey[k])), x.indisvalid AND x.indisready AND x.indimmediate
    FROM pg_index x JOIN pg_class t ON t.oid=x.indrelid JOIN pg_class i ON i.oid=x.indexrelid
    JOIN pg_namespace n ON n.oid=i.relnamespace JOIN pg_am am ON am.oid=i.relam
    WHERE n.nspname='public'""").fetchall()
    assert len(entries) <= 1
    if entries:
        descriptor, valid = entries[0]
        assert valid and code == "00000"
        db.execute(psycopg.sql.SQL("DROP INDEX public.{}").format(psycopg.sql.Identifier(descriptor["name"])))
        return code, descriptor
    return code, None


def compact(i, item, *, absent):
    doc = item["static"]
    contract = doc["staticContract"]
    cmd = item["ast"]["createIndex"]["command"]
    assert contract["kind"] == "column-index-prerequisites" and contract["conditions"]
    for k, v in cmd.items():
        assert contract[k] == (v or "btree" if k == "method" else v), (i, k, contract[k], v)
    if absent and i != 3393:
        assert doc["status"] == "invalid" and doc["refutation"] == "closed-table-binding"
        assert doc["diagnostic"]["code"] == contract["obstruction"] == "stored.missing_table"
        assert contract["resolution"] == "closed-tables" and contract["obligations"] == []
        assert "outputCatalog" not in doc and "requestedIndex" not in doc
        return
    assert {"storedNames", "indexState", "indexLookup"}.issubset(contract["obligations"])
    assert ("top-level-concurrent-admission" in contract["obligations"]) == cmd["concurrently"]
    assert ("skip-only-after-binding" in contract["obligations"]) == cmd["ifNotExists"]
    assert "outputCatalog" not in doc and "requestedIndex" not in doc
    if i == 3393:
        assert doc["status"] == "invalid" and doc["refutation"] == "all-column-index-catalogs"
        assert doc["diagnostic"]["code"] == "index.table_name" and contract["obstruction"] == "table_name"
    else:
        assert doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "index_environment"
        assert contract["obstruction"] is None


def compare(i, doc, actual, state):
    code, created = actual
    assert "staticContract" not in doc
    if code != "00000":
        assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code, (i, code, doc)
        assert "outputCatalog" not in doc and "requestedIndex" not in doc
        return
    assert doc["status"] == "valid" and doc["externalConditions"], (i, doc)
    if created:
        assert doc["requestedIndex"] == created, (i, doc["requestedIndex"], created)
    else:
        assert doc["requestedIndex"]["name"] == "witness_1"
    if i in {3392, 3404, 3395, 3406, 3420}:
        assert "outputCatalog" not in doc and "indexCreated" not in doc
        stage = "concurrent-definition" if i in {3392, 3404} else "named-int4-definition"
        assert doc["indexAdmission"] == stage and doc["wouldCreate"] == bool(created)
        if i == 3406:
            request = doc["requestedIndex"]
            assert request["method"] == request["keys"][0]["opclass"] == "witness_1"
    else:
        after = doc["outputCatalog"]
        assert doc["indexCreated"] == bool(created)
        assert after["indexState"] == dict(state["indexState"], indexes=[created] if created else [])
        assert after["storedNames"] == state["storedNames"] and after["indexLookup"] == state["indexLookup"]


def controls(path, state):
    concurrent = "CREATE INDEX CONCURRENTLY ON witness_1(witness_1)"
    for missing in ("storedNames", "indexLookup", "indexState"):
        partial = {k: v for k, v in state.items() if k != missing}
        item, = typed(EXE, path, [concurrent], partial)
        assert item["static"]["status"] == "unsupported" and "staticContract" not in item["static"]
    for name in ("authorized", "ordinaryPermanent", "allowConcurrent", "methods"):
        changed = deepcopy(state)
        changed["indexLookup"][name] = [] if name == "methods" else False
        item, = typed(EXE, path, [concurrent], changed)
        assert item["static"]["status"] == ("invalid" if name == "methods" else "unsupported")
    bad = deepcopy(state)
    bad["indexState"]["otherRelations"].append(dict(schema="public", name="witness_1"))
    item, = typed(EXE, path, [concurrent], bad)
    assert item["static"]["status"] == "unsupported"


def named_controls(state):
    custom = "CREATE INDEX ON witness_1 USING witness_1(witness_1)"
    cls = "CREATE INDEX ON witness_1(witness_1 witness_1)"
    partial = deepcopy(state)
    partial["indexLookup"]["intClasses"] = []
    yield custom, partial, "unsupported"
    yield cls, partial, "unsupported"
    hidden = deepcopy(state)
    for item in hidden["indexLookup"]["intClasses"]:
        item["visible"] = False
    yield cls, hidden, "unsupported"
    wrong = deepcopy(state)
    for item in wrong["indexLookup"]["intClasses"]:
        if item["method"] != "btree":
            item["handler"] = "bthandler"
    yield custom, wrong, "invalid"
    inconsistent = deepcopy(state)
    inconsistent["storedNames"]["btreeClasses"] = []
    yield cls, inconsistent, "invalid"


def run(path, db):
    catalog = probes() + probes(True)
    assert len(IDS) == 29 and all(catalog[i]["mode"] == "default" for i in IDS)
    sql = [catalog[i]["sql"] for i in IDS]
    left = typed(EXE, path, sql, {"tables": []})
    canonical = [r["canonical"] for r in left]
    pairs = list(zip(IDS, sql, canonical, strict=True))
    authorize(pairs)
    right = typed(EXE, path, canonical, {"tables": [], "rawModeVariables": []})
    for (i, s, _), a, b in zip(pairs, left, right, strict=True):
        assert a["ast"] == b["ast"] and a["static"] == b["static"], i
        compact(i, a, absent=True)
        checked_report(EXE, path, s, a["static"])
    # Supplying the table restores the original index-inventory obligations.
    table = dict(name="witness_1", columns=[dict(name=n, type="integer")
                                            for n in ("witness_1", "abort", "between")])
    present = typed(EXE, path, sql + canonical, {"tables": [table]})
    for j, (i, s, _) in enumerate(pairs):
        assert present[j]["static"] == present[j + len(IDS)]["static"]
        compact(i, present[j], absent=False)
        checked_report(EXE, path, s, present[j]["static"])
    fresh = typed(EXE, path, sql + canonical, None)
    successes = set()
    for mode in SCENARIOS:
        setup(db, mode)
        state = inventory(db)
        if mode == "plain":
            controls(path, state)
        if mode == "named":
            for text, env, status in named_controls(state):
                item, = typed(EXE, path, [text], env)
                assert item["static"]["status"] == status and "requestedIndex" not in item["static"]
        left = typed(EXE, path, sql, state)
        right = typed(EXE, path, canonical, state)
        results = []
        for n, ((i, s, c), a, b) in enumerate(zip(pairs, left, right, strict=True)):
            actual = observe(db, s)
            assert actual == observe(db, c) and a["static"] == b["static"], (mode, i)
            compare(i, a["static"], actual, state)
            if mode == "absent":
                for doc in (fresh[n]["static"], fresh[n+len(IDS)]["static"]):
                    assert doc["status"] == "invalid" and "staticContract" not in doc, (i, doc)
                    assert doc["diagnostic"]["code"] == "postgresql.42P01"
            if i in {110, 372, 3392, 3393, 3395, 3404, 3419, 3420, 3509}:
                checked_report(EXE, path, c, a["static"])
            if actual[0] == "00000":
                successes.add(i)
            results.append((i, actual))
        assert inventory(db) == state and digest(results) == OUTCOMES[mode], mode
        print("Column indexes", mode, dict(Counter(result[0] for _, result in results)))
    assert successes == set(IDS) - {3393}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        run(Path(tmp) / "schema.json", db)


if __name__ == "__main__":
    main()

