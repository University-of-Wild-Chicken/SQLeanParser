#!/usr/bin/env python3
"""CLUSTER and REINDEX grammar pairs on isolated PostgreSQL 16.15 file inventories."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_production_pairs_cli import probes

IDS = [51, 120, 269, 270, 271, 373, 374, 470, 471, 472, 4227, 4228, 4229,
       *range(4231, 4237), 4814, 4816, 4817, 4819, 4820, 4821, 15699,
       16158, 16159, 18202, *range(18221, 18225), 18229, 18231]
PIN = "c50530be16b410f4c0aa6888e3fcad0454df0251fd2b56153d50b0d10159e993"
OPTION_ERRORS = {270, 4227, 4231, 4233, 4236, 4817, 4819, 18202, 18221, 18222, 18223, 18224, 18229, 18231}
EXCLUDED = {271: "table_as_index", 4816: "table_as_index", 4821: "table_as_index", 4235: "concurrent_system"}
TABLE = """CREATE TABLE public.witness_1(k int, v int);
CREATE INDEX idx ON public.witness_1(k); CREATE INDEX idx_v ON public.witness_1(v);
INSERT INTO public.witness_1 SELECT i,i+1 FROM generate_series(1,12) i"""
SCENARIOS = {
    "absent": "",
    "plain": TABLE,
    "clustered": TABLE + """;
        ALTER TABLE public.witness_1 CLUSTER ON idx;
        CREATE SCHEMA witness_1; CREATE TABLE witness_1.witness_1(k int);
        CREATE INDEX aux_idx ON witness_1.witness_1(k); ALTER TABLE witness_1.witness_1 CLUSTER ON aux_idx;
        CREATE TABLE public."abort"(k int); CREATE INDEX abort_idx ON public."abort"(k);
        ALTER TABLE public."abort" CLUSTER ON abort_idx;
        CREATE TABLE public."between"(k int); CREATE INDEX between_idx ON public."between"(k);
        ALTER TABLE public."between" CLUSTER ON between_idx""",
    "index": """CREATE SCHEMA witness_1; CREATE TABLE public.other(k int);
        CREATE INDEX witness_1 ON public.other(k); INSERT INTO public.other VALUES (2), (1)""",
}
OUTCOMES = {
    "absent": "d8340b6ce4d7fd38b652bce0672ae8e69111b80c74e6e1367c87d613bd9f932d",
    "plain": "8e60eec514671eee24a9ad6b5cb33329fa474187c15dc4679cc1b24e4a883437",
    "clustered": "3423be17c4c2edd745a71bb620f07bc886ca4f04bcb98cb6d3b2b69eed89603e",
    "index": "7df076fddca3e09e1370b2a1ca5faf8d4786b5ede6adcc1f74deb18433a92aed"
}


def setup(db, mode):
    db.execute('DROP TABLE IF EXISTS public.witness_1, public.other, public."abort", public."between"')
    db.execute("DROP TABLE IF EXISTS witness_1.witness_1")
    db.execute("DROP SCHEMA IF EXISTS witness_1")
    if SCENARIOS[mode]:
        db.execute(SCENARIOS[mode])


def inventory(db):
    actor, database, superuser, search = db.execute(
        "SELECT current_user,current_database(),rolsuper,current_schemas(true) "
        "FROM pg_roles WHERE rolname=current_user").fetchone()
    namespaces = [name for name, in db.execute("SELECT nspname FROM pg_namespace ORDER BY nspname")]
    objects = [dict(id=dict(kind="database", schema=None, name=database), owner=actor, columns=[])]
    for name, owner in db.execute("SELECT nspname,pg_get_userbyid(nspowner) FROM pg_namespace "
                                  "WHERE nspname='witness_1'"):
        objects.append(dict(id=dict(kind="schema", schema=None, name=name), owner=owner, columns=[]))
    for ns, name, owner, columns in db.execute("""SELECT n.nspname,c.relname,pg_get_userbyid(c.relowner),
        array_agg(a.attname ORDER BY a.attnum) FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
        JOIN pg_attribute a ON a.attrelid=c.oid AND a.attnum>0 AND NOT a.attisdropped
        WHERE n.nspname IN ('public','witness_1') AND c.relkind='r' AND c.relpersistence='p'
        GROUP BY n.nspname,c.relname,c.relowner ORDER BY n.nspname,c.relname"""):
        objects.append(dict(id=dict(kind="table", schema=ns, name=name), owner=owner, columns=columns))
    rows = db.execute("""SELECT json_build_object('schema',ns.nspname,'name',i.relname,'table',t.relname,
        'clustered',p.indisclustered,'valid',p.indisvalid,
        'clusterableMethod',pg_index_has_property(i.oid,'clusterable'),'hasPredicate',p.indpred IS NOT NULL),
        i.relfilenode FROM pg_index p JOIN pg_class i ON i.oid=p.indexrelid
        JOIN pg_class t ON t.oid=p.indrelid JOIN pg_namespace ns ON ns.oid=t.relnamespace
        WHERE ns.nspname IN ('public','witness_1') ORDER BY ns.nspname,i.relname""").fetchall()
    state = dict(tables=[], privilegeState=dict(database=database, currentUser=actor, sessionUser=actor,
                 roles=[actor], namespaces=namespaces, usableSchemas=namespaces, searchPath=search, objects=objects,
                 acl=[]), indexMaintenance=dict(superuser=superuser, indexes=[entry for entry, _ in rows]))
    return state, {(entry["schema"], entry["name"]): node for entry, node in rows}


def authorize(pairs):
    if digest(pairs) != PIN or [i for i, _, _ in pairs] != IDS:
        raise AssertionError("Unreviewed index maintenance statements")


def observe(db, sql, state):
    before, old = inventory(db)
    assert before == state
    try:
        db.execute(sql)
        code = "00000"
    except psycopg.Error as exc:
        code = exc.sqlstate
    after, files = inventory(db)
    # No command in this grammar cohort installs a different cluster marker.
    assert before == after and old.keys() == files.keys()
    replaced = sorted([ns, name] for (ns, name), node in old.items() if files[ns, name] != node)
    if code != "00000":
        assert not replaced
    return code, replaced


def named_databases(db, pairs):
    """Exercise the explicitly named SYSTEM requests on their own private databases."""
    expected, = db.execute("SELECT current_setting('data_directory')").fetchone()
    names = {470: "witness_1", 471: "abort", 472: "between"}
    node = "SELECT pg_relation_filenode('pg_catalog.pg_class_oid_index'::regclass)"
    for i, sql, canonical in pairs:
        if i not in names:
            continue
        name = names[i]
        db.execute(psycopg.sql.SQL("CREATE DATABASE {}").format(psycopg.sql.Identifier(name)))
        with psycopg.connect(host=db.info.host, port=db.info.port, user=db.info.user, dbname=name,
                             autocommit=True, prepare_threshold=None) as conn:
            if conn.execute("""SELECT current_setting('data_directory')=%s AND current_setting('listen_addresses')=''
                AND inet_server_addr() IS NULL AND inet_client_addr() IS NULL AND current_database()=%s
                AND current_user=session_user AND current_user='sqlean_test'""", (expected, name)).fetchone() != (True,):
                raise AssertionError("Unexpected server or database")
            conn.execute("SET statement_timeout='8s'")
            state, _ = inventory(conn)
            for s in (sql, canonical):
                before, = conn.execute(node).fetchone()
                actual = observe(conn, s, state)
                after, = conn.execute(node).fetchone()
                assert actual == ("00000", []) and before != after, (i, actual, before, after)
                yield i, s, state, actual


MISSING = {269, 373, 4228, 4229, 4814, 15699, 16158, 16159}


def compact(i, item, absent):
    from check_catalog_maintenance_cli import GENERATED_STATES, catalog_request, verdict
    doc = item["static"]
    if i in OPTION_ERRORS:
        assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql.42601"
        assert doc["profile"] == "sqlean-pg16-utility-options-v0.1"
        return
    contract = doc["staticContract"]
    (op, cmd), = item["ast"]["indexMaintenance"]["command"].items()
    assert contract["kind"] == "index-maintenance-prerequisites" and contract["operation"] == op
    if absent and i in MISSING:
        assert contract["obligations"] == [] and contract["resolution"] == "closed-relations"
        assert contract["missingRelation"] == contract["path"]
    else:
        assert "privilegeState" in contract["obligations"] and "indexMaintenance" in contract["obligations"]
    assert contract["verbose"] == any(o["name"] == "verbose" for o in cmd["options"])
    assert contract["concurrently"] == any(o["name"] == "concurrently" for o in cmd["options"])
    if op == "cluster":
        rel = cmd["relation"]
        assert contract["topLevel"] == (rel is None)
        if rel is not None:
            assert contract["index"] == rel[1]
            assert contract["path"] == [n for n in (rel[0]["schema"], rel[0]["name"]) if n]
    else:
        (kind, target), = cmd["target"].items()
        assert contract["targetKind"] == ("system" if target.get("system") else kind)
        assert contract["topLevel"] == (contract["concurrently"] or kind in ("database", "schema"))
    obstruction = "index_maintenance.missing_relation" if absent and i in MISSING else EXCLUDED.get(i)
    assert contract["obstruction"] == obstruction
    assert "outputIndexMaintenance" not in doc and "selectedIndexes" not in doc
    if i in EXCLUDED:
        assert doc["status"] == "invalid" and doc["refutation"] == "all-index-maintenance-catalogs"
        assert doc["diagnostic"]["code"] == "index_maintenance." + EXCLUDED[i]
    elif absent and i in MISSING:
        assert doc["status"] == "invalid" and doc["refutation"] == "closed-index-maintenance-target"
        assert doc["diagnostic"]["code"] == obstruction
    elif absent and i in GENERATED_STATES:
        catalog_request(doc, verdict(GENERATED_STATES[i]))
    else:
        assert doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "index_maintenance.state"


def compare(i, sql, doc, actual, state):
    code, replaced = actual
    assert "staticContract" not in doc
    if code == "00000":
        assert doc["status"] == "valid" and doc["outputIndexMaintenance"] == state["indexMaintenance"], (i, doc)
        selected = doc["selectedIndexes"]
        if sql.startswith("CLUSTER"):
            assert all(idx["clustered"] for idx in selected)
            tables = {(idx["schema"], idx["table"]) for idx in selected}
            selected = [idx for idx in state["indexMaintenance"]["indexes"]
                        if (idx["schema"], idx["table"]) in tables]
        assert sorted([idx["schema"], idx["name"]] for idx in selected) == replaced, (i, selected, replaced)
    else:
        assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code, (i, code, doc)
        assert "outputIndexMaintenance" not in doc and "selectedIndexes" not in doc


def controls(path, state):
    for missing in ("privilegeState", "indexMaintenance"):
        partial = {k: v for k, v in state.items() if k != missing}
        item, = typed(EXE, path, ["CLUSTER witness_1"], partial)
        assert item["static"]["status"] == "unsupported" and "staticContract" not in item["static"]
    bad = deepcopy(state)
    indexes = bad["indexMaintenance"]["indexes"]
    indexes.append(indexes[0])
    item, = typed(EXE, path, ["CLUSTER witness_1"], bad)
    assert item["static"]["diagnostic"]["code"] == "index_maintenance.layout"
    for text in ("REINDEX TABLE pg_class", "CLUSTER pg_catalog.pg_class"):
        item, = typed(EXE, path, [text], state)
        assert item["static"]["status"] == "unsupported"


def run(path, db):
    catalog = probes() + probes(True)
    assert len(IDS) == 35 and all(catalog[i]["mode"] == "default" for i in IDS)
    sql = [catalog[i]["sql"] for i in IDS]
    left = typed(EXE, path, sql, {"tables": []})
    canonical = [r["canonical"] for r in left]
    pairs = list(zip(IDS, sql, canonical, strict=True))
    authorize(pairs)
    right = typed(EXE, path, canonical, {"tables": [], "rawModeVariables": []})
    for (i, s, _), a, b in zip(pairs, left, right, strict=True):
        assert a["ast"] == b["ast"] and a["static"] == b["static"], i
        compact(i, a, True)
        checked_report(EXE, path, s, a["static"])
    represented = {"tables": [{"name": n, "columns": [{"name": "id", "type": "int"}]}
                              for n in ("witness_1", "abort", "between")]}
    for i, item in zip(IDS * 2, typed(EXE, path, sql + canonical, represented), strict=True):
        compact(i, item, False)
    fresh = typed(EXE, path, sql + canonical, None)
    successes = set()
    for mode in SCENARIOS:
        setup(db, mode)
        state, _ = inventory(db)
        if mode == "plain":
            controls(path, state)
        left = typed(EXE, path, sql, state)
        right = typed(EXE, path, canonical, state)
        results = []
        for n, ((i, s, c), a, b) in enumerate(zip(pairs, left, right, strict=True)):
            actual = observe(db, s, state)
            assert actual == observe(db, c, state) and a["static"] == b["static"], (mode, i)
            compare(i, s, a["static"], actual, state)
            if mode == "absent":
                for doc in (fresh[n]["static"], fresh[n+len(IDS)]["static"]):
                    assert doc["status"] == a["static"]["status"] and "staticContract" not in doc, (i, doc)
                    if actual[0] != "00000":
                        assert doc["diagnostic"]["code"] == "postgresql." + actual[0]
            if i in {51, 120, 269, 271, 373, 374, 470, 4228, 4229, 4235, 15699}:
                checked_report(EXE, path, c, a["static"])
            if actual[0] == "00000":
                successes.add(i)
            results.append((i, actual))
        assert digest(results) == OUTCOMES[mode]
        print("Index maintenance", mode, dict(Counter(result[0] for _, result in results)))
    for i, sql, state, actual in named_databases(db, pairs):
        item, = typed(EXE, path, [sql], state)
        compare(i, sql, item["static"], actual, state)
        checked_report(EXE, path, sql, item["static"])
        successes.add(i)
    assert successes == set(IDS) - set(EXCLUDED) - OPTION_ERRORS


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    # local_cluster verifies the listening addresses, data directory, socket,
    # server version, role and database before allowing any command.
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        run(Path(tmp) / "schema.json", db)


if __name__ == "__main__":
    main()
