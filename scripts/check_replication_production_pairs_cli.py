#!/usr/bin/env python3
"""Check replication grammar pairs on isolated local catalogs without a publisher."""
import argparse
from collections import Counter
from contextlib import nullcontext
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
from check_replication_transitions_cli import generated

IDS = [42, 70, 77, 98, 246, *range(253, 261), 302, 354, 4028, 4539,
       *range(4542, 4549), 4564, *range(4575, 4588)]
PIN = "de468c8870e3462a1cdb334f1d0e862ee3cc987f094bcf11e4de0806fd3303f3"
BLOCKED = {
    **dict.fromkeys((246, 253, 260, 4028, 4539, 4576, 4577, 4579, 4581, 4583), "option"),
    **dict.fromkeys((77, 254, 4575), "connection"),
    **dict.fromkeys((4578, 4580, 4582), "publications"),
    4545: "default_filter",
}
SCENARIOS = ("empty", "remote", "same", "both", "all-tables", "other-column")
OUTCOMES = {
    "empty": "4ca3af0ada5c77d6d748938eb09a3148e6f650c1e110e7e88005a750225820ad",
    "remote": "2d26e2b0c4a27789a1c146ef20c7f6aafdee17c1b1cb7ca059507fe5b54a09ae",
    "same": "ad35a6215e54a0468cf7e71fae7434ddaf3df7e1770ac34af54d0109e9ffc32d",
    "both": "ec1c92e9aef3e3718dab65ac87663492dbf8642f8455295beb2e2c9e8b68623c",
    "all-tables": "4caac455dc7729956f1a6fbf4fece8042be412cde3e02dc4ac54976e98862af6",
    "other-column": "a2be08a9c62030e4d7709c3ee8946892c835eca71361e34819a8545b7a7699dc"
}


def authorize(pairs):
    if digest(pairs) != PIN or [i for i, _, _ in pairs] != IDS:
        raise AssertionError("Unreviewed replication commands")
    for _, s, c in pairs:
        for text in (s, c):
            if "CONNECTION" in text and "CONNECTION 'value_1' PUBLICATION" not in text and not (
                    text.removesuffix(";").endswith("CONNECTION 'value_1'")):
                raise AssertionError("Only the pinned malformed connection keyword is allowed")


def offline(db):
    # No ENABLE can proceed without a slot. No disabled subscription can refresh.
    if db.execute("SELECT EXISTS(SELECT FROM pg_subscription WHERE subenabled OR subslotname IS NOT NULL "
                  "OR subconninfo <> 'dbname=offline') OR EXISTS"
                  "(SELECT FROM pg_stat_subscription WHERE pid IS NOT NULL)").fetchone()[0]:
        raise AssertionError("Expected a disconnected local inventory")


def setup(db, mode):
    offline(db)
    db.execute("DROP SUBSCRIPTION IF EXISTS witness_1")
    db.execute("DROP PUBLICATION IF EXISTS witness_1")
    db.execute("DROP TABLE IF EXISTS public.witness_1")
    db.execute("DROP SCHEMA IF EXISTS witness_1")
    if mode == "empty":
        return
    db.execute("CREATE SCHEMA witness_1")
    db.execute("CREATE TABLE public.witness_1 (other int)" if mode == "other-column" else
               "CREATE TABLE public.witness_1 (witness_1 int)")
    db.execute("CREATE PUBLICATION witness_1 FOR ALL TABLES" if mode == "all-tables" else
               "CREATE PUBLICATION witness_1")
    publications = {"same": "witness_1", "both": "witness_1,remote"}.get(mode, "remote")
    db.execute("CREATE SUBSCRIPTION witness_1 CONNECTION 'dbname=offline' PUBLICATION " +
               publications + " WITH (connect=false,slot_name=NONE)")
    offline(db)


def inventory(db):
    env, = db.execute("""SELECT json_build_object('actor',current_user,'database',current_database(),
       'superuser',(SELECT rolsuper FROM pg_roles WHERE rolname=current_user),
       'databaseCreate',has_database_privilege(current_database(),'CREATE'),
       'mayCreateSubscription',pg_has_role('pg_create_subscription','USAGE'),
       'ownedRoles',ARRAY(SELECT rolname FROM pg_roles WHERE pg_has_role(oid,'USAGE') ORDER BY rolname),
       'schemas',ARRAY(SELECT nspname FROM pg_namespace ORDER BY nspname),
       'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')
                             ORDER BY nspname),'searchPath',current_schemas(true),'currentSchema',current_schema())""").fetchone()
    rels = []
    for n, cols in db.execute("""SELECT c.relname, json_agg(json_build_object('name',a.attname,
        'boolean',a.atttypid='bool'::regtype,'filterSafe',a.atttypid='int4'::regtype,'generated',a.attgenerated<>'')
        ORDER BY a.attnum) FROM pg_class c JOIN pg_attribute a ON a.attrelid=c.oid AND a.attnum>0
        WHERE c.relnamespace='public'::regnamespace AND c.relkind='r' AND c.relpersistence='p'
        AND c.relowner=current_user::regrole AND NOT c.relispartition GROUP BY c.relname"""):
        rels.append(dict(id=dict(schema="public", name=n), columns=cols, owned=True, simplePermanent=True))
    pubs = [row for row, in db.execute("""SELECT json_build_object('name',pubname,'owner',pg_get_userbyid(pubowner),
        'allTables',puballtables,'insert',pubinsert,'update',pubupdate,'delete',pubdelete,'truncate',pubtruncate,
        'viaRoot',pubviaroot,'schemas',ARRAY(SELECT n.nspname FROM pg_publication_namespace ps
        JOIN pg_namespace n ON n.oid=ps.pnnspid WHERE ps.pnpubid=p.oid ORDER BY n.nspname),
        'members',ARRAY(SELECT json_build_object('table',json_build_object('schema',ns.nspname,'name',c.relname),
        'columns',ARRAY(SELECT attname FROM pg_attribute WHERE attrelid=prrelid AND attnum=ANY(prattrs)
        ORDER BY attnum),'predicate',pg_get_expr(prqual,prrelid)) FROM pg_publication_rel
        JOIN pg_class c ON c.oid=prrelid JOIN pg_namespace ns ON ns.oid=c.relnamespace WHERE prpubid=p.oid))
        FROM pg_publication p""")]
    subs = [row for row, in db.execute("""SELECT json_build_object('name',subname,'owner',pg_get_userbyid(subowner),
        'connection',subconninfo,'publications',subpublications,'enabled',subenabled,'binary',subbinary,
        'passwordRequired',subpasswordrequired,'slotName',subslotname,
        'wal',json_build_object('skip',pg_wal_lsn_diff(subskiplsn,'0/0'),
        'origin',coalesce(pg_wal_lsn_diff(pg_replication_origin_progress('pg_'||oid::text,false),'0/0'),0)),
        'syncing',EXISTS(SELECT FROM pg_subscription_rel WHERE srsubid=s.oid)) FROM pg_subscription s""")]
    return dict(env, relations=rels, publications=pubs, subscriptions=subs)


def observe(db, sql):
    # CREATE SLOT defaults to true. Executing its malformed statement in an
    # explicit transaction would test 25001 ahead of connection syntax.
    create = sql.startswith("CREATE SUBSCRIPTION")
    offline(db)
    with nullcontext() if create else db.transaction(force_rollback=True):
        try:
            db.execute(sql)
        except psycopg.Error as error:
            return error.sqlstate, None
        if create:
            raise AssertionError("The malformed connection string was accepted")
        return "00000", inventory(db)


def compact(i, item):
    doc = item["static"]
    contract = doc["staticContract"]
    (op, cmd), = item["ast"]["replicationDDL"]["command"].items()
    assert contract["kind"] == "replication-prerequisites" and contract["operation"] == op
    assert contract["name"] == cmd["name"] and contract["conditions"]
    assert contract["options"] == [o["name"] for o in cmd.get("options", [])]
    assert contract["publications"] == cmd.get("publications", [])
    assert len(contract["objects"]) == len(cmd.get("objects", []))
    for key in ("allTables", "action", "enabled", "ifExists", "cascade"):
        if key in cmd:
            assert contract[key] == cmd[key]
    if i in (4542, 4543, 4544):
        assert contract["obstruction"] == doc["diagnostic"]["code"] == "replication.missing_relation"
        assert doc["status"] == "invalid" and doc["refutation"] == "closed-publication-table"
        assert contract["obligations"] == [] and contract["missingRelation"] == ["witness_1"]
        assert "outputReplicationState" not in doc and "value_1" not in json.dumps(contract)
        return
    assert contract["obstruction"] == BLOCKED.get(i)
    assert "replicationState" in contract["obligations"] and "outputReplicationState" not in doc
    assert "value_1" not in json.dumps(contract)
    if i in BLOCKED:
        assert doc["status"] == "invalid" and doc["refutation"] == "all-local-replication-catalogs"
        assert doc["diagnostic"]["code"] == "replication." + BLOCKED[i]
    else:
        generated(i, doc)


def compare(i, doc, actual):
    code, after = actual
    assert "staticContract" not in doc
    if code == "00000":
        assert i not in BLOCKED and doc["status"] == "valid", (i, doc)
        assert doc["outputReplicationState"] == after, (i, doc, after)
    else:
        assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code, (i, code, doc)
        assert "outputReplicationState" not in doc


def controls(path, state):
    partial = deepcopy(state)
    del partial["replicationState"]["subscriptions"]
    item, = typed(EXE, path, ["ALTER SUBSCRIPTION witness_1 ENABLE"], partial)
    assert item["static"]["status"] == "invalid" and "staticContract" not in item["static"]
    # Purely supplied states. Never enable or refresh a real subscription.
    linked = deepcopy(state)
    sub, = linked["replicationState"]["subscriptions"]
    sub["slotName"] = "offline_slot"
    for enabled, sql in [(False, "ALTER SUBSCRIPTION witness_1 ENABLE"),
                         (True, "ALTER SUBSCRIPTION witness_1 REFRESH PUBLICATION"),
                         (False, "DROP SUBSCRIPTION witness_1")]:
        sub["enabled"] = enabled
        item, = typed(EXE, path, [sql], linked)
        assert item["static"]["status"] == "unsupported" and "outputReplicationState" not in item["static"]


def run(path, db):
    catalog = probes() + probes(True)
    assert len(IDS) == 38 and all(catalog[i]["mode"] == "default" for i in IDS)
    sql = [catalog[i]["sql"] for i in IDS]
    left = typed(EXE, path, sql, {"tables": []})
    canonical = [r["canonical"] for r in left]
    pairs = list(zip(IDS, sql, canonical, strict=True))
    authorize(pairs)
    right = typed(EXE, path, canonical, {"tables": [], "rawModeVariables": []})
    for (i, s, c), a, b in zip(pairs, left, right, strict=True):
        assert a["ast"] == b["ast"] and a["static"] == b["static"], i
        compact(i, a)
        for text in (s, c):
            checked_report(EXE, path, text, a["static"])
    fresh = typed(EXE, path, sql + canonical, None)
    for mode in SCENARIOS:
        setup(db, mode)
        state = dict(tables=[], replicationState=inventory(db))
        if mode == "remote":
            controls(path, state)
        a = typed(EXE, path, sql, state)
        b = typed(EXE, path, canonical, state)
        results = []
        for n, ((i, s, c), before, after) in enumerate(zip(pairs, a, b, strict=True)):
            actual = observe(db, s)
            assert actual == observe(db, c) and before["static"] == after["static"], (mode, i)
            compare(i, before["static"], actual)
            if mode == "empty":
                for row in (fresh[n], fresh[n + len(IDS)]):
                    doc = row["static"]
                    assert doc["status"] == before["static"]["status"] and "staticContract" not in doc
                    if actual[0] != "00000":
                        assert doc["diagnostic"]["code"] == "postgresql." + actual[0]
            if i in {42, 77, 246, 255, 257, 354, 4544, 4545, 4575, 4577, 4580}:
                checked_report(EXE, path, c, before["static"])
            results.append((i, actual[0]))
        assert digest(results) == OUTCOMES[mode] and inventory(db) == state["replicationState"]
        offline(db)
        print("Replication", mode, dict(Counter(code for _, code in results)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        run(Path(tmp) / "schema.json", db)


if __name__ == "__main__":
    main()
