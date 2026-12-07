#!/usr/bin/env python3
"""Compare publication and disconnected subscription changes to PostgreSQL 16 local catalogs."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection

PROFILE = "sqlean-pg16-logical-replication-v0.1"
ADMIN = "sqlean_test"
USER = "rep_editor"
PATH = "SET search_path=repapp,repaux;"


def snapshot(psql, actor):
    def sql(query):
        return native(psql, "SET ROLE " + actor + ";" + PATH + query)

    def data(query):
        return json.loads(sql(query))

    rels = data("""SELECT json_agg(json_build_object('id',json_build_object('schema',ns.nspname,'name',c.relname),
          'owned',pg_has_role(c.relowner,'USAGE'),'simplePermanent', c.relkind='r' AND c.relpersistence='p'
          AND NOT c.relispartition AND NOT EXISTS (SELECT 1 FROM pg_inherits WHERE inhrelid=c.oid OR inhparent=c.oid),
          'columns',(SELECT json_agg(json_build_object('name',a.attname,'boolean',a.atttypid='boolean'::regtype,
                      'xml',a.atttypid='xml'::regtype, 'filterSafe',a.atttypid IN ('xml'::regtype,'bool'::regtype,'int2'::regtype,'int4'::regtype,'int8'::regtype,'text'::regtype)
                      AND a.attcollation IN (0,'"default"'::regcollation,'"C"'::regcollation,'"POSIX"'::regcollation),
                      'generated',a.attgenerated<>'') ORDER BY a.attnum)
                     FROM pg_attribute a WHERE a.attrelid=c.oid AND a.attnum>0 AND NOT a.attisdropped))
          ORDER BY ns.nspname,c.relname)
          FROM pg_class c JOIN pg_namespace ns ON c.relnamespace=ns.oid
          WHERE ns.nspname IN ('repapp','repaux') AND relkind IN ('r','p')""")
    pubs = data("""SELECT COALESCE(json_agg(json_build_object('name',p.pubname,'owner',pg_get_userbyid(p.pubowner),
      'allTables',p.puballtables,'insert',p.pubinsert,'update',p.pubupdate,'delete',p.pubdelete,
      'truncate',p.pubtruncate,'viaRoot',p.pubviaroot,'schemas',COALESCE((SELECT json_agg(n.nspname ORDER BY n.nspname)
         FROM pg_publication_namespace ps JOIN pg_namespace n ON n.oid=ps.pnnspid WHERE ps.pnpubid=p.oid),'[]'),
      'members',COALESCE((SELECT json_agg(json_build_object('table',json_build_object('schema',ns.nspname,'name',c.relname),
        'columns',COALESCE((SELECT json_agg(a.attname ORDER BY a.attnum) FROM pg_attribute a
          WHERE a.attrelid=c.oid AND a.attnum=ANY(pr.prattrs)),'[]'),'predicate',pg_get_expr(pr.prqual, pr.prrelid))
        ORDER BY ns.nspname,c.relname) FROM pg_publication_rel pr JOIN pg_class c ON c.oid=pr.prrelid
        JOIN pg_namespace ns ON ns.oid=c.relnamespace WHERE pr.prpubid=p.oid),'[]')) ORDER BY p.pubname),'[]')
        FROM pg_publication p""")
    for pub in pubs:
        for member in pub["members"]:
            raw = member["predicate"]
            if raw is not None:
                xml = {"a IS DOCUMENT": {"xmlDocument": {"column": "a", "negated": False}},
                       "(NOT a IS DOCUMENT)": {"xmlDocument": {"column": "a", "negated": True}},
                       "XMLEXISTS(('//foo[text() = ''bar'']'::text) PASSING (a))":
                           {"xmlExists": {"column": "a", "xpath": "//foo[text() = 'bar']"}}}
                if raw in xml:
                    member["predicate"] = xml[raw]
                    continue
                decoded = {"ok": ("flag", "ok", False), "(NOT ok)": ("flag", "ok", True),
                           "(id IS NOT NULL)": ("nullTest", "id", True), "(id IS NULL)": ("nullTest", "id", False)}
                kind, col, neg = decoded[raw]
                member["predicate"] = {kind: {"column": col, "negated": neg}}
    # PG restricts subconninfo to sufficiently privileged roles. Run this one
    # read as the cluster owner while computing actor privileges separately.
    subs = json.loads(native(psql, """SELECT COALESCE(json_agg(json_build_object('name',s.subname,
       'owner',pg_get_userbyid(s.subowner),'connection',s.subconninfo,'publications',s.subpublications,
       'slotName',s.subslotname,'enabled',s.subenabled,'binary',s.subbinary,'passwordRequired',s.subpasswordrequired,
       'wal',json_build_object('skip',pg_wal_lsn_diff(s.subskiplsn,'0/0'),
            'origin',coalesce(pg_wal_lsn_diff(pg_replication_origin_progress('pg_'||s.oid::text,false),'0/0'),0)),
       'syncing',EXISTS(SELECT 1 FROM pg_subscription_rel sr WHERE sr.srsubid=s.oid)) ORDER BY s.subname),'[]')
       FROM pg_subscription s WHERE s.subdbid=(SELECT oid FROM pg_database WHERE datname=current_database())"""))
    env = data("""SELECT json_build_object('actor',current_user,'database',current_database(),
        'superuser',(SELECT rolsuper FROM pg_roles WHERE rolname=current_user),
        'databaseCreate',has_database_privilege(current_database(),'CREATE'),
        'mayCreateSubscription',pg_has_role('pg_create_subscription','USAGE'),
        'ownedRoles',(SELECT json_agg(rolname ORDER BY rolname) FROM pg_roles WHERE pg_has_role(oid,'USAGE')),
        'schemas',ARRAY['pg_catalog','repapp','repaux'],'usableSchemas',current_schemas(true),
        'currentSchema',current_schema(),'searchPath',current_schemas(true))""")
    return {**env, "relations": rels, "publications": pubs, "subscriptions": subs}


def sorted_inventory(state):
    for p in state["publications"]:
        p["schemas"].sort()
        p["members"].sort(key=lambda m: (m["table"]["schema"], m["table"]["name"]))
    for kind in ["publications", "subscriptions"]:
        state[kind].sort(key=lambda item: item["name"])
    return state


CASES = [
    (ADMIN, "CREATE PUBLICATION missing_prefix FOR docs", "42601"),
    (ADMIN, "ALTER PUBLICATION missing_pub ADD docs *", "42601"),
    (ADMIN, "ALTER PUBLICATION missing_pub SET CURRENT_SCHEMA", "42601"),
    (ADMIN, "CREATE PUBLICATION invalid_list FOR TABLE docs, CURRENT_SCHEMA", "42601"),
    (ADMIN, "CREATE PUBLICATION invalid_list FOR TABLES IN SCHEMA repaux, ONLY docs", "42601"),
    (ADMIN, "CREATE PUBLICATION invalid_list FOR TABLES IN SCHEMA repaux, docs(id)", "42601"),
    (ADMIN, "CREATE PUBLICATION p FOR TABLE ONLY docs(ok,id) WHERE (ok) WITH (publish='insert,update,insert')", None),
    (ADMIN, "ALTER PUBLICATION p SET TABLE testpub_rf_tbl5 WHERE (a IS DOCUMENT)", None),
    (ADMIN, "ALTER PUBLICATION p SET TABLE testpub_rf_tbl5 WHERE (a IS NOT DOCUMENT)", None),
    (ADMIN, "ALTER PUBLICATION p SET TABLE testpub_rf_tbl5 WHERE (xmlexists('//foo[text() = ''bar'']' PASSING BY VALUE a))", None),
    (ADMIN, "ALTER PUBLICATION p SET TABLE docs WHERE (xmlexists('/a' PASSING id))", "42883"),
    (ADMIN, "ALTER PUBLICATION p SET TABLE ONLY docs(ok,id) WHERE (ok)", None),
    (ADMIN, "ALTER PUBLICATION p ADD TABLE docs", "42710"),
    (ADMIN, "ALTER PUBLICATION p ADD TABLES IN SCHEMA repaux", "22023"),
    (ADMIN, "ALTER PUBLICATION p SET TABLE docs WHERE (NOT ok), TABLES IN SCHEMA repaux", None),
    (ADMIN, "ALTER PUBLICATION p SET (publish_via_partition_root=1, publish='')", None),
    (ADMIN, "ALTER PUBLICATION p SET (publish_via_partition_root='1')", "42601"),
    (ADMIN, "ALTER PUBLICATION p SET (publish='INSERT,truncate')", None),
    (ADMIN, "ALTER PUBLICATION p SET (publish='read')", "42601"),
    (ADMIN, "ALTER PUBLICATION p SET (publish='update',publish='delete')", "42601"),
    (ADMIN, "ALTER PUBLICATION p DROP TABLES IN SCHEMA repaux", None),
    (ADMIN, "ALTER PUBLICATION p SET TABLE docs WHERE (id IS NOT NULL), crumbs *, docs", "unsupported"),
    (ADMIN, "ALTER PUBLICATION p SET TABLE docs WHERE (id IS NOT NULL), crumbs *", None),
    (ADMIN, "ALTER PUBLICATION p DROP TABLE crumbs", None),
    (ADMIN, "ALTER PUBLICATION p DROP TABLE crumbs", "42704"),
    (ADMIN, "ALTER PUBLICATION p DROP TABLE docs(ok)", "42601"),
    (ADMIN, "CREATE PUBLICATION duplicates FOR TABLE crumbs,crumbs", None),
    (ADMIN, "CREATE PUBLICATION bad FOR TABLE docs(id,id)", "42710"),
    (ADMIN, "CREATE PUBLICATION bad FOR TABLE docs(generated)", "42P10"),
    (ADMIN, "CREATE PUBLICATION bad FOR TABLE docs(missing)", "42703"),
    (ADMIN, "CREATE PUBLICATION bad FOR TABLE docs WHERE (missing)", "42703"),
    (ADMIN, "CREATE PUBLICATION ns FOR TABLES IN SCHEMA CURRENT_SCHEMA,repaux", None),
    (ADMIN, "CREATE PUBLICATION allpub FOR ALL TABLES", None),
    (ADMIN, "ALTER PUBLICATION allpub ADD TABLE docs", "55000"),
    (ADMIN, "CREATE PUBLICATION elsewhere FOR TABLE vanished", "42P01"),
    (ADMIN, "CREATE PUBLICATION elsewhere FOR TABLE unlogged_rows", "unsupported"),
    (ADMIN, "CREATE PUBLICATION analytical FOR TABLE docs WHERE (id + 2 > 5)", "unsupported"),
    (USER, "CREATE PUBLICATION owned FOR TABLE own_rows", None),
    (USER, "CREATE PUBLICATION bad FOR TABLE docs", "42501"),
    (USER, "CREATE PUBLICATION all_bad FOR ALL TABLES", "42501"),
    (USER, "ALTER PUBLICATION p SET (publish='insert')", "42501"),
    (USER, "ALTER PUBLICATION owned ADD TABLES IN SCHEMA repaux", "42501"),
    (ADMIN, "CREATE SUBSCRIPTION sub CONNECTION 'dbname=unavailable' PUBLICATION remote_a,remote_b WITH (connect=false,slot_name=NONE)", None),
    (ADMIN, "ALTER SUBSCRIPTION sub SKIP (lsn='0/0')", "22023"),
    (ADMIN, "ALTER SUBSCRIPTION sub SKIP (lsn='0/12345')", None),
    (ADMIN, "ALTER SUBSCRIPTION sub SKIP (lsn='ff/FFFFFFFF')", None),
    (ADMIN, "ALTER SUBSCRIPTION sub SKIP (lsn=NONE)", None),
    (ADMIN, "ALTER SUBSCRIPTION sub SKIP (lsn='NONE')", "22P02"),
    (ADMIN, "ALTER SUBSCRIPTION sub SKIP (lsn='0/000000001')", "22P02"),
    (ADMIN, "ALTER SUBSCRIPTION sub SKIP (lsn)", "42601"),
    (ADMIN, "ALTER SUBSCRIPTION sub SKIP (other)", "42601"),
    (ADMIN, "ALTER SUBSCRIPTION sub SKIP (lsn=NONE,lsn='junk')", "42601"),
    (ADMIN, "ALTER SUBSCRIPTION sub SKIP (lsn='junk',lsn=NONE)", "22P02"),
    (USER, "ALTER SUBSCRIPTION sub SKIP (other)", "42501"),
    (ADMIN, "ALTER SUBSCRIPTION missing SKIP (other)", "42704"),
    (ADMIN, "ALTER SUBSCRIPTION sub ADD PUBLICATION remote_c WITH (refresh=false)", None),
    (ADMIN, "ALTER SUBSCRIPTION sub ADD PUBLICATION remote_a WITH (refresh=false)", "42710"),
    (ADMIN, "ALTER SUBSCRIPTION sub SET PUBLICATION remote_b,remote_a WITH (refresh=false,copy_data=true)", None),
    (ADMIN, "ALTER SUBSCRIPTION sub DROP PUBLICATION remote_a WITH (refresh=false)", None),
    (ADMIN, "ALTER SUBSCRIPTION sub DROP PUBLICATION remote_b WITH (refresh=false)", "42P17"),
    (ADMIN, "ALTER SUBSCRIPTION sub CONNECTION ''", None),
    (ADMIN, "ALTER SUBSCRIPTION sub SET (slot_name='local_slot',binary)", None),
    (ADMIN, "ALTER SUBSCRIPTION sub SET (slot_name='BadName')", "42602"),
    (ADMIN, "ALTER SUBSCRIPTION sub SET (binary='yes')", "42601"),
    (ADMIN, "DROP SUBSCRIPTION sub", "unsupported"),
    (ADMIN, "ALTER SUBSCRIPTION sub SET (slot_name=NONE)", None),
    (ADMIN, "ALTER SUBSCRIPTION sub DISABLE", None),
    (ADMIN, "ALTER SUBSCRIPTION sub SET PUBLICATION remote_x", "unsupported"),
    (ADMIN, "ALTER SUBSCRIPTION sub REFRESH PUBLICATION", "unsupported"),
    (ADMIN, "ALTER SUBSCRIPTION sub ENABLE", "unsupported"),
    (USER, "DROP SUBSCRIPTION sub", "42501"),
    (ADMIN, "DROP SUBSCRIPTION sub RESTRICT", None),
    (ADMIN, "DROP SUBSCRIPTION sub", "42704"),
    (ADMIN, "DROP SUBSCRIPTION IF EXISTS sub CASCADE", None),
    (ADMIN, "CREATE SUBSCRIPTION linked CONNECTION '' PUBLICATION remote", "unsupported"),
    (ADMIN, "CREATE SUBSCRIPTION bad CONNECTION '' PUBLICATION a,a WITH (connect=false)", "42710"),
    (ADMIN, "CREATE SUBSCRIPTION bad CONNECTION '' PUBLICATION a WITH (connect=false,enabled=true)", "42601"),
    (ADMIN, "CREATE SUBSCRIPTION bad CONNECTION '' PUBLICATION a WITH (connect=false,create_slot=true)", "42601"),
    (ADMIN, "CREATE SUBSCRIPTION bad CONNECTION '' PUBLICATION a WITH (connect=false,copy_data=true)", "42601"),
    (ADMIN, "CREATE SUBSCRIPTION bad CONNECTION '' PUBLICATION a WITH (connect=false,slot_name='Bad')", "42602"),
    (ADMIN, "CREATE SUBSCRIPTION \"Upper\" CONNECTION '' PUBLICATION missing WITH (connect=false)", None),
    (ADMIN, "ALTER SUBSCRIPTION \"Upper\" SET (slot_name=NONE)", None),
    (ADMIN, "DROP SUBSCRIPTION \"Upper\"", None),
]


def exercise(psql, path, rendered):
    native(psql, "CREATE ROLE rep_editor; GRANT CREATE ON DATABASE postgres TO rep_editor; "
           "CREATE SCHEMA repapp; CREATE SCHEMA repaux; GRANT USAGE ON SCHEMA repapp,repaux TO rep_editor; "
           "CREATE TABLE repapp.testpub_rf_tbl5(a xml); CREATE TABLE repapp.docs(id integer PRIMARY KEY, ok boolean, generated integer GENERATED ALWAYS AS (id+1) STORED); "
           "CREATE TABLE repapp.crumbs(id integer); CREATE UNLOGGED TABLE repapp.unlogged_rows (id integer); "
           "CREATE TABLE repaux.own_rows(id integer); ALTER TABLE repaux.own_rows OWNER TO rep_editor")
    for actor, sql, wanted in CASES:
        source = canonical(sql) if rendered else sql
        before = snapshot(psql, actor)
        path.write_text(json.dumps({"tables": [], "replicationState": before}))
        proc = invoke(["--assurance", "contract", "--schema", str(path)], stdin=source)
        doc = json.loads(proc.stdout)
        expected = "valid" if wanted is None else ("unsupported" if wanted == "unsupported" else "invalid")
        assert (proc.returncode, doc["status"], doc.get("profile")) == (EXIT_CODES[expected], expected, PROFILE), (source, doc)
        if wanted == "unsupported":
            assert "outputReplicationState" not in doc, (source,doc)
            continue
        if wanted:
            assert doc["diagnostic"]["code"] == "postgresql." + wanted, (source, doc)
        native(psql, "SET ROLE " + actor + ";" + PATH + source, wanted)
        after = snapshot(psql, actor)
        if wanted:
            assert before == after, source
        else:
            assert doc["outputColumns"] == [] and doc["outputCollations"] == [], (source,doc)
            assert sorted_inventory(doc["outputReplicationState"]) == sorted_inventory(after), (source,doc,after)
    # PostgreSQL checks the target against the replication origin and accepts equality.
    native(psql, "CREATE SUBSCRIPTION origin_test CONNECTION '' PUBLICATION src WITH (connect=false,slot_name=NONE)")
    native(psql, "SELECT pg_replication_origin_advance('pg_'||oid::text,'A/BC') FROM pg_subscription WHERE subname='origin_test'")
    for target, expected in [("A/BB","22023"),("A/BC",None),("B/0",None),("none",None)]:
        before = snapshot(psql, ADMIN)
        sql = "ALTER SUBSCRIPTION origin_test SKIP (lsn='" + target + "')"
        path.write_text(json.dumps({"tables": [], "replicationState": before}))
        text = canonical(sql) if rendered else sql
        proc = invoke(["--assurance","contract","--schema",str(path)], stdin=text)
        out = json.loads(proc.stdout)
        native(psql, text, expected)
        if expected:
            assert out["status"]=="invalid" and out["diagnostic"]["code"]=="postgresql."+expected, out
        else:
            assert out["status"]=="valid" and sorted_inventory(out["outputReplicationState"])==sorted_inventory(snapshot(psql, ADMIN)), out
    native(psql, "DROP SUBSCRIPTION origin_test")
    # No native subscriptions in this gate may open a publisher connection.
    assert native(psql, "SELECT count(*) FROM pg_stat_subscription WHERE pid IS NOT NULL") == "0"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    originals = [json.loads(line) for line in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    expected = {"CreatePublicationStmt": (49, 50), "AlterPublicationStmt": (47, 50),
                "CreateSubscriptionStmt": (32, 32), "AlterSubscriptionStmt": (26, 26), "DropSubscriptionStmt": (5, 5)}
    for family, (floor, total) in expected.items():
        rows = [r for r in originals if r["grammar_family"] == family]
        successes = 0
        for r in rows:
            q = invoke(["--postgres"], stdin=r["sql"])
            if q.returncode == 0:
                assert canonical(q.stdout) == q.stdout.strip(), r
                successes += 1
        assert len(rows) == total and successes >= floor, (family, successes, total)
    for render in [False, True]:
        with TemporaryDirectory() as temp, connection(args) as psql:
            exercise(psql, Path(temp) / "replication.json", render)
    print(f"PASS: {(len(CASES) + 4) * 2} source/canonical publication and subscription controls, with local catalog "
          "transitions, native SQLSTATEs, and explicit publisher-dependent boundaries.")


if __name__ == "__main__":
    main()
