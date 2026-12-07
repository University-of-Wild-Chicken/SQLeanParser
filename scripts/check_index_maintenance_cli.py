#!/usr/bin/env python3
"""Compare CLUSTER and REINDEX target selection, physical replacement and clustering markers."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT, invoke, EXIT_CODES
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection

PROFILE = "sqlean-pg16-index-maintenance-v0.1"
SETUP = """CREATE SCHEMA work; CREATE TABLE work.a(k int, v text); CREATE TABLE work.b(k int);
CREATE INDEX ia ON work.a(k); CREATE INDEX ib ON work.a(v);
CREATE INDEX ip ON work.a(k) WHERE k>0; CREATE INDEX ic ON work.b(k);
INSERT INTO work.a SELECT i,'v' || i FROM generate_series(1,51) i"""
INDEXES = """SELECT json_agg(json_build_object('schema','work','name',i.relname,'table',t.relname,
'clustered',indisclustered,'valid',indisvalid,'clusterableMethod',pg_index_has_property(i.oid,'clusterable'),
'hasPredicate',indpred IS NOT NULL) ORDER BY i.relname)
FROM pg_index p JOIN pg_class i ON i.oid=indexrelid JOIN pg_class t ON t.oid=indrelid
WHERE t.relnamespace='work'::regnamespace"""
CASES = [
 ("CLUSTER work.a", "invalid", "42704"), ("CLUSTER work.a USING ip","invalid","0A000"),
 ("CLUSTER work.a USING ic","invalid","42809"), ("CLUSTER work.a USING ia","valid",None),
 ("CLUSTER VERBOSE work.a","valid",None), ("CLUSTER ib ON work.a","valid",None),
 ("CLUSTER (VERBOSE false) work.a","valid",None), ("CLUSTER","valid",None), ("CLUSTER VERBOSE","valid",None),
 ("REINDEX INDEX work.ib","valid",None), ("REINDEX TABLE work.a","valid",None),
 ("REINDEX (CONCURRENTLY false, VERBOSE) INDEX CONCURRENTLY work.ia","valid",None),
 ("REINDEX SCHEMA work","valid",None), ("REINDEX (CONCURRENTLY true) SYSTEM","invalid","0A000"),
 ("REINDEX DATABASE absent","invalid","0A000"), ("REINDEX (BOGUS true) TABLE work.a","invalid","42601"),
 ("CLUSTER (VERBOSE 'yes') work.a","invalid","42601"),
 ("REINDEX (TABLESPACE pg_default) INDEX work.ia","unsupported",None),
]


def schema(psql):
    actor = native(psql, "SELECT current_user")
    objects = [{"id":{"kind":kind,"name":name,"schema":ns},"owner":actor,"columns":cols}
               for kind,name,ns,cols in [("table","a","work",["k","v"]),("table","b","work",["k"]),
                                          ("schema","work",None,[]),("database","postgres",None,[])]]
    return {"tables":[],"privilegeState":{"database":"postgres","currentUser":actor,"sessionUser":actor,
            "roles":[actor],"namespaces":["pg_catalog","public","work"],"usableSchemas":["pg_catalog","public","work"],
            "searchPath":["pg_catalog","public"],"objects":objects,"acl":[]},
            "indexMaintenance":{"superuser":True,"indexes":json.loads(native(psql,INDEXES))}}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin", required=True)
    args = ap.parse_args()
    source = [json.loads(s) for s in (ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    sqls = [r["sql"] for r in source if r["grammar_family"] in {"ClusterStmt","ReindexStmt"}]
    for sql in sqls:
        rendered = canonical(sql)
        assert canonical(rendered) == rendered, sql
    count = 0
    for render in (False,True):
        with connection(args) as psql, TemporaryDirectory() as d:
            native(psql, SETUP)
            path = Path(d)/"state.json"
            for sql,status,err in CASES:
                text = canonical(sql) if render else sql
                before = schema(psql)
                path.write_text(json.dumps(before))
                proc=invoke(["--assurance","contract","--schema",str(path)],stdin=text)
                report=json.loads(proc.stdout)
                if (proc.returncode,report["status"],report["profile"]) != (EXIT_CODES[status],status,PROFILE):
                    raise AssertionError((sql,report))
                if status == "invalid" and report["diagnostic"]["code"] != "postgresql."+err:
                    raise AssertionError((sql,err,report))
                files = lambda: json.loads(native(psql, """SELECT json_object_agg(relname,relfilenode)
                    FROM pg_class WHERE relnamespace='work'::regnamespace AND relkind='i'"""))
                old = files()
                native(psql,text,err)
                if status == "valid":
                    assert report["outputIndexMaintenance"] == schema(psql)["indexMaintenance"], text
                    if sql.startswith("REINDEX"):
                        new = files()
                        assert sorted(i["name"] for i in report["selectedIndexes"]) == sorted(n for n in old if old[n]!=new[n]), text
                count += 1
            tx=Path(d)/"tx.json"
            tx.write_text('{"phase":"active"}')
            for sql,state in [("CLUSTER", "25001"),("CLUSTER work.a",None),("REINDEX INDEX CONCURRENTLY work.ia","25001"),
                              ("REINDEX TABLE work.a",None),("REINDEX SCHEMA work","25001")]:
                proc=invoke(["--assurance","contract","--schema",str(path),"--transaction-state",str(tx)],stdin=sql)
                assert json.loads(proc.stdout)["status"] == ("invalid" if state else "valid"), (sql,proc.stdout)
                native(psql,"BEGIN;"+sql+";ROLLBACK",state)
                count += 1
    print(f"PASS: {len(sqls)} original index maintenance syntax round trips, {count} native index, SQLSTATE and transaction comparisons")


if __name__ == "__main__":
    main()
