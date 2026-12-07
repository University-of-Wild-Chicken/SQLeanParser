#!/usr/bin/env python3
"""Compare ALTER COLLATION REFRESH VERSION provider observations with PostgreSQL 16."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from check_assurance_cli import EXIT_CODES,invoke
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical,native

PROFILE="sqlean-pg16-collation-version-v0.1"
SETUP="""
CREATE ROLE coll_owner; CREATE ROLE coll_visitor; CREATE SCHEMA cv; CREATE SCHEMA later;
GRANT USAGE ON SCHEMA cv,later TO coll_owner,coll_visitor;
CREATE COLLATION cv.stale(provider=icu,locale='en-US',version='stale');
ALTER COLLATION cv.stale OWNER TO coll_owner;
CREATE COLLATION later.stale(provider=icu,locale='de',version='earlier-version');
CREATE COLLATION cv.bad(provider=libc,locale='C',version='stale');
CREATE COLLATION cv.plain(provider=libc,locale='C');
"""
READ="""
SELECT json_agg(json_build_object('oid',p.oid::int,'schema',nspname,'name',collname,
  'owner',pg_get_userbyid(collowner),'encoding',CASE WHEN collencoding<>-1 THEN pg_encoding_to_char(collencoding) END,
  'provider',collprovider,'stored',collversion,
  'actual',CASE WHEN p.oid<>100 THEN pg_collation_actual_version(p.oid) END,'observed',true) ORDER BY p.oid)
FROM pg_collation p JOIN pg_namespace n ON n.oid=p.collnamespace
WHERE nspname IN ('cv','later') OR (nspname='pg_catalog' AND (p.oid=100 OR collname='en-x-icu'))
"""
CASES=[
    ("coll_owner","ALTER COLLATION stale REFRESH VERSION","valid",None,None),
    ("sqlean_test",'ALTER COLLATION pg_catalog."en-x-icu" REFRESH VERSION',"valid",None,None),
    ("sqlean_test","ALTER COLLATION postgres.cv.plain REFRESH VERSION","valid",None,None),
    ("sqlean_test","ALTER COLLATION later.stale REFRESH VERSION","valid",None,None),
    ("coll_visitor","ALTER COLLATION cv.stale REFRESH VERSION","invalid","postgresql.42501","42501"),
    ("sqlean_test","ALTER COLLATION cv.missing REFRESH VERSION","invalid","postgresql.42704","42704"),
    ("sqlean_test","ALTER COLLATION cv.bad REFRESH VERSION","invalid","postgresql.XX000","XX000"),
    ("sqlean_test",'ALTER COLLATION pg_catalog."default" REFRESH VERSION',"invalid","postgresql.XX000","XX000"),
    ("sqlean_test","ALTER COLLATION unrelated.cv.plain REFRESH VERSION","invalid","postgresql.0A000","0A000"),
]


def report(path,sql,status,code=None,tier="contract"):
    r=invoke(["--assurance",tier,"--schema",str(path)],stdin=sql)
    d=json.loads(r.stdout)
    assert (r.returncode,d["status"],d["profile"])==(EXIT_CODES[status],status,PROFILE),(sql,d)
    if code: assert d["diagnostic"]["code"]==code,(sql,d)
    return d


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin",required=True)
    with connection(ap.parse_args()) as pg,TemporaryDirectory() as tmp:
        native(pg,SETUP)
        path=Path(tmp)/"collations.json"
        for actor,sql,status,code,native_code in CASES:
            state={"database":"postgres","encoding":"UTF8","superuser":actor=="sqlean_test","ownedRoles":[actor],
                   "schemas":["cv","later","pg_catalog"],"usable":["cv","later","pg_catalog"],
                   "searchPath":["cv","later","pg_catalog"],"collations":json.loads(native(pg,READ))}
            path.write_text(json.dumps({"tables":[],"collationVersionState":state}))
            text=canonical(sql)
            assert canonical(text)==text
            for spelling in (sql,text):
                doc=report(path,spelling,status,code)
                # PostgreSQL's unqualified collation lookup uses this effective path.
                prefix=f"BEGIN; SET ROLE {actor}; SET search_path=cv,later,pg_catalog; "
                if native_code: native(pg,prefix+spelling+";",native_code)
                else:
                    actual=json.loads(native(pg,prefix+spelling+"; RESET ROLE; "+READ+"; ROLLBACK"))
                    assert actual==doc["outputCollationVersionState"]["collations"],(sql,actual,doc)
        unknown=deepcopy(state)
        for r in unknown["collations"]: r["observed"]=False
        path.write_text(json.dumps({"tables":[],"collationVersionState":unknown}))
        report(path,"ALTER COLLATION cv.plain REFRESH VERSION","unsupported","collation_version.provider")
        path.write_text(json.dumps({"tables":[],"collationVersionState":state}))
        report(path,CASES[1][1],"checked",tier="checked")
        sqlite=invoke(["--render-assurance","sqlite"],stdin=CASES[1][1])
        assert sqlite.returncode and json.loads(sqlite.stdout)["status"]!="rendered"
    print(f"Passed {len(CASES)} original/canonical collation refresh pairs with catalog and provider versions.")


if __name__=="__main__": main()
