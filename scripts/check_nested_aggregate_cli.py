#!/usr/bin/env python3
"""Check lexical scopes, grouping and nested aggregate result types on original and rendered SQL."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection

CASES = [
    ("SELECT a.id FROM a WHERE a.n > (SELECT avg(b.n) FROM b WHERE b.id=a.id) ORDER BY id",None),
    ("SELECT sum(a.n)/2.0 FROM a WHERE a.n > (SELECT min(b.n) FROM b WHERE b.id=a.id)",None),
    ("SELECT id,sum(n) FROM a GROUP BY id HAVING sum(n) > (SELECT avg(n) FROM b) ORDER BY id",None),
    ("SELECT id FROM a WHERE id IN (SELECT b.id FROM b GROUP BY b.id HAVING sum(b.n)>1) ORDER BY id",None),
    ("SELECT count(*),sum(src.n) FROM (SELECT a.n FROM a WHERE n>(SELECT avg(n) FROM b)) src",None),
    ("SELECT a.id FROM a WHERE a.n > (SELECT avg(b.n) FROM b WHERE b.id=missing.id)","42P01"),
    ("SELECT a.id FROM a WHERE a.n > (SELECT avg(b.n),sum(b.n) FROM b)","42601"),
    ("SELECT a.id,sum(a.n) FROM a WHERE n>(SELECT min(n) FROM b)","42803"),
    ("SELECT a.n FROM a WHERE n>(SELECT avg(b.n) FROM b AS a)","42P01"),
    ("SELECT t.id FROM a t WHERE t.n > (SELECT min(v.n) FROM b v WHERE v.id = z.id)","42P01"),
    ("SELECT t.id FROM a t WHERE t.n > (SELECT min(v.n) FROM b v WHERE z.id = v.id)","42P01"),
    ("SELECT t.id FROM a t WHERE t.n > (SELECT min(b.n) FROM b v WHERE z.id = v.id)","42P01"),
    ("SELECT t.id FROM a t WHERE t.n > (SELECT min(v.n),count(*) FROM b v WHERE v.id=t.id)","42601"),
    ("SELECT t.id FROM a t WHERE t.n > (SELECT min(v.n),count(*) FROM b v WHERE v.id=z.id)","42P01"),
    ("SELECT id,sum(n) FROM a WHERE n>(SELECT min(v.n),max(v.n) FROM b v)","42601"),
    ("SELECT sum(n),id FROM a WHERE n>(SELECT max(v.n) FROM b v)","42803"),
    ("SELECT id,min(n),max(n) FROM a WHERE n>(SELECT min(v.n) FROM b v)","42803"),
    ("SELECT id,sum(n) FROM a WHERE n>(SELECT min(v.n) FROM b v WHERE z.id = v.id)","42P01"),
    ("SELECT t.id FROM a t WHERE t.n > (SELECT min(v.n) FROM b v WHERE v.id=t.id) ORDER BY id",None),
    ("SELECT a.id FROM a WHERE a.n>(SELECT min(a.n) FROM b)","42803"),
    ("SELECT t.id FROM a t WHERE t.n>(SELECT sum(t.n),avg(v.n) FROM b v)","42803"),
    ("SELECT t.id FROM a t WHERE t.n>(SELECT min(t.n) FROM b v WHERE v.id=z.id)","42803"),
    ("SELECT t.id FROM a t WHERE t.n>(SELECT min(t.n) FROM b t WHERE t.id=1)",None),
    ("SELECT t.id FROM a t WHERE t.n>(SELECT min(v.n) FROM b v WHERE t.id=v.id)",None),
]
def main():
    parser=argparse.ArgumentParser();parser.add_argument("--local-bin",required=True); args=parser.parse_args()
    schema={"tables":[{"name":x,"schema":"public","exposeUnqualified":True,
        "columns":[{"name":"id","type":"integer","nullable":False},{"name":"n","type":"numeric","nullable":True}]} for x in ['a','b']]}
    with TemporaryDirectory() as tmp,connection(args) as db:
        path=Path(tmp)/"catalog.json";path.write_text(json.dumps(schema))
        native(db,"CREATE TABLE a(id integer NOT NULL,n numeric); CREATE TABLE b(id integer NOT NULL,n numeric); INSERT INTO a VALUES (1,4),(2,2); INSERT INTO b VALUES (1,2),(1,3),(2,NULL)")
        assert native(db, "SHOW server_version_num") == "160015"
        for source,expected in CASES:
            for sql in [source,canonical(source)]:
                p=invoke(["--assurance","contract","--schema",str(path)],stdin=sql)
                report=json.loads(p.stdout)
                checked=invoke(["--assurance","checked","--schema",str(path)],stdin=sql)
                run=json.loads(checked.stdout)
                assert report["profile"]==run["profile"]=="sqlean-pg16-nested-aggregates-v0.1",(sql,report,run)
                if expected:
                    assert report["status"]=="invalid" and run["status"]=="rejected",(sql,report,run)
                    assert p.returncode==checked.returncode==1
                    assert report["diagnostic"]["code"]==run["diagnostic"]["code"]=="postgresql."+expected
                    assert report["refutation"]=="nested-aggregate-comparison" and report["externalConditions"],report
                    native(db,"PREPARE q AS "+sql,expected)
                else:
                    assert report["status"]=="valid" and run["status"]=="checked",(sql,report,run)
                    assert p.returncode==checked.returncode==0
                    assert report["outputColumns"]==run["outputColumns"] and report["evidence"]=="declarative-derivation"
                    native(db,"PREPARE q AS "+sql)
                    native(db,sql)
                    # Inspect PostgreSQL's output names and typmods, including aggregate arithmetic.
                    native_desc=json.loads(native(db,"BEGIN; CREATE TEMP VIEW inspected AS "+sql+"; SELECT json_agg(json_build_array(attname,format_type(atttypid,atttypmod)) ORDER BY attnum) FROM pg_attribute WHERE attrelid='inspected'::regclass AND attnum>0; ROLLBACK"))
                    aliases={"int32":"integer","int64":"bigint"}
                    actual=[[c["name"],aliases.get(c["type"],c["type"])] for c in report["outputColumns"]]
                    assert actual==native_desc,(sql,actual,native_desc)
    print(f"PASS: {len(CASES)} nested aggregate controls on original and rendered SQL, including lexical shadowing, width and grouping errors")
if __name__=="__main__":
    main()
