#!/usr/bin/env python3
"""Compare stock integer operator-class/family transitions to PG16 system catalogs."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection

PROFILE = "sqlean-pg16-operator-classes-v0.1"
ADMIN, USER = "sqlean_test", "op_reader"
PREFIX = "SET search_path=app;"
NAMES = ["ints", "hints", "incomplete", "ints_btree", "absent", "fresh"]
HASH_ITEMS = "OPERATOR 1 =, FUNCTION 1 pg_catalog.hashint4(integer)"
EXTENDED = "FUNCTION 2 (integer) pg_catalog.hashint4extended(integer,bigint)"
BT_ITEMS = ", ".join(f"OPERATOR {i} {op}" for i, op in enumerate(["<","<=","=",">=",">"],1)) + ", FUNCTION 1 pg_catalog.btint4cmp(int,int)"
CASES = [
    ("CREATE OPERATOR FAMILY app.ints USING hash","valid",None),
    ("CREATE OPERATOR FAMILY ints USING hash","invalid","42710"),
    ("CREATE OPERATOR FAMILY fresh USING hash","invalid","42501",USER),
    ("CREATE OPERATOR CLASS hints DEFAULT FOR TYPE int USING hash FAMILY ints AS "+HASH_ITEMS,"invalid","42710"),
    ("CREATE OPERATOR CLASS hints FOR TYPE int USING hash FAMILY absent AS "+HASH_ITEMS,"invalid","42704"),
    ("CREATE OPERATOR CLASS incomplete FOR TYPE int USING hash AS OPERATOR 1 =","unsupported",None),
    ("CREATE OPERATOR CLASS app.hints FOR TYPE integer USING hash FAMILY app.ints AS "+HASH_ITEMS,"valid",None),
    ("ALTER OPERATOR FAMILY ints USING hash ADD "+EXTENDED,"invalid","42501",USER),
    ("ALTER OPERATOR FAMILY ints USING hash ADD "+EXTENDED,"valid",None),
    ("ALTER OPERATOR FAMILY ints USING hash DROP OPERATOR 1 (integer)","invalid","2BP01"),
    ("ALTER OPERATOR FAMILY ints USING hash DROP FUNCTION 2 (smallint)","invalid","42704"),
    ("ALTER OPERATOR FAMILY ints USING hash DROP FUNCTION 2 (integer)","valid",None),
    ("ALTER OPERATOR FAMILY ints USING hash ADD "+EXTENDED+", OPERATOR 1 pg_catalog.= (smallint, integer) FOR SEARCH","valid",None),
    ("DROP OPERATOR CLASS hints USING hash","invalid","42501",USER),
    ("DROP OPERATOR CLASS hints USING hash","invalid","2BP01",ADMIN,"CREATE INDEX sample_hash ON app.sample USING hash (n app.hints)"),
    ("DROP OPERATOR FAMILY ints USING hash RESTRICT","invalid","2BP01"),
    ("DROP OPERATOR FAMILY ints USING hash CASCADE","unsupported",None),
    ("DROP OPERATOR CLASS app.hints USING hash RESTRICT","valid",None,ADMIN,"DROP INDEX app.sample_hash"),
    ("DROP OPERATOR CLASS IF EXISTS app.hints USING hash","valid",None),
    ("DROP OPERATOR FAMILY ints USING hash","valid",None),
    ("DROP OPERATOR FAMILY IF EXISTS absent USING hash","valid",None),
    ("DROP OPERATOR CLASS absent USING hash","invalid","42704"),
    ("CREATE OPERATOR CLASS ints_btree FOR TYPE integer USING btree AS "+BT_ITEMS,"valid",None),
    ("DROP OPERATOR FAMILY ints_btree USING btree","valid",None,ADMIN,"CREATE INDEX sample_btree ON app.sample (n app.ints_btree); DROP INDEX app.sample_btree"),
]

def key(schema, name, method):
    return dict(schema=schema, name=name, method=method)

def slot(fn, number, left, right):
    return dict(isFunction=fn, number=number, left=left, right=right)

def snapshot(db, actor):
    def q(sql):
        return json.loads(native(db, PREFIX + f"SET ROLE {actor};" + sql))
    def rows(sql):
        return q("SELECT coalesce(json_agg(row_to_json(z)),'[]') FROM (" + sql + ") z")
    role = q("""SELECT json_build_object('actor',current_user,'superuser',(SELECT rolsuper FROM pg_roles WHERE rolname=current_user),
        'ownedRoles',ARRAY(SELECT rolname FROM pg_roles WHERE pg_has_role(oid,'USAGE') ORDER BY 1),
        'ownedSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE pg_has_role(nspowner,'USAGE') ORDER BY 1),
        'schemas',ARRAY(SELECT nspname FROM pg_namespace ORDER BY 1),
        'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE') ORDER BY 1),
        'createSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'CREATE') ORDER BY 1),
        'creationSchema',current_schema,'searchPath',current_schemas(true),'methods',ARRAY(SELECT amname FROM pg_am ORDER BY 1))""")
    protos, members = [], []
    for fn in (False, True):
        table = "pg_amproc" if fn else "pg_amop"
        pre = "amproc" if fn else "amop"
        num, callable_ = ("amprocnum", "amproc") if fn else ("amopstrategy", "amopopr")
        callee = ("JOIN pg_proc p ON p.oid=e.amproc" if fn else "JOIN pg_operator p ON p.oid=e.amopopr")
        result = "p.prorettype" if fn else "p.oprresult"
        name = "p.proname" if fn else "p.oprname"
        args = "ARRAY(SELECT x::bigint FROM unnest(p.proargtypes) x)" if fn else "ARRAY[p.oprleft::bigint,p.oprright::bigint]"
        from_ = f"""FROM {table} e JOIN pg_opfamily f ON f.oid=e.{pre}family
            JOIN pg_namespace n ON n.oid=f.opfnamespace JOIN pg_am a ON a.oid=f.opfmethod"""
        cols = f"e.{num} AS num,e.{pre}lefttype::bigint AS l,e.{pre}righttype::bigint AS r,e.{callable_}::oid::bigint AS oid"
        filter_ = f"""WHERE n.nspname='pg_catalog' AND f.opfname='integer_ops' AND a.amname IN ('hash','btree')
            AND e.{pre}lefttype IN (20,21,23) AND e.{pre}righttype IN (20,21,23)"""
        if fn:
            filter_ += " AND (e.amprocnum=1 OR (a.amname='hash' AND e.amprocnum=2))"
        for x in rows(f"SELECT a.amname,{cols},{name} AS symbol,{args} AS args,{result}::bigint AS result {from_} {callee} {filter_} ORDER BY 1,2,3,4"):
            protos.append(dict(method=x["amname"],slot=slot(fn,x["num"],x["l"],x["r"]),oid=x["oid"],symbol=x["symbol"],args=x["args"],result=x["result"]))
        for x in rows(f"""SELECT n.nspname,f.opfname,a.amname,{cols},cn.nspname AS cns,c.opcname {from_}
            LEFT JOIN pg_depend d ON d.classid='{table}'::regclass AND d.objid=e.oid AND d.refclassid='pg_opclass'::regclass AND d.deptype='i'
            LEFT JOIN pg_opclass c ON c.oid=d.refobjid LEFT JOIN pg_namespace cn ON cn.oid=c.opcnamespace
            WHERE n.nspname='app' ORDER BY 1,2,3,4,5,6"""):
            members.append(dict(family=key(x["nspname"],x["opfname"],x["amname"]),slot=slot(fn,x["num"],x["l"],x["r"]),oid=x["oid"],
                                boundClass=key(x["cns"],x["opcname"],x["amname"]) if x["opcname"] else None))
    families, classes = [], []
    for cls in (False, True):
        pre, table = ("opc","pg_opclass") if cls else ("opf","pg_opfamily")
        extra = ",x.opcdefault,x.opcintype::bigint AS input,f.opfname,fn.nspname AS fns" if cls else ""
        join = " JOIN pg_opfamily f ON f.oid=x.opcfamily JOIN pg_namespace fn ON fn.oid=f.opfnamespace" if cls else ""
        for x in rows(f"""SELECT n.nspname AS schema,x.{pre}name AS name,a.amname AS method,pg_get_userbyid(x.{pre}owner) AS owner,
             EXISTS(SELECT FROM pg_depend d WHERE d.refclassid='{table}'::regclass AND d.refobjid=x.oid AND d.deptype='n') AS blocked,
             EXISTS(SELECT FROM pg_depend d WHERE d.classid='{table}'::regclass AND d.objid=x.oid AND d.deptype='e') AS protected {extra}
             FROM {table} x JOIN pg_namespace n ON n.oid=x.{pre}namespace JOIN pg_am a ON a.oid=x.{pre}method {join}
             WHERE n.nspname='app' ORDER BY 1,2,3"""):
            obj=dict(key=key(x["schema"],x["name"],x["method"]),owner=x["owner"],protectedObject=x["protected"],normalDependents=x["blocked"])
            if cls:
                classes.append(dict(obj,family=key(x["fns"],x["opfname"],x["method"]),input=x["input"],isDefault=x["opcdefault"]))
            else:
                families.append(obj)
    defaults = q("""SELECT json_agg(json_build_array(amname,opcintype::bigint) ORDER BY amname,opcintype)
        FROM pg_opclass JOIN pg_am ON pg_am.oid=opcmethod WHERE opcdefault AND opcintype IN (20,21,23) AND amname IN ('btree','hash')""")
    return dict(role, closedNames=NAMES, prototypes=protos, defaults=defaults, families=families, classes=classes, members=members)

def normalize(state):
    return {k: sorted(v,key=lambda x:json.dumps(x,sort_keys=True)) if k in ("families","classes","members","defaults") else v for k,v in state.items()}

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--local-bin",required=True)
    args=p.parse_args()
    count=0
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/"state.json"
        for render in (False,True):
            with connection(args) as db:
                version=int(native(db,"SHOW server_version_num"))
                assert 160000 <= version < 170000
                native(db,"CREATE SCHEMA app; CREATE ROLE op_reader; GRANT USAGE ON SCHEMA app TO PUBLIC; CREATE TABLE app.sample(n integer); INSERT INTO app.sample VALUES (2),(1),(2),(NULL)")
                for case in CASES:
                    source,status,code=case[:3]
                    actor=case[3] if len(case)>3 else ADMIN
                    if len(case)>4: native(db,case[4])
                    before=snapshot(db,actor)
                    path.write_text(json.dumps({"tables":[],"operatorFamilyState":before}))
                    sql=canonical(source) if render else source
                    proc=invoke(["--assurance","contract","--schema",str(path)],stdin=sql)
                    assert proc.stdout,(sql,proc.stderr)
                    report=json.loads(proc.stdout)
                    assert (report.get("profile"),report["status"],proc.returncode)==(PROFILE,status,EXIT_CODES[status]),(sql,report)
                    native(db,PREFIX+f"SET ROLE {actor};"+("BEGIN;" if status=="unsupported" else "")+sql+(";ROLLBACK" if status=="unsupported" else ""),code)
                    after=normalize(snapshot(db,actor))
                    expected=normalize(report["outputOperatorFamilyState"] if status=="valid" else before)
                    for k,v in after.items(): assert expected[k]==v,(sql,k,expected[k],v)
                    if source.startswith("DROP OPERATOR CLASS hints") and code=="2BP01":
                        assert native(db,"SET enable_seqscan=off; SELECT count(*) FROM app.sample WHERE n=2")=="2"
                    count+=1
    print(f"PASS: {len(CASES)} operator class/family forms, {count} original/canonical catalog, dependency and SQLSTATE comparisons on PostgreSQL {version}")

if __name__=="__main__":
    main()
