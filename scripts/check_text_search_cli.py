#!/usr/bin/env python3
"""Replay PostgreSQL text search mapping and dictionary changes, catalog dependencies and errors."""
import argparse
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import ROOT, connection

PROFILE="sqlean-pg16-text-search-ddl-v0.1"
PATH="SET search_path=app,public,pg_catalog;"
DICTS="""SELECT json_agg(json_build_object('id',ARRAY[n.nspname,d.dictname],
 'owned',pg_has_role(d.dictowner,'USAGE'),'raw',d.dictinitoption,'template',
 CASE WHEN t.tmplnamespace='pg_catalog'::regnamespace AND t.tmplname IN ('simple','synonym') THEN t.tmplname::text
      WHEN t.tmplinit=0 THEN 'noOptions' ELSE 'other' END) ORDER BY n.nspname,d.dictname)
 FROM pg_ts_dict d JOIN pg_namespace n ON n.oid=d.dictnamespace JOIN pg_ts_template t ON t.oid=d.dicttemplate
 WHERE n.nspname=ANY(current_schemas(true))"""
CONFIGS="""SELECT json_agg(json_build_object('id',ARRAY[n.nspname,c.cfgname],
 'owned',pg_has_role(c.cfgowner,'USAGE'),'tokens',(SELECT json_agg(t.alias ORDER BY tokid)
 FROM ts_token_type(c.cfgparser) t),'mappings',(SELECT coalesce(json_agg(json_build_array(x.alias,x.ds)
 ORDER BY x.alias),'[]') FROM (SELECT t.alias,json_agg(ARRAY[dn.nspname,d.dictname] ORDER BY m.mapseqno) ds
 FROM pg_ts_config_map m JOIN pg_ts_dict d ON d.oid=m.mapdict JOIN pg_namespace dn ON dn.oid=d.dictnamespace
 JOIN ts_token_type(c.cfgparser) t ON t.tokid=m.maptokentype WHERE m.mapcfg=c.oid GROUP BY t.alias) x))
 ORDER BY n.nspname,c.cfgname) FROM pg_ts_config c JOIN pg_namespace n ON n.oid=c.cfgnamespace
 WHERE n.nspname=ANY(current_schemas(true))"""
DEPS="""SELECT coalesce(json_agg(DISTINCT jsonb_build_array(n.nspname,d.dictname)), '[]') FROM pg_depend dep
 JOIN pg_ts_dict d ON d.oid=dep.refobjid JOIN pg_namespace n ON n.oid=d.dictnamespace
 WHERE dep.classid='pg_ts_config'::regclass AND dep.objid='app.cfg'::regconfig AND
 dep.refclassid='pg_ts_dict'::regclass AND n.nspname IN ('app','public')"""
SETUP="""CREATE SCHEMA app; CREATE ROLE reader; GRANT USAGE ON SCHEMA app TO reader;
 CREATE TEXT SEARCH DICTIONARY public.d (TEMPLATE=pg_catalog.simple);
 CREATE TEXT SEARCH DICTIONARY app.d (TEMPLATE=pg_catalog.simple);
 CREATE TEXT SEARCH DICTIONARY app."time" (TEMPLATE=pg_catalog.simple);
 CREATE TEXT SEARCH DICTIONARY app.syn (TEMPLATE=pg_catalog.synonym,SYNONYMS='synonym_sample');
 CREATE TEXT SEARCH CONFIGURATION app.cfg (PARSER=pg_catalog.default);
 CREATE TEXT SEARCH CONFIGURATION public.cfg (PARSER=pg_catalog.default)"""
CONFIG=[
 ("ADD MAPPING FOR word,word WITH d,public.d,d",None),("ADD MAPPING FOR word WITH simple","23505"),
 ("ALTER MAPPING FOR word,email WITH pg_catalog.simple, d",None),
 ("ALTER MAPPING FOR asciiword WITH d,d",None),
 ("ALTER MAPPING FOR email REPLACE d WITH public.d",None),
 ("ALTER MAPPING REPLACE d WITH public.d",None),
 ("ALTER MAPPING REPLACE d WITH simple",None),
 ("ADD MAPPING FOR host WITH time",None), ("ALTER MAPPING FOR host REPLACE time WITH ordinality","42704"),
 ("ALTER MAPPING FOR word WITH absent","42704"),
 ("ADD MAPPING FOR bogus WITH d","22023"),
 ("DROP MAPPING IF EXISTS FOR bogus,bogus","22023"),
 ("DROP MAPPING FOR email,email",None),("DROP MAPPING FOR email","42704"),
 ("DROP MAPPING IF EXISTS FOR email,word",None),("ALTER MAPPING FOR word WITH syn",None),
]
DICTIONARY=[
 ("d (ACCEPT=false)",None),("d (ACCEPT=1)",None),("d (STOPWORDS=english)",None),
 ("d (STOPWORDS, ACCEPT=off, ACCEPT=on)",None),("d (ACCEPT='1')","42601"),
 ("d (ACCEPT=2)","42601"),("d (not_an_option=false)","22023"),("d (ACCEPT)",None),
 ("app.syn (CaseSensitive=on)",None),("syn (CaseSensitive=1)",None),
 ("syn (Synonyms)","22023"),("syn (CaseSensitive=2)","42601"),("absent (x)","42704"),
]


def options(raw):
    # Catalog quotes preserve the node type needed by the dictionary initializer.
    if raw is None:
        return []
    result=[]
    for item in raw.split(", "):
        match=re.fullmatch(r'([a-z_]+) = (?:\'(.*?)\'|(-?[0-9]+))',item)
        assert match,raw
        key,text,number=match.groups()
        value={"text":{"value":text}} if text is not None else {"integer":{"value":int(number)}}
        result.append([key,value])
    return result


def snapshot(psql,role):
    prefix=PATH+"SET ROLE "+role+";"
    ds=json.loads(native(psql,prefix+DICTS))
    for d in ds:
        d["options"]=options(d.pop("raw"))
    cs=json.loads(native(psql,prefix+CONFIGS))
    path=json.loads(native(psql,prefix+"SELECT array_to_json(current_schemas(true))"))
    return {"database":"postgres","namespaces":path,"searchPath":path,"dictionaries":ds,
      "configurations":cs,"stopLists":["english"],"synonymFiles":["synonym_sample"]}


def ordered(s):
    for c in s["configurations"]:
        c["mappings"].sort(key=lambda m:m[0])
    return s


def replay(psql,path,render):
    native(psql,SETUP)
    cases=[("ALTER TEXT SEARCH CONFIGURATION cfg "+s,code,"sqlean_test") for s,code in CONFIG]
    cases += [("ALTER TEXT SEARCH DICTIONARY "+s,code,"sqlean_test") for s,code in DICTIONARY]
    cases += [("ALTER TEXT SEARCH CONFIGURATION absent.cfg ALTER MAPPING FOR word WITH absent.d","42704","sqlean_test"),
              ("ALTER TEXT SEARCH CONFIGURATION cfg ALTER MAPPING FOR word WITH absent.d","3F000","sqlean_test"),
              ("ALTER TEXT SEARCH DICTIONARY absent.d (Accept=true)","3F000","sqlean_test"),
              ("ALTER TEXT SEARCH CONFIGURATION cfg DROP MAPPING FOR word","42501","reader"),
              ("ALTER TEXT SEARCH DICTIONARY d (Accept=true)","42501","reader")]
    for src,code,actor in cases:
        sql=render(src)
        before=snapshot(psql,actor)
        path.write_text(json.dumps({"tables":[],"textSearchState":before}))
        result=invoke(["--assurance","contract","--schema",str(path)],stdin=sql)
        assert result.stdout,(sql,result.stderr)
        r=json.loads(result.stdout)
        status="invalid" if code else "valid"
        assert (r["profile"],r["status"],result.returncode)==(PROFILE,status,EXIT_CODES[status]),(src,r)
        if code:
            assert r["diagnostic"]["code"]=="postgresql."+code,(src,r)
        native(psql,PATH+"SET ROLE "+actor+";"+sql,code)
        after=snapshot(psql,actor)
        expected=before if code else r["outputTextSearchState"]
        assert ordered(after)==ordered(expected),(src,[(k,v) for k,v in expected.items() if after[k]!=v][:1])
        cfg=next(c for c in after["configurations"] if c["id"]==["app","cfg"])
        refs={tuple(d) for _,ds in cfg["mappings"] for d in ds if d[0] in ("app","public")}
        assert refs==set(map(tuple,json.loads(native(psql,DEPS)))),src
    return len(cases)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin",required=True)
    args=ap.parse_args()
    rows=[r["sql"] for r in map(json.loads,(ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines())
          if r["grammar_family"] in {"AlterTSDictionaryStmt","AlterTSConfigurationStmt"}]
    for sql in rows:
        rendered=canonical(sql)
        assert canonical(rendered)==rendered,sql
    assert len(rows)==31
    checks=0
    for render in [lambda s:s,canonical]:
        with connection(args) as psql, TemporaryDirectory() as d:
            checks+=replay(psql,Path(d)/"catalog.json",render)
    print(f"PASS: {len(rows)} upstream text search statements round-trip; {checks} original/canonical native catalog, dependency and SQLSTATE comparisons")


if __name__=="__main__":
    main()
