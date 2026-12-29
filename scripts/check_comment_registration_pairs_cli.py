#!/usr/bin/env python3
"""PostgreSQL 16.15 COMMENT registrations, physical addresses and missing database notices."""
import argparse
from collections import Counter
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest, read, registered
import check_closed_object_targets_cli as targets
from check_assurance_cli import EXE
from check_create_schema_cli import STATE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_membership_cli import GRAPH, FREE
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_role_ddl_cli import FLAG_SQL


IDS = [52,273,*range(2984,2989),*range(2996,2999),3001,3003,3004]
REVIEWED = 'b6dec204294ecc679486be3614f9d84a60a19a8de1e8bd2a5b82eae80f9344a8'
PROFILE = 'sqlean-pg16-object-comment-v0.1'
SHARED = {'database':'pg_database','tablespace':'pg_tablespace','role':'pg_authid'}


NATIVE = {
    'absent': 'c4e4261abdeba6037f0e7331ef87f7617088e993a6f8af87d01e0b8f8d1d4a6a',
    'present': 'eac96a3df311c1cf6333a71741fda1359e1b6b6ad318704a2765b267d76b5a62',
    'restricted': '3238475f244e583a2f68a9d458d95bf77c92b545be5ca75224695709ddeceb0a',
    'SEQUENCE': '246c358b65d38ffba432c4e09454487e50cca9235c6826ac65f8bb460b28dac8',
    'VIEW': '75724504dfe70d72ec5b2ad067557fca7c7e0711d1b65d1fe11aebb0dee46813',
    'MATERIALIZED VIEW': '82843ce2b10479dc08a48bf1091885bbf5ab963c51c2da6cc2c84e61d401e550',
    'INDEX': '61ed57ee09d44d211fe121bd4d33d0b6ab9ee5b272e2d241265c95c084a437fb',
    'FOREIGN TABLE': '260ffeee4ee4aad67227b89d152477ffc1b7a6a7e47a882b470137bb4a4f7566',
}


def snapshot(db):
    objects = read(db,"""WITH o AS (
      SELECT 'pg_class' catalog,c.oid,relname AS name,nspname AS schema,pg_get_userbyid(relowner) AS owner,
        relkind::text,coalesce((SELECT json_agg(json_build_object('name',attname,'number',attnum) ORDER BY attnum)
        FROM pg_attribute WHERE attrelid=c.oid AND NOT attisdropped AND attnum<>0),'[]') AS columns
        FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace WHERE relname='witness_1'
      UNION ALL SELECT 'pg_namespace',oid,nspname,NULL,pg_get_userbyid(nspowner),NULL,'[]'::json
        FROM pg_namespace WHERE nspname='witness_1'
      UNION ALL SELECT 'pg_database',oid,datname,NULL,pg_get_userbyid(datdba),NULL,'[]'::json
        FROM pg_database WHERE datname='witness_1'
      UNION ALL SELECT 'pg_tablespace',oid,spcname,NULL,pg_get_userbyid(spcowner),NULL,'[]'::json
        FROM pg_tablespace WHERE spcname='witness_1'
      UNION ALL SELECT 'pg_authid',oid,rolname,NULL,NULL,NULL,'[]'::json FROM pg_roles WHERE rolname='witness_1')
      SELECT coalesce(json_agg(json_build_object('catalog',catalog,'oid',oid::bigint,'name',name,'schema',schema,
        'owner',owner,'relkind',relkind,'columns',columns) ORDER BY catalog,oid),'[]') FROM o""")
    desc = read(db,registered(objects,[])[0]) if objects else []
    path,schemas,actor = db.execute("""SELECT current_schemas(true),
        ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE') ORDER BY nspname),
        current_user""").fetchone()
    roles = read(db,f"""SELECT json_agg(json_build_object('name',rolname,'flags',{FLAG_SQL},
        'admin',pg_has_role(current_user,oid,'USAGE WITH ADMIN OPTION'),'dropClear',false,'passwordFree',true)
        ORDER BY rolname) FROM pg_roles WHERE oid=10 OR rolname IN ('witness_1','r_view')""")
    inventory = dict(database='postgres',actor=actor,searchPath=path,usableSchemas=schemas,closedNames=['witness_1'],
                     objects=objects,comments=[dict(address=r['address'],text=r['value']) for r in desc])
    catalog = dict(bootstrap='sqlean_test',entries=roles,memberships=read(db,GRAPH.replace(FREE,'ARRAY[]::text[]')))
    return dict(tables=[],schemaState=read(db,STATE),roleCatalog=catalog,commentState=inventory)


def observations(db,rows):
    import psycopg
    ctx = snapshot(db)
    def run(sql):
        notices = []
        def collect(message):
            notices.append(message.sqlstate)
        with db.transaction(force_rollback=True):
            db.add_notice_handler(collect)
            try:
                db.execute(sql)
            except psycopg.Error as exc:
                return exc.sqlstate,notices,None
            finally:
                db.remove_notice_handler(collect)
            return '00000',notices,snapshot(db)['commentState']
    answers = {}
    for i,q,c in rows:
        answers[i] = run(q)
        require(answers[i]==run(c),('native comment rendering',i))
    require(snapshot(db)==ctx,'comment rollback')
    return ctx,rows,answers


def fixtures(db,rows):
    import psycopg
    require([i for i,q,c in rows]==IDS and digest(rows)==REVIEWED,'unreviewed comments')
    yield 'absent',*observations(db,rows)
    site = Path(db.info.host).parent/'comments'
    site.mkdir()
    require(not site.is_symlink() and not list(site.iterdir()),'unexpected private storage')
    db.execute(psycopg.sql.SQL('CREATE TABLESPACE witness_1 LOCATION {}').format(psycopg.sql.Literal(str(site))))
    db.execute('CREATE DATABASE witness_1')
    db.execute("""CREATE ROLE witness_1; CREATE ROLE r_view; CREATE SCHEMA witness_1;
        CREATE TABLE witness_1.witness_1(i int);
        CREATE TABLE public.witness_1(obsolete text,witness_1 int);
        ALTER TABLE public.witness_1 DROP COLUMN obsolete;
        COMMENT ON TABLE public.witness_1 IS 'previous';
        COMMENT ON TABLE witness_1.witness_1 IS 'qualified';
        COMMENT ON COLUMN public.witness_1.witness_1 IS 'column';
        COMMENT ON ROLE witness_1 IS 'role';
        COMMENT ON DATABASE witness_1 IS 'database';
        COMMENT ON TABLESPACE witness_1 IS 'tablespace'""")
    yield 'present',*observations(db,rows)
    with db.transaction(force_rollback=True):
        db.execute('SET LOCAL ROLE r_view')
        yield 'restricted',*observations(db,rows)
    for i,kind,ddl in [(2984,'SEQUENCE','CREATE SEQUENCE witness_1'),
                       (2985,'VIEW','CREATE VIEW witness_1 AS SELECT 1 AS k'),
                       (2986,'MATERIALIZED VIEW','CREATE MATERIALIZED VIEW witness_1 AS SELECT 1 AS k WITH NO DATA'),
                       (2987,'INDEX','CREATE TABLE sample(i int); CREATE INDEX witness_1 ON sample(i)'),
                       (2988,'FOREIGN TABLE','CREATE FOREIGN DATA WRAPPER inert NO HANDLER; '
                        'CREATE SERVER empty FOREIGN DATA WRAPPER inert; CREATE FOREIGN TABLE witness_1(k int) SERVER empty')]:
        with db.transaction(force_rollback=True):
            db.execute('DROP TABLE public.witness_1')
            db.execute(ddl)
            db.execute(f"COMMENT ON {kind} witness_1 IS 'previous'")
            yield kind,*observations(db,[r for r in rows if r[0]==i])
    db.execute('DROP DATABASE witness_1')
    db.execute('DROP TABLESPACE witness_1')


def target(doc):
    cmd = doc['ast']['commentOn']['command']
    kind = cmd['kind']
    label = {'materializedView':'MATERIALIZED VIEW','foreignTable':'FOREIGN TABLE'}.get(kind,kind.upper())
    column = cmd['path'][-1] if kind=='column' else None
    names = cmd['path'][:-1] if column else cmd['path']
    return dict(objectKind=label,catalog=SHARED.get(kind,'pg_class'),name=names[-1],
                database=None,schema=names[-2] if len(names)>1 else None,column=column,
                store='pg_shdescription' if kind in SHARED else 'pg_description',
                remove=not cmd['text'],warnIfAbsent=kind=='database')


def pairs(binary,path):
    data = probes()
    require(all(data[i]['mode']=='default' for i in IDS),'unexpected comment mode')
    texts = [data[i]['sql'] for i in IDS]
    source = typed(binary,path,texts,dict(tables=[]))
    rows = [(i,q,a['canonical']) for i,q,a in zip(IDS,texts,source,strict=True)]
    require(digest(rows)==REVIEWED,('changed comments',digest(rows)))
    other = typed(binary,path,texts,dict(tables=[],rawModeVariables=[]))
    require([x['static'] for x in source]==[x['static'] for x in other],'empty raw variables changed comments')
    rendered = typed(binary,path,[c for i,q,c in rows],dict(tables=[]))
    for (i,q,c),a,b in zip(rows,source,rendered,strict=True):
        require(a['ast']==b['ast'] and a['static']==b['static'] and b['canonical']==c,('rendering',i))
        if i in targets.PAIRS[targets.COMMENT]:
            targets.inspect(a['static'],targets.COMMENT)
            plan = a['static']['staticContract']
            require(all(plan[k]==v for k,v in target(a).items()),('missing target',i,plan))
            for sql in (q,c):
                checked_report(binary,path,sql,a['static'])
        else:
            from check_object_visibility_cli import restore
            prior = restore(a['static'], {273:'00000', 3001:'42704', 3003:'42704', 3004:'00000'}[i])
            require(prior['status']=='unsupported' and prior['diagnostic']['code']=='comment.catalog',
                    ('open comment',i))
            for sql in (q,c):
                checked_report(binary,path,sql,a['static'])
    for ctx in [None,dict(tables=[],rawModeVariables=['x']),dict(tables=[],extra=True),dict(tables=[],currentDatabase='postgres')]:
        docs = typed(binary,path,texts,ctx)
        for doc in docs:
            require(doc['static'].get('staticContract',{}).get('kind')!='comment-prerequisites',
                    ('unexpected fallback',doc['canonical']))
    present = dict(tables=[dict(name='witness_1',columns=[dict(name='witness_1',type='int')])])
    source = typed(binary,path,texts,present)
    canonical = typed(binary,path,[c for i,q,c in rows],present)
    required = [('schemaState','SchemaContract.Context'),('roleCatalog','RoleContract.Catalog'),
                ('commentState','CommentContract.State')]
    for (i,q,c),a,b in zip(rows,source,canonical,strict=True):
        row = a['static']
        require(a['ast']==b['ast'] and a['canonical']==b['canonical']==c and row==b['static'],('rendering',i))
        report = dict(row['staticContract'])
        expected = dict(**target(a),kind='comment-prerequisites',stage='catalog-check',status='unsupported',
                        resolution='registration',obligations=[dict(field=f,type=t) for f,t in required])
        require(row['profile']==PROFILE and row['status']=='unsupported' and row['evidence']=='none' and
                row['diagnostic']['code']=='comment.catalog' and report.pop('conditions') and report==expected and
                not any(k.startswith('output') for k in row),('comment prerequisites',i,row))
        for sql in (q,c):
            checked_report(binary,path,sql,row)
    return rows


def compare(i,doc,ctx,answer):
    row = doc['static']
    code,notices,after = answer
    require(row['profile']==PROFILE and 'staticContract' not in row,('inventory superseded',i))
    if code!='00000':
        prior = 'comment.permission' if code=='42501' and i!=2996 else 'postgresql.'+code
        require(row['status']=='invalid' and row['diagnostic']['code']==prior and
                not any(k.startswith('output') for k in row),('refusal',i,prior,row))
        return
    old = ctx['commentState']
    require(row['status']=='valid' and row['evidence']=='declarative-derivation' and row['outputColumns']==[] and
            row.get('catalogUnchanged',False)==(old==after) and row['outputCommentState']==after,
            ('comment successor',i,row.get('diagnostic')))
    spec = target(doc)
    if notices:
        require(notices==['3D000'] and spec['warnIfAbsent'] and row['warnings']==['database does not exist'] and
                row['commentAddress'] is None and row['commentCatalog'] is None and old==after,('absent database',i))
        return
    space = (spec['schema'] or 'public') if spec['catalog']=='pg_class' else None
    obj, = [o for o in old['objects'] if o['catalog']==spec['catalog'] and o['schema']==space and o['name']==spec['name']]
    number = 0
    if spec['column']:
        number, = [a['number'] for a in obj['columns'] if a['name']==spec['column']]
        require(number==2,'expected a dropped physical column before the target')
    require(row['commentAddress']==dict(catalog=obj['catalog'],oid=obj['oid'],subId=number)
            and row['warnings']==[] and row['commentCatalog']==spec['store'],('native comment address',i))


def replay(binary,path,ctx,rows,answers):
    left = typed(binary,path,[q for i,q,c in rows],ctx)
    right = typed(binary,path,[c for i,q,c in rows],ctx)
    for (i,q,c),a,b in zip(rows,left,right,strict=True):
        require(a['ast']==b['ast'] and a['canonical']==b['canonical']==c and a['static']==b['static'],
                ('registered rendering',i))
        compare(i,a,ctx,answers[i])
        for text in (q,c):
            checked_report(binary,path,text,a['static'])


def side_file(binary,path,ctx,rows):
    state = path.with_name('comments.json')
    state.write_text(json.dumps(ctx['commentState']))
    cases = [q for i,q,c in rows if i in (2998,3001,3003,3004)]
    inline = typed(binary,path,cases,ctx)
    for schema in [dict(tables=[]),{k:v for k,v in ctx.items() if k!='commentState'}]:
        path.write_text(json.dumps(schema))
        for sql,doc in zip(cases,inline,strict=True):
            result = subprocess.run([binary,'--assurance','contract','--schema',path,'--comment-state',state],
                                    text=True,capture_output=True,input=sql,timeout=30)
            actual = json.loads(result.stdout)
            if len(schema)==1:
                require(result.returncode==3 and actual['status']=='unsupported' and
                        actual['diagnostic']['code']=='comment.catalog' and 'staticContract' not in actual,
                        ('partial side inventory',sql,actual))
            else:
                require(result.returncode==0 and actual==doc['static'],('side inventory',sql,actual.get('diagnostic')))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    outcomes = {i:set() for i in IDS}
    counts = Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp)/'schema.json'
        rows = pairs(args.binary,path)
        for label,ctx,subset,answers in fixtures(db,rows):
            codes = [(i,v[0],v[1]) for i,v in answers.items()]
            require(digest(codes)==NATIVE[label],('native outcomes changed',label,codes))
            for i,state,_ in codes:
                counts[state]+=1
                outcomes[i].add(state)
            replay(args.binary,path,ctx,subset,answers)
            if label=='present':
                side_file(args.binary,path,ctx,subset)
    require(sum(counts.values())==44 and all('00000' in s and s-{'00000'} for s in outcomes.values()),
            'expected both outcomes per generated pair')
    print('Passed 13 COMMENT pairs, 44 registered comparisons and physical address checks.',dict(counts))


if __name__=='__main__':
    main()
