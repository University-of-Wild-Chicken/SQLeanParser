#!/usr/bin/env python3
"""Replay PostgreSQL 16 address, owner and rename productions against pinned local catalogs."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
import check_closed_object_targets_cli as targets
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_object_owner_cli import ROLES, catalog_row
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_rename_cli import MEMBERS
from check_role_ddl_cli import ROWS as ROLE_ROWS
from check_create_schema_cli import STATE as SCHEMA_ROWS
from check_schema_moves_cli import location_sql


RANGES = (
    (30,30), (200,201), (203,206), (208,213), (215,222), (4445,4455), (4459,4464),
    (4466,4478), (4482,4491), (4493,4497), (4499,4508), (4512,4538),
    (124,124), (382,383), (385,388), (390,400), (402,412), (414,425), (429,435),
    (4237,4242), (4244,4246), (4249,4250), (4252,4253), (4255,4256), (4265,4267),
    (4269,4270), (4272,4272), (4274,4274), (4276,4276), (4278,4284), (4287,4295),
    (153,156), (158,163), (274,277), (279,288), (2172,2173), (2175,2178),
    (2180,2200), (2203,2209), (2211,2213), (2215,2226), (2948,2951), (2954,2954),
    (2989,2995), (3000,3000), (3002,3002), (3005,3019), (3021,3021),
    (3023,3032), (3034,3036), (3038,3063),
)
ADJACENT = ((29,29), (52,52), (174,177), (180,181), (186,190), (199,199),
            (272,273), (2984,2988), (2996,2999), (3001,3001), (3003,3004),
            (4314,4316), (4320,4321), (4330,4334), (4343,4343))
EXTRA = '2445ee188ce064d9ffe622e22deefe8c22bfeaf859b9c15a30c485cd39216f27'
MATCHING = '6aec6136980d1524743d36fa12b256004a436ca9061c7c6b6500a58b87daca96'
REVIEWED = '63feba2ec58d547061a016a2c3ade63c559a543f8c1faa32ca367724414ac9da'


def digest(rows):
    return hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()


SETUPS = {
    'absent': '',
    'table': """
        CREATE ROLE local_recipient NOLOGIN;
        CREATE SCHEMA witness_1;
        CREATE TABLE public.witness_1(witness_1 integer CONSTRAINT witness_1 CHECK(witness_1>0));
        COMMENT ON TABLE public.witness_1 IS 'previous';
        COMMENT ON COLUMN public.witness_1.witness_1 IS 'previous';
        CREATE POLICY witness_1 ON public.witness_1 USING(true);
        CREATE RULE witness_1 AS ON DELETE TO public.witness_1 DO INSTEAD NOTHING;
        CREATE FUNCTION public.witness_1() RETURNS integer LANGUAGE SQL RETURN 1;
        GRANT EXECUTE ON FUNCTION public.witness_1() TO local_recipient;
        SELECT lo_create(1);
        COMMENT ON FUNCTION public.witness_1() IS 'previous';
        COMMENT ON CONSTRAINT witness_1 ON public.witness_1 IS 'previous';
        CREATE COLLATION public.witness_1 FROM "C";
        CREATE TEXT SEARCH DICTIONARY public.witness_1 (TEMPLATE=pg_catalog.simple);
        CREATE TEXT SEARCH CONFIGURATION public.witness_1 (COPY=pg_catalog.simple);
    """,
    'domain': """
        CREATE DOMAIN public.witness_1 AS integer CONSTRAINT witness_1 CHECK(VALUE>0);
        CREATE AGGREGATE public.witness_1(*) (SFUNC=pg_catalog.int8inc, STYPE=bigint, INITCOND='0');
        COMMENT ON AGGREGATE public.witness_1(*) IS 'previous';
        COMMENT ON CONSTRAINT witness_1 ON DOMAIN public.witness_1 IS 'previous';
    """,
}

# Only these (catalog, name) lookups are closed. The selection includes
# successor spellings so post-state reads do not lose an object on rename.
NAMES = ['witness_1','missing','fresh']
INVENTORY = {
    'pg_proc': ('proname','proowner','pronamespace',['authorization']),
    'pg_type': ('typname','typowner','typnamespace',['_witness_1','_fresh','int4','_int4']),
    'pg_class': ('relname','relowner','relnamespace',[]),
    'pg_opfamily': ('opfname','opfowner','opfnamespace',[]),
    'pg_opclass': ('opcname','opcowner','opcnamespace',[]),
    'pg_collation': ('collname','collowner','collnamespace',[]),
    'pg_conversion': ('conname','conowner','connamespace',[]),
    'pg_statistic_ext': ('stxname','stxowner','stxnamespace',[]),
    'pg_ts_dict': ('dictname','dictowner','dictnamespace',[]),
    'pg_ts_config': ('cfgname','cfgowner','cfgnamespace',[]),
    'pg_ts_parser': ('prsname',None,'prsnamespace',[]),
    'pg_ts_template': ('tmplname',None,'tmplnamespace',[]),
    'pg_largeobject_metadata': ('o.oid::text','lomowner',None,['1']),
    'pg_namespace': ('nspname','nspowner',None,[]),
    'pg_extension': ('extname','extowner',None,['plpgsql']),
    'pg_language': ('lanname','lanowner',None,['sql']),
    'pg_am': ('amname',None,None,['btree','heap']),
    'pg_event_trigger': ('evtname','evtowner',None,[]),
    'pg_foreign_data_wrapper': ('fdwname','fdwowner',None,[]),
    'pg_foreign_server': ('srvname','srvowner',None,[]),
    'pg_publication': ('pubname','pubowner',None,[]),
    'pg_subscription': ('subname','subowner',None,[]),
}
FIELDS = {
    'pg_proc': dict(acl='proacl',kind='prokind',args='proargtypes::oid[]'),
    'pg_type': dict(acl='typacl',kind='typtype',array_oid='nullif(typarray,0)',
                    implicit="typsubscript='array_subscript_handler'::regproc",
                    row_type="EXISTS (SELECT FROM pg_class c WHERE c.oid=o.typrelid AND c.relkind<>'c')"),
    'pg_class': dict(kind='relkind',acl='relacl'),
    'pg_namespace': dict(acl='nspacl'),
    'pg_am': dict(kind='amtype'),
    'pg_language': dict(acl='lanacl'),
    'pg_largeobject_metadata': dict(acl='lomacl'),
    'pg_opfamily': dict(method='(SELECT amname FROM pg_am WHERE oid=opfmethod)'),
    'pg_opclass': dict(method='(SELECT amname FROM pg_am WHERE oid=opcmethod)'),
}
CLOSED = [[('pg_largeobject' if cat=='pg_largeobject_metadata' else cat),n]
          for cat,(_,_,_,extra) in INVENTORY.items() for n in NAMES+extra] + [["pg_authid",n] for n in ("witness_1","missing")]


def object_sql():
    rows = []
    for cat,(field,owner,ns,extra) in INVENTORY.items():
        names = ','.join(repr(n) for n in NAMES+extra)
        where = f'{field} IN ({names})'
        if cat=='pg_collation':
            where += " AND collencoding IN (-1,pg_char_to_encoding(current_setting('server_encoding')))"
        q = catalog_row(cat,field,owner or 'unused',where,ns=ns,**FIELDS.get(cat,{}))
        rows.append(q.replace('pg_get_userbyid(o.unused)','current_user'))
    return "SELECT json_agg(obj ORDER BY obj->>'catalog',(obj->>'oid')::bigint) FROM ("+' UNION ALL '.join(rows)+') rows'


OBJECTS = object_sql()
ACTORS = ROLES.replace('ACTOR','current_user') + " WHERE rolname IN (current_user,'local_recipient','witness_1','missing')"
RELATIONS = """SELECT coalesce(json_agg(json_build_object('oid',c.oid::bigint,
  'rowType',nullif(c.reltype,0)::bigint,'systemProtected',false,
  'parents',ARRAY(SELECT inhparent::bigint FROM pg_inherits WHERE inhrelid=c.oid ORDER BY inhseqno),
  'typed',c.reloftype<>0,'typedDependents',EXISTS(SELECT FROM pg_class t WHERE t.reloftype=c.reltype AND c.reltype<>0))
  ORDER BY c.oid),'[]') FROM pg_class c WHERE c.relnamespace='public'::regnamespace"""
SIGNATURES = """SELECT coalesce(json_agg(json_build_object('oid',oid::bigint,'allArgs',
    coalesce(proallargtypes,proargtypes::oid[])::bigint[]) ORDER BY oid),'[]')
    FROM pg_proc WHERE proname IN ('witness_1','missing','fresh','authorization')"""


def registered(objects,members):
    points = sorted({(x['catalog'],x['oid']) for x in objects+members})
    values = ','.join(f"('{cat}'::regclass,{oid}::oid)" for cat,oid in points)
    registry = f"WITH registered(classoid,objoid) AS (VALUES {values}) "
    descriptions = registry + """SELECT coalesce(json_agg(json_build_object('address',
      json_build_object('catalog',classoid::regclass::text,'oid',objoid::bigint,'subId',subid),'value',description)
      ORDER BY classoid,objoid,subid),'[]') FROM registered JOIN (
       SELECT classoid,objoid,objsubid AS subid,description FROM pg_description UNION ALL
       SELECT classoid,objoid,0,description FROM pg_shdescription) d USING (classoid,objoid)"""
    membership = registry + """, acl AS (
        SELECT 'pg_proc'::regclass classoid,oid objoid,proacl::text[] actual FROM pg_proc
        UNION ALL SELECT 'pg_type'::regclass,oid,typacl::text[] FROM pg_type)
        SELECT json_agg(json_build_object(
          'address',json_build_object('catalog',r.classoid::regclass::text,'oid',r.objoid::bigint,'subId',0),
          'extension',(SELECT d.refobjid::bigint FROM pg_depend d WHERE d.classid=r.classoid AND d.objid=r.objoid
            AND d.objsubid=0 AND d.refclassid='pg_extension'::regclass AND d.deptype='e'),
          'acl',CASE WHEN a.actual IS NULL THEN '[]'::json ELSE json_build_array(json_build_array(0,a.actual)) END,
          'initialAcl',coalesce((SELECT json_agg(json_build_array(p.objsubid,p.initprivs::text[]) ORDER BY p.objsubid)
            FROM pg_init_privs p WHERE p.classoid=r.classoid AND p.objoid=r.objoid AND p.privtype='e'),'[]'))
          ORDER BY r.classoid,r.objoid) FROM registered r LEFT JOIN acl a USING(classoid,objoid)
          WHERE r.classoid IN ('pg_proc'::regclass,'pg_type'::regclass,'pg_collation'::regclass,
             'pg_ts_dict'::regclass,'pg_ts_config'::regclass)"""
    return descriptions,membership


def read(db,query):
    return db.execute(query).fetchone()[0]


def comments(db):
    # The physical attnums include implicit system columns as well.
    objects = read(db,"""WITH o AS (
      SELECT 'pg_class' AS catalog,c.oid,c.relname AS name,n.nspname AS schema,
        pg_get_userbyid(c.relowner) AS owner,c.relkind::text AS relkind,
        coalesce((SELECT json_agg(json_build_object('name',attname,'number',attnum) ORDER BY attnum)
         FROM pg_attribute WHERE attrelid=c.oid AND NOT attisdropped AND attnum<>0),'[]') AS columns
        FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace WHERE c.relname='witness_1'
      UNION ALL SELECT 'pg_namespace',oid,nspname,NULL,pg_get_userbyid(nspowner),NULL,'[]'::json
        FROM pg_namespace WHERE nspname='witness_1')
      SELECT coalesce(json_agg(json_build_object('catalog',catalog,'oid',oid::bigint,'name',name,
        'schema',schema,'owner',owner,'relkind',relkind,'columns',columns) ORDER BY catalog,oid),'[]') FROM o""")
    require(read(db,"""SELECT NOT EXISTS(SELECT FROM pg_database WHERE datname='witness_1')
       AND NOT EXISTS(SELECT FROM pg_tablespace WHERE spcname='witness_1')
       AND NOT EXISTS(SELECT FROM pg_roles WHERE rolname='witness_1')"""),'unexpected global witness')
    rows = read(db,registered(objects,[])[0]) if objects else []
    path,schemas,database,actor = db.execute("""SELECT current_schemas(true),
        ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')),
        current_database(),current_user""").fetchone()
    return dict(database=database,actor=actor,searchPath=path,usableSchemas=schemas,closedNames=['witness_1'],
                objects=objects,comments=[dict(address=d['address'],text=d['value']) for d in rows])


def moves(db,catalog):
    # Include the public and stock namespaces referenced by the physical
    # class columns. Namespace dependency rows are looked up separately.
    state = deepcopy(catalog)
    owners = state['inventory']['owners']
    names = catalog_row('pg_namespace','nspname','nspowner',"nspname IN ('public','pg_catalog')",acl='nspacl')
    owners['objects'].extend(read(db,'SELECT json_agg(obj) FROM ('+names+') ns'))
    owners['roles'] = read(db,ACTORS.replace("'local_recipient',","'local_recipient','pg_database_owner',"))
    q = location_sql(owners['objects'],state['inventory']['members'])
    extensions = read(db,"""SELECT json_agg(json_build_object('oid',e.oid::bigint,'relocatable',extrelocatable,
      'members',ARRAY(SELECT json_build_object('catalog',classid::regclass::text,'oid',objid::bigint,'subId',objsubid)
        FROM pg_depend WHERE refclassid='pg_extension'::regclass AND refobjid=e.oid AND deptype='e'),
      'noRelocate',ARRAY[]::bigint[])) FROM pg_extension e""")
    require(len(extensions)==1 and not any(o['catalog']=='pg_conversion' for o in owners['objects']),
            'private extension or conversion inventory')
    move = dict(catalog=state,**read(db,q),extensions=extensions,defaultConversions=[],
                accessMethods=read(db,'SELECT json_agg(amname) FROM pg_am'))
    return dict(tables=[],schemaMoveState=move),q


def snapshot(db):
    dbname,actor,path,schemas,lo = db.execute("""SELECT current_database(),current_user,current_schemas(true),
      ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')),
      current_setting('lo_compat_privileges')::boolean WHERE session_user=current_user""").fetchone()
    require(path==['pg_catalog','public'] and actor=='sqlean_test' and not lo,(path,actor,lo))
    objects = read(db,OBJECTS)
    member_sql = MEMBERS
    for token,cat in [('CLASSES','pg_class'), ('TYPES','pg_type')]:
        member_sql = member_sql.replace(token,','.join(str(o['oid']) for o in objects if o['catalog']==cat) or 'NULL')
    members = read(db,member_sql)
    owner = dict(database=dbname,actor=actor,sessionUser=actor,roles=read(db,ACTORS),searchPath=path,
                 usableSchemas=schemas,objects=objects,closedNames=CLOSED)
    rename = dict(owners=owner,relations=read(db,RELATIONS),members=members,signatures=read(db,SIGNATURES))
    desc_sql,mem_sql = registered(objects,members)
    casts = read(db,"""SELECT coalesce(json_agg(json_build_object('oid',oid::bigint,
       'first',castsource::bigint,'second',casttarget::bigint)),'[]') FROM pg_cast
       WHERE castsource IN (23,1007) AND casttarget IN (23,1007)""")
    transforms = read(db,"""SELECT coalesce(json_agg(json_build_object('oid',oid::bigint,
       'first',trftype::bigint,'second',trflang::bigint)),'[]') FROM pg_transform
       WHERE trftype IN (23,1007) AND trflang=(SELECT oid FROM pg_language WHERE lanname='sql')""")
    sql_oid, = [o['oid'] for o in objects if o['catalog']=='pg_language' and o['name']=='sql']
    require(not casts and not transforms and {23,1007}<={o['oid'] for o in objects if o['catalog']=='pg_type'},
            (casts,transforms))
    catalog = dict(inventory=rename,closedNames=CLOSED,casts=casts,transforms=transforms,
                 closedCasts=[[a,b] for a in (23,1007) for b in (23,1007)],
                 closedTransforms=[[a,sql_oid] for a in (23,1007)],loCompatPrivileges=lo,
                 descriptions=read(db,desc_sql),membership=read(db,mem_sql))
    contexts = {key: {'tables':[],key:value} for key,value in
                [('objectOwners',owner),('renameState',rename),('catalogObjects',catalog)]}
    contexts['schemaMoveState'],move_sql = moves(db,catalog)
    contexts['commentState'] = dict(tables=[],schemaState=read(db,SCHEMA_ROWS),
                                   roleCatalog=read(db,ROLE_ROWS),commentState=comments(db))
    return contexts,(member_sql,desc_sql,mem_sql,move_sql)


def family(sql):
    if ' SET SCHEMA ' in sql:
        return 'schemaMoveState'
    if sql.startswith(tuple('COMMENT ON '+kind+' ' for kind in
                      ('TABLE','SEQUENCE','FOREIGN TABLE','VIEW','MATERIALIZED VIEW',
                       'INDEX','COLUMN','DATABASE','ROLE','TABLESPACE'))):
        return 'commentState'
    if sql.startswith(('ALTER EXTENSION','COMMENT')):
        return 'catalogObjects'
    return 'renameState' if ' RENAME ' in sql else 'objectOwners'


def observe(db,queries,sql):
    import psycopg
    members,descriptions,membership,moved = queries
    executed = False
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            executed = True
            key = family(sql)
            if key=='objectOwners':
                rows = read(db,OBJECTS)
            elif key=='renameState':
                rows = dict(objects=read(db,OBJECTS),members=read(db,members))
            elif key=='schemaMoveState':
                rows = read(db,moved)
            elif key=='commentState':
                rows = comments(db)
            else:
                rows = read(db,descriptions if sql.startswith('COMMENT') else membership)
            return '00000',rows
    except psycopg.Error as exc:
        if executed:
            raise
        return exc.sqlstate,None

STATES = {
    'absent':'25bac88ded1c6f0e2bcdd82eba71776d6eeea56c645ae238556747a4ec3906e3',
    'table':'b354555ce5e1dad1527d95f466bf774d7ee5fcff2d97fac29b94cda8b2763baf',
    'domain':'e30c8beefeab2cb80b1347f3d757907f38fd7797c01ae9b4d3c8b80b178889bc',
}
CONTROLS = {
 'table': [
    ('ALTER TYPE witness_1 RENAME ATTRIBUTE witness_1 TO fresh','00000'),
    ('ALTER TYPE witness_1 RENAME ATTRIBUTE missing TO fresh','42703'),
    ('ALTER TABLE witness_1 RENAME TO fresh','00000'),
    ('ALTER FUNCTION witness_1() RENAME TO fresh','00000'),
    ('ALTER FUNCTION witness_1() OWNER TO local_recipient','00000'),
    ('ALTER EXTENSION plpgsql DROP FUNCTION witness_1()','55000'),
    ('ALTER SCHEMA witness_1 RENAME TO fresh','00000'),
    ('ALTER TEXT SEARCH DICTIONARY witness_1 RENAME TO fresh','00000'),
    ('ALTER TEXT SEARCH CONFIGURATION witness_1 RENAME TO fresh','00000'),
    ('ALTER COLLATION witness_1 SET SCHEMA missing','3F000'),
    ('COMMENT ON FUNCTION witness_1() IS $$updated$$','00000'),
    ('COMMENT ON TRANSFORM FOR INTEGER LANGUAGE sql IS NULL','42704'),
    ('COMMENT ON OPERATOR FAMILY missing.fresh USING btree IS NULL','3F000'),
    ('COMMENT ON OPERATOR FAMILY missing.fresh USING missing IS NULL','42704'),
    ('COMMENT ON COLUMN witness_1.missing IS NULL','42703'),
    ('COMMENT ON COLUMN witness_1.witness_1 IS $$new column$$','00000'),
    ('COMMENT ON LARGE OBJECT 1 IS $$new object$$','00000'),
    ('COMMENT ON LARGE OBJECT 4294967296 IS NULL','22003'),
    ('ALTER LARGE OBJECT 4294967296 OWNER TO missing','42704'),
    ('ALTER LARGE OBJECT 4294967296 OWNER TO SESSION_USER','22003'),
    ('ALTER FUNCTION witness_1(integer) OWNER TO CURRENT_ROLE','42883'),
    ('ALTER AGGREGATE witness_1(integer) OWNER TO CURRENT_ROLE','42883'),
    ('ALTER FUNCTION witness_1(missing) OWNER TO CURRENT_ROLE','42704'),
    ('ALTER FUNCTION missing.fresh(missing) OWNER TO CURRENT_USER','42704'),
    ('ALTER FUNCTION missing.fresh(integer) OWNER TO CURRENT_USER','3F000'),
    ('COMMENT ON TYPE missing IS NULL','42704'),
    ('COMMENT ON DOMAIN missing.missing IS NULL','3F000'),
    ('ALTER EXTENSION plpgsql ADD TYPE missing','42704'),
    ('ALTER OPERATOR CLASS missing.fresh USING heap OWNER TO CURRENT_ROLE','55000'),
    ('ALTER OPERATOR CLASS missing.fresh USING heap RENAME TO fresh','55000'),
    ('COMMENT ON OPERATOR CLASS missing.fresh USING heap IS NULL','55000'),
    ('ALTER OPERATOR CLASS missing.fresh USING heap SET SCHEMA witness_1','55000'),
    ('ALTER EXTENSION plpgsql ADD OPERATOR FAMILY missing.fresh USING heap','55000'),
 ],
 'domain': [
    ('ALTER DOMAIN witness_1 RENAME TO fresh','00000'),
    ('ALTER DOMAIN witness_1 RENAME CONSTRAINT witness_1 TO fresh','00000'),
    ('ALTER AGGREGATE witness_1(*) RENAME TO fresh','00000'),
    ('ALTER EXTENSION plpgsql ADD DOMAIN witness_1','00000'),
    ('COMMENT ON DOMAIN witness_1 IS $$positive$$','00000'),
 ],
}


def matching(pairs):
    return [(i+20000,s.replace('ALTER EXTENSION witness_1 ','ALTER EXTENSION plpgsql '),
             c.replace('ALTER EXTENSION "witness_1" ','ALTER EXTENSION "plpgsql" '))
            for i,s,c in pairs if s.startswith('ALTER EXTENSION ')]

# Without a supplied catalog, name lookup remains conditional. Only these
# errors precede it. The named role in 4476 has to be looked up first.
EARLY = {272:'42601',2999:'42601',**{i:'22P02' for i in
         [206,4473,4474,4477,4478,287,3049,3050,3052]}}
OUTPUT = {'objectOwners':'outputObjectOwners','renameState':'outputRenameCatalog',
          'schemaMoveState':'outputNamespaces','commentState':'outputCommentState'}
PROFILES = {'objectOwners':'object-owner','renameState':'rename','schemaMoveState':'catalog-schema-moves',
            'commentState':'object-comment','catalogObjects':'object-comment'}
DIAGNOSTICS = {'objectOwners':'object_owner.catalog','renameState':'rename.catalog',
               'schemaMoveState':'schema_move.catalog','commentState':'comment.catalog',
               'catalogObjects':'object_address.catalog'}


def compare(model,expected,case,checked=False):
    i,sql = case
    key = family(sql)
    code,rows = expected
    extension = key=='catalogObjects' and sql.startswith('ALTER EXTENSION')
    profile = 'extension' if extension else PROFILES[key]
    require(model['profile']=='sqlean-pg16-'+profile+'-v0.1' and
            model['assurance']==('executable' if checked else 'declarative'), (case,model['profile']))
    if code!='00000':
        require(model['status']==('rejected' if checked else 'invalid') and
                model['diagnostic']['code']=='postgresql.'+code and
                not any(k.startswith('output') for k in model),
                (case,code,model['status'],model.get('diagnostic')))
        return
    require(model['status']==('checked' if checked else 'valid') and model['outputColumns']==[] and
            model['evidence']==('checker-acceptance' if checked else 'declarative-derivation') and
            model['externalConditions'], (case,model['status'],model.get('diagnostic')))
    field = OUTPUT.get(key,'outputMembership' if extension else 'outputDescriptions')
    result = model[field]
    if key=='catalogObjects':
        order = lambda v: sorted(v,key=lambda x:json.dumps(x['address'],sort_keys=True))
        result,rows = order(result),order(rows)
        if extension:
            target = next(x for x in rows if x['address']==model['memberAddress'])
            require((target['extension'] is not None)==(' ADD ' in sql), case)
        else:
            desc = next((x for x in rows if x['address']==model['commentAddress']),None)
            require((desc is None)==(' IS NULL' in sql) and model['commentCatalog']=='pg_description',case)
    if key=='commentState':
        absent = sql.startswith('COMMENT ON DATABASE')
        require((model['commentAddress'] is None)==absent and
                model['warnings']==(['database does not exist'] if absent else []),case)
    require(result==rows,(case,field,'catalog successor differs from server'))


def checked_report(binary,path,text,contract):
    run = subprocess.run([binary,'--assurance','checked','--schema',path],
                         text=True,input=text,capture_output=True,timeout=30)
    status = contract['status']
    require(run.returncode=={'valid':0,'invalid':1,'unsupported':3}[status],(text,run.stdout[:300]))
    expected = {**contract,'assurance':'executable',
                'status':{'valid':'checked','invalid':'rejected'}.get(status,status)}
    if status=='valid':
        require(contract['typePrecision']=='exact',('contract precision',text))
        expected.update(evidence='checker-acceptance',typePrecision='family')
    answer = json.loads(run.stdout)
    require(answer==expected,('assurance disagreement',text,
            [k for k in set(answer)|set(expected) if answer.get(k)!=expected.get(k)]))
    return answer


# A relation rename with IF EXISTS can skip a missing relation. Members
# of a present relation still need an unoccupied destination.
MISSING_RELATION = {402,404,406,408,410,412,414,416,418,420,422,
                    4256,4266,4269,4270,4274,4278,4280,4283,4284}
DISTINCT_NAMES = {388,395,397}
ARRAY_DOMAIN = {*range(2194,2198),*range(3012,3016)}


def address_prerequisite(i, model):
    """Check the compact decision before comparing its registration obligations."""
    import check_address_transitions_cli as addresses
    import check_stock_addresses_cli as stock
    if i in stock.EXPECTED:
        return stock.restore(model, stock.EXPECTED[i])
    if i in stock.MEMBERS:
        return stock.restore(model, stock.MEMBERS[i])
    if i not in addresses.GENERATED:
        require('addressTransition' not in model, ('unexpected address transition', i))
        return model
    step = model['addressTransition']
    plan = model['staticContract']
    # The closed table list has no relation on which to define statistics.
    # The three label probes delete an absent label under the dummy provider.
    missing = i == 2991
    label = i in {3084,3085,3105}
    require(step['sqlstate'] == ('42704' if missing else None) and model['externalConditions']
            and model['status'] == ('invalid' if missing else 'valid')
            and model.get('diagnostic',{}).get('code') == ('postgresql.42704' if missing else None)
            and (step['before'] == step['after']) == (missing or label)
            and model.get('catalogUnchanged',False) == label, (i,model))
    if missing:
        require(step['address'] is None and plan['target']['catalog']=='pg_statistic_ext', (i,step))
    else:
        target = plan if label else plan['target']
        require(step['address']['catalog']==target['catalog'] and step['address']['oid']>0, (i,step))
    if label:
        require(step['inventory']['providers']==['dummy'] and step['before']==[] and plan['label'] is None,
                (i,step))
    return addresses.previous(model)


def prerequisite(i, model):
    import check_move_transitions_cli as moves
    import check_object_transitions_cli as transitions
    if i == 20177:
        # The matched extension exists, but the requested schema does not.
        earlier = moves.previous(model)
        require(model['status']=='invalid' and model['diagnostic']['code']=='postgresql.3F000' and
                model['controlAddress']==dict(rule='destination',catalog='pg_extension',oid=13662,sqlstate='3F000')
                and model['externalConditions'] and model['priorDiagnostic']==earlier['diagnostic'] and
                model['staticContract']['destination']=='witness_1' and model['evidence']=='none', (i,model))
        return earlier
    if i in {273, 3001, 3003, 3004}:
        from check_object_visibility_cli import restore
        return restore(model, '00000' if i in {273, 3004} else '42704')
    # The conditional transition and the original registration obligations
    # describe distinct contexts. Check both, including the refusals.
    if i in moves.GENERATED:
        return moves.generated(i, model)
    if i not in transitions.GENERATED:
        return address_prerequisite(i, model)
    error = '42704' if i in {215,4513,4514,4515} else '42501' if i in {4524,4530} else None
    step = model['objectTransition']
    require(step['kind']=='stable-object-address' and step['sqlstate']==error and
            model['externalConditions'] and model['status']==('invalid' if error else 'valid') and
            model.get('diagnostic',{}).get('code')==('postgresql.'+error if error else None) and
            (step['before'] == step['after'] if error else step['after'] is not None),
            (i,model))
    return transitions.previous(model)


def rename_requirements(binary,path,i,s,c,model):
    actual = model
    model = prerequisite(i, model)
    plan = model['staticContract']
    if i in MISSING_RELATION:
        targets.inspect(model,None,['witness_1'])
        require(plan['oldName']==plan['newName']=='witness_1' and 'outputRenameCatalog' not in model, (i,s,model))
        if i in {402,414,4270}:
            for text in (s,c):
                checked_report(binary,path,text,model)
        return
    distinct = i in DISTINCT_NAMES
    conflict = not distinct
    require(plan['kind']=='rename-prerequisites' and plan['stage']=='catalog-check' and
            plan['oldName']==('authorization' if distinct else 'witness_1') and
            plan['newName']=='witness_1' and not plan['ifRelationExists'] and
            plan['resolution']==('lookup' if distinct else 'catalog-independent-refutation') and
            plan['conditions'] and plan['obligations']==[{'field':'renameState','type':'RenameContract.State'}] and
            plan['status']==model['status']==('invalid' if conflict else 'unsupported') and
            model['diagnostic']['code']==('rename.collision' if conflict else 'rename.catalog') and
            model.get('refutation')==('rename-collision' if conflict else None) and
            model['evidence']=='none' and 'outputRenameCatalog' not in model, (i,s,model))
    if i in {124,382,388,394,419,434,4245,4295}:
        for text in (s,c):
            checked_report(binary,path,text,actual)


def forms(binary,path,rows,expected):
    sql = [q for _,q in rows]
    left = typed(binary,path,sql,{'tables':[]})
    pairs = [(i,s,a['canonical']) for (i,s),a in zip(rows,left,strict=True)]
    require(digest(pairs)==expected, ('unreviewed statements',digest(pairs)))
    right = typed(binary,path,[c for _,_,c in pairs],{'tables':[]})
    for (i,s,c),a,b in zip(pairs,left,right,strict=True):
        require(a['ast']==b['ast'] and a['canonical']==c==b['canonical'] and
                a['static']==b['static'],('canonical form',i))
        if i in EARLY:
            for q in (s,c):
                checked_report(binary,path,q,a['static'])
            compare(a['static'],(EARLY[i],None),(i,s))
        elif i<30000:
            model = a['static']
            if family(s)=='renameState':
                rename_requirements(binary,path,i,s,c,model)
                continue
            if i in targets.PAIRS[targets.COMMENT] or i in targets.PAIRS[targets.PARENT]:
                targets.inspect(model,targets.COMMENT if i in targets.PAIRS[targets.COMMENT] else targets.PARENT)
                continue
            if i==4476 or i%20000 in ARRAY_DOMAIN:
                code = 'object_owner.identifier' if i==4476 else 'object_address.array_domain'
                require(model['status']=='invalid' and model['diagnostic']['code']==code and
                        model['evidence']=='none' and not any(k.startswith('output') for k in model), (i,model))
                continue
            model = prerequisite(i, model)
            require(model['status']=='unsupported' and model['diagnostic']['code']==DIAGNOSTICS[family(s)],
                    ('bare',i,s,model['status'],model.get('diagnostic')))
    return pairs


CONTROL_HASH = {'table':'5b1ba8ae448e1dcf6f36f1cde577ad6a520a585388bff458625d0c1c7c50cfcd','domain':'002dc9166211b15c53f94e8e8bc2813d552d744bf84fc0d4ac2bdae7720ffd67'}


def reviewed(binary,path):
    probes_by_id = probes()+probes(True)
    def from_ids(ranges):
        ids = [i for a,b in ranges for i in range(a,b+1)]
        require(all(probes_by_id[i]['mode']=='default' for i in ids),ids)
        return [(i,probes_by_id[i]['sql']) for i in ids]
    pairs = forms(binary,path,from_ids(RANGES),REVIEWED)
    adjacent = forms(binary,path,from_ids(ADJACENT),EXTRA)
    same = matching(pairs)
    ext = forms(binary,path,[(i,q) for i,q,_ in same],MATCHING)
    require(len(pairs)==332 and len(adjacent)==39 and len(ext)==64 and same==ext and
            len({r[0] for r in pairs+adjacent+ext})==435,'repeated production ID')
    controls = {key:forms(binary,path,[(30000+j,s) for j,(s,_) in enumerate(vals)],CONTROL_HASH[key])
                for key,vals in CONTROLS.items()}
    return pairs+adjacent+ext,controls


def replay(binary,path,contexts,pairs,actual):
    # The two tiers read exactly the same snapshot bytes. Both forms
    # are checked independently against the same native post-state.
    for key,state in contexts.items():
        cases = [row for row in pairs if family(row[1])==key]
        left = typed(binary,path,[s for _,s,_ in cases],state)
        right = typed(binary,path,[c for _,_,c in cases],state)
        def check_one(entry):
            (i,s,c),a,b = entry
            require(a['ast']==b['ast'] and a['canonical']==c==b['canonical'] and
                    a['static']==b['static'],('rendering',i))
            compare(a['static'],actual[i],(i,s))
            for q in (s,c):
                checked = checked_report(binary,path,q,a['static'])
                compare(checked,actual[i],(i,q),True)
        with ThreadPoolExecutor(max_workers=2) as workers:
            list(workers.map(check_one,zip(cases,left,right,strict=True)))
        require(path.read_bytes()==json.dumps(state).encode(),('snapshot bytes changed',key))


def guarded(contexts):
    for i,key,edit in [
        (201,'objectOwners',lambda s:s.pop('closedNames')),
        (4476,'objectOwners',lambda s:s.update(closedNames=[])),
        (200,'objectOwners',lambda s:s.update(closedNames=[])),
        (4482,'objectOwners',lambda s:s.update(closedNames=[['pg_namespace','witness_1']])),
        (402,'renameState',lambda s:s['owners'].update(closedNames=[])),
        (382,'renameState',lambda s:s['owners'].update(closedNames=[])),
        (288,'catalogObjects',lambda s:s.pop('closedCasts')),
        (285,'catalogObjects',lambda s:s['inventory']['owners'].update(closedNames=[])),
        (153,'catalogObjects',lambda s:s.update(closedNames=[])),
        (22199,'catalogObjects',lambda s:s.update(membership=[])),
        (20163,'catalogObjects',lambda s:s['inventory']['owners'].pop('closedNames')),
        (29,'schemaMoveState',lambda s:s.update(locations=[],dependencies=[])),
        (52,'commentState',lambda s:s.update(closedNames=[])),
    ]:
        snapshot = deepcopy(contexts[key])
        edit(snapshot[key])
        yield i,snapshot


def guards(binary,path,contexts,texts):
    for i,ctx in guarded(contexts):
        for q,rec in zip(texts[i],typed(binary,path,texts[i],ctx),strict=True):
            model = rec['static']
            checked_report(binary,path,q,model)
            require(model['status']=='unsupported' and not any(k.startswith('output') for k in model),
                    ('incomplete metadata',i,model.get('diagnostic')))
    # Duplicate evidence cannot silently override an inline comment state.
    ctx = contexts['commentState']
    path.write_text(json.dumps(ctx))
    other = path.with_name('comment.json')
    other.write_text(json.dumps({**ctx['commentState'],'comments':[]}))
    run = subprocess.run([binary,'--assurance','contract','--schema',path,'--comment-state',other],
                         text=True,capture_output=True,input=texts[52][0],timeout=30)
    require(run.returncode==1 and json.loads(run.stdout)['diagnostic']['code']=='comment.catalog',
            ('conflicting comment states',run.returncode))


def sequence(binary,path,db,queries,contexts,texts):
    # Preserve the address through membership addition, duplicate
    # rejection and removal. A shared snapshot must not see the addition.
    initial = contexts['catalogObjects']
    for idx in [0,1]:
        sql = [texts[i][idx] for i in [22199,22199,30005]]
        added, = typed(binary,path,[sql[0]],initial)
        after = deepcopy(initial)
        after['catalogObjects']['membership'] = added['static']['outputMembership']
        with db.transaction(force_rollback=True):
            db.execute(sql[0])
            actual = [('00000',read(db,queries[2]))]+[observe(db,queries,q) for q in sql[1:]]
        require([r[0] for r in actual]==['00000','55000','00000'],'member handoff')
        require(actual[2][1]==initial['catalogObjects']['membership'],'native membership round trip')
        records = typed(binary,path,sql,{'statementContexts':[initial,after,after]})
        for q,row,obs,ctx in zip(sql,records,actual,[initial,after,after],strict=True):
            compare(row['static'],obs,('member handoff',q))
            path.write_text(json.dumps(ctx))
            checked_report(binary,path,q,row['static'])
        shared = typed(binary,path,sql,initial)
        for q,row,obs in zip(sql,shared,[actual[0],actual[0],('55000',None)],strict=True):
            compare(row['static'],obs,('shared member state',q))


def routine_destinations(db,binary,path,pairs):
    # The three distinct-name witnesses can succeed with the corresponding
    # pg_proc identity. Check collision with exactly the same signature too.
    for definition,ids in [('FUNCTION', {388,397}), ('PROCEDURE', {395,397})]:
        result = ' RETURNS int' if definition=='FUNCTION' else ''
        for collision in (False, True):
            with db.transaction(force_rollback=True):
                for name in ['authorization']+(['witness_1'] if collision else []):
                    db.execute(f'CREATE {definition} public."{name}"(){result} LANGUAGE SQL AS $$SELECT 42$$')
                contexts,queries = snapshot(db)
                actual = {}
                selected = [row for row in pairs if row[0] in ids]
                require(len(selected)==2, selected)
                for i,s,c in selected:
                    actual[i] = observe(db,queries,s)
                    require(actual[i]==observe(db,queries,c) and
                            actual[i][0]==('42723' if collision else '00000'), (i,definition,actual[i][0]))
                replay(binary,path,{'renameState':contexts['renameState']},selected,actual)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    counts = {}
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/'schema.json'
        pairs,controls = reviewed(args.binary,path)
        with local_cluster(args.local_bin) as db:
            routine_destinations(db,args.binary,path,pairs)
            for label,setup in SETUPS.items():
                with db.transaction(force_rollback=True):
                    if setup:
                        db.execute(setup)
                    contexts,queries = snapshot(db)
                    actual = {}
                    all_cases = pairs+controls.get(label,[])
                    for i,s,c in all_cases:
                        actual[i] = observe(db,queries,s)
                        require(actual[i]==observe(db,queries,c),('native rendering',label,i))
                        if i<30000 and family(s)=='renameState' and i not in DISTINCT_NAMES:
                            require((actual[i][0]=='00000')==(i in MISSING_RELATION and label!='table'),
                                    ('rename eligibility',label,i,s,actual[i][0]))
                        if i>=30000:
                            require(actual[i][0]==CONTROLS[label][i-30000][1],
                                    ('control',s,actual[i][0]))
                    require(digest(sorted((i,actual[i][0]) for i,_,_ in pairs))==STATES[label],
                            ('native first errors',label))
                    counts[label] = dict(sorted(Counter(x[0] for x in actual.values()).items()))
                    replay(args.binary,path,contexts,all_cases,actual)
                    if label=='table':
                        texts = {i:(s,c) for i,s,c in all_cases}
                        guards(args.binary,path,contexts,texts)
                        sequence(args.binary,path,db,queries,contexts,texts)
    print('PASS: 371 address, owner, rename, schema and description production pairs, '
          '64 matching extension forms and 38 controls on PostgreSQL 16.15, '
          'both spellings and both assurance tiers, rollback and explicit snapshot handoff.',counts)


if __name__=='__main__':
    main()
