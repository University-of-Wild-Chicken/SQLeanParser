#!/usr/bin/env python3
"""Check compact prerequisites against PostgreSQL 16.15 object registrations."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_address_production_pairs_cli as address
from check_address_production_pairs_cli import checked_report, digest, read
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_extensions_cli import private_binaries
from check_initial_database_transitions_cli import local_cluster
from check_initial_standalone_ddl_cli import previous as before_ddl
from check_ownership_cli import OBSERVE
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes


EXT = {22,61,73,152,293,*range(2131,2134),*range(2148,2155),2156,*range(2158,2161),
       *range(2166,2170),2171,2179,2953}
MOVES = {29,*range(174,178),180,181,*range(186,191),199,*range(4314,4317),4320,4321,
         *range(4330,4335),4343}
OWNED = {96,119,*range(2863,2870)}
REVIEWED = 'f86e7ccb601796e396ce66ebdc17efda1766c1120c7d1081a16102b433b52406'


CONTROLS = [
    'CREATE EXTENSION IF NOT EXISTS witness_1 CASCADE CASCADE',
    'CREATE EXTENSION witness_1 SCHEMA public SCHEMA witness_1',
    "CREATE EXTENSION witness_1 VERSION 'value_1' VERSION 'value_1'",
    'CREATE EXTENSION IF NOT EXISTS witness_1 VERSION witness_1 VERSION witness_1',
]
CONTROL_HASH = 'beb61061ee73df4af2b64af84d50f72af4a6d59c358da5f7783b550e53b24d6a'
GUARDED_OPTIONS = (30000,30003)
NATIVE = {
    'own_local': '831ee405182f30bf4e9224ea45a2fd8587a249263c537ff82a4cdf17034c2bbc',
    'sqlean_test': 'e3be00a5ebd35675160ba96982fdb1d1474ab8e880d7dbd31922d6c8f299a89a',
    'own-session': '1781b852cd5edbcf40b9fc9d287207b398dec481145f8c736c7179300502a22f',
    'move-absent': 'd873179bc6f801a998ce3eec7ab26745b350ad65d778aa3d31656261afea1d70',
    'move-table': '222aa13056441c931516720a72f1fe0f5be9884430221d2c30cea9ef686fffc5',
    'move-domain': 'c277e17a8ef9d9234d03f40a2a487f724b0bfd03620bf80bc4609e1aec287bec',
    'move-qualified': 'c241bb1e74f83e320d1ef1b994c6a698acf3714354d9feae4b12fe73dccaf0bb',
    'no-package': 'ac7df5cec0023f6a6306e7b2986cf2c60b6054ab009bd925215ecf7ce3804e55',
    'fresh': 'def45cdc7f337425b5248c66be6bec26b0302c44e4f42cf870a0e10f047c145a',
    'installed': '3ebe88153d45d5ff25e8d252b64ec55c07172554e65e668a57ad40cb7e5076c8',
    'member': 'e694e2f18ebd7852a6af0c58b73598bd741e535c0b4ee994e27cfb42e074ab14',
    'member-2167': '4a255d426204fbe37fcfa7437dd602a593856d26d6432c67e6de4cfca3a670d5',
    'member-2168': 'aef6dc1af08c9d44ba92188807a84bab65965b72b29b74ff9ba9811fc345264a',
    'member-2169': 'ac7d6a618c028b4e665d3235fe7f8de9a3bbfa2ba15b32475006eb5138eb56fb',
    'member-2171': '08cbdc47a83e836ea330cb3f9d703bd1151e0993bbcf0a349aacfc406703f2f3',
    'move-public': '8c8bd42d8008a4a0504ad130af1ecb11af5ae7e328ab3440af51138f6fa9c33b',
    'move-witness_1': '2b74a38ad78413339040b6c4e07dbf513174aef24500103f6fd2ce491a6db89c',
}


def owner_snapshot(db,actor):
    data = read(db,OBSERVE)
    roles = read(db,"SELECT array_agg(rolname::text ORDER BY rolname) FROM pg_roles")
    auth = db.execute("""SELECT rolsuper,ARRAY(SELECT rolname::text FROM pg_roles
        WHERE pg_has_role(%s,oid,'USAGE') ORDER BY rolname) FROM pg_roles WHERE rolname=%s""",
        (actor,actor)).fetchone()
    database,session = db.execute("SELECT current_database(),session_user").fetchone()
    require(database=='postgres' and session in ('sqlean_test','own_local'),'unexpected ownership session')
    return dict(**data,database=database,roles=roles,currentUser=actor,sessionUser=session,
                superuser=auth[0],inherited=auth[1],pinned=[n for n in roles if n.startswith('pg_') or n=='sqlean_test'],
                clearRoles=['own_local','witness_1'])


def owned(db,rows):
    with db.transaction(force_rollback=True):
        db.execute("""CREATE ROLE own_local; CREATE ROLE witness_1;
            GRANT witness_1 TO own_local; CREATE SCHEMA fixed; CREATE TABLE fixed.lone(i int);
            ALTER TABLE fixed.lone OWNER TO own_local""")
        require(read(db,"SELECT oid FROM pg_roles WHERE rolname=current_user")==10,'unpinned bootstrap actor')
        for actor in ('own_local','sqlean_test'):
            ctx = owner_snapshot(db,actor)
            def probe(sql):
                db.execute('SET LOCAL ROLE '+actor)
                db.execute(sql)
                db.execute('RESET ROLE')
                return owner_snapshot(db,actor)
            answers = observed(db,rows,probe)
            require(owner_snapshot(db,actor)==ctx,'ownership rollback')
            yield actor,dict(tables=[],ownershipState=ctx),rows,answers
        # Separate session identity binds SESSION_USER to the authorized actor.
        db.execute('SET LOCAL SESSION AUTHORIZATION own_local')
        ctx = owner_snapshot(db,'own_local')
        selected = [r for r in rows if r[0]==2869]
        def same_session(sql):
            db.execute(sql)
            return owner_snapshot(db,'own_local')
        yield 'own-session',dict(tables=[],ownershipState=ctx),selected,observed(db,selected,same_session)


def moves(db,rows):
    same = """
        CREATE SCHEMA witness_1;
        CREATE DOMAIN witness_1.witness_1 AS integer;
        CREATE COLLATION witness_1.witness_1 FROM "C";
        CREATE TEXT SEARCH DICTIONARY witness_1.witness_1 (TEMPLATE=pg_catalog.simple);
        CREATE TEXT SEARCH CONFIGURATION witness_1.witness_1 (COPY=pg_catalog.simple);
        CREATE TABLE fresh(i int,j int);
        CREATE STATISTICS witness_1.witness_1 ON i,j FROM fresh;
        CREATE STATISTICS public.witness_1 ON i,j FROM fresh
    """
    for label,setup in {**address.SETUPS,'qualified':same}.items():
        with db.transaction(force_rollback=True):
            if setup:
                db.execute(setup)
            if label=='domain':
                db.execute('CREATE SCHEMA witness_1')
            contexts,queries = address.snapshot(db)
            answers = {}
            for i,q,c in rows:
                answers[i] = address.observe(db,queries,q)
                require(answers[i]==address.observe(db,queries,c),('native move rendering',i))
            yield 'move-'+label,contexts['schemaMoveState'],rows,answers


def observed(db,rows,probe):
    import psycopg
    def run(sql):
        try:
            with db.transaction(force_rollback=True):
                return '00000',probe(sql)
        except psycopg.Error as exc:
            return exc.sqlstate,None
    answers = {}
    for i,q,c in rows:
        answers[i] = run(q)
        other = run(c)
        require(answers[i]==other,('native rendering',i,q,c,answers[i][0],other[0]))
    return answers


def private_package(bins,work):
    # The distribution mirror only writes new package names into its own SHAREDIR.
    share = bins.resolve().parents[3]/'share/postgresql/16/extension'
    require(not list(share.glob('sqlean_*')) and not list(share.glob('witness_1*')),'shadow package')
    local,_ = private_binaries(bins,work)
    dest = local.parents[3]/'share/postgresql/16/extension'
    require(dest.resolve().is_relative_to(work.resolve()) and not dest.is_symlink(),'private extension directory')
    return local,dest


def install_package(dest):
    versions,scripts = [],[]
    with (dest/'witness_1.control').open('x') as f:
        f.write("default_version='witness_1'\nrelocatable=true\nsuperuser=false\n")
    for old,new in [(None,'witness_1'),(None,'value_1'),('witness_1','value_1')]:
        name = 'witness_1--'+((old+'--') if old else '')+new+'.sql'
        with (dest/name).open('x') as f:
            f.write(' \n')
        scripts.append(dict(fromVersion=old,toVersion=new,source=(dest/name).read_text()))
        if not old:
            versions.append(dict(version=new,namespaceName=None,relocatable=True,superuser=False,
                                 trusted=False,requires=[],comment=None))
    return dict(name='witness_1',defaultVersion='witness_1',versions=versions,scripts=scripts)


def extension_snapshot(db,package):
    names = ['witness_1']
    installed = read(db,"""SELECT json_agg(json_build_object('name',extname,'owner',pg_get_userbyid(extowner),
        'schema',extnamespace::regnamespace::text,'version',extversion,'relocatable',extrelocatable,
        'requires',ARRAY(SELECT t.extname FROM pg_depend d JOIN pg_extension t ON t.oid=d.refobjid
          WHERE d.classid='pg_extension'::regclass AND d.objid=e.oid AND d.refclassid='pg_extension'::regclass
            AND d.deptype='n'),'comment',obj_description(oid,'pg_extension'),'config','[]'::json)
        ORDER BY extname) FROM pg_extension e""")
    require(read(db,"SELECT bool_and(extconfig IS NULL AND extcondition IS NULL) FROM pg_extension"),
            'unexpected extension configuration')
    inventory = address.comments(db)
    objects = []
    for obj in inventory['objects']:
        ext = db.execute("""SELECT extname FROM pg_depend d JOIN pg_extension t ON t.oid=d.refobjid
            WHERE d.classid=%s::regclass AND d.objid=%s AND d.refclassid='pg_extension'::regclass
            AND deptype='e'""",(obj['catalog'],obj['oid'])).fetchall()
        require(len(ext)<=1 and not db.execute("SELECT FROM pg_init_privs WHERE classoid=%s::regclass AND objoid=%s",
                (obj['catalog'],obj['oid'])).fetchall(),'unexpected initial privileges')
        objects.append(dict(object=obj,extension=ext[0][0] if ext else None,acl=[],initialAcl=[]))
    require(read(db,"""SELECT NOT EXISTS(SELECT FROM pg_class WHERE relname='witness_1' AND relacl IS NOT NULL)
        AND NOT EXISTS(SELECT FROM pg_namespace WHERE nspname='witness_1' AND nspacl IS NOT NULL)
        AND NOT EXISTS(SELECT FROM pg_attribute a JOIN pg_class c ON a.attrelid=c.oid
            WHERE c.relname='witness_1' AND attacl IS NOT NULL)"""),'unexpected ACL')
    schemas = read(db,"SELECT array_agg(nspname ORDER BY nspname) FROM pg_namespace")
    require(read(db,"SELECT current_schema()='public' AND current_user='sqlean_test' AND current_setting('is_superuser')='on'"),
            'unexpected extension actor')
    return dict(database='postgres',actor='sqlean_test',superuser=True,databaseCreate=True,ownedRoles=[],
                schemas=schemas,creationSchema='public',usableSchemas=inventory['usableSchemas'],
                searchPath=inventory['searchPath'],closedPackages=names,packages=[package] if package else [],installed=installed,
                closedObjects=names,objects=objects)


def absent_package(db,rows):
    def probe(sql):
        db.execute(sql)
        return extension_snapshot(db,None)

    require(not db.execute("SELECT FROM pg_available_extensions WHERE name='witness_1'").fetchall(),'package present')
    selected = [r for r in rows if r[0] in (293,2131,2150,2151) or r[0]>=30000]
    ctx = extension_snapshot(db,None)
    answers = observed(db,selected,probe)
    require({i:v for i,v in answers.items() if i>=30000}==dict.fromkeys(range(30000,30004),('42601',None))
            and ctx['packages']==[] and ctx['closedPackages']==['witness_1'] and extension_snapshot(db,None)==ctx,
            ('absent package option precedence',answers))
    yield 'no-package',dict(tables=[],extensionState=ctx),selected,answers


def extensions(db,rows,package):
    def probe(sql):
        db.execute(sql)
        return extension_snapshot(db,package)

    require(read(db,"SELECT default_version FROM pg_available_extensions WHERE name='witness_1'")=='witness_1',
            'private package missing')
    with db.transaction(force_rollback=True):
        db.execute('CREATE SCHEMA witness_1; CREATE TABLE public.witness_1(i int); CREATE TABLE witness_1.witness_1(i int)')
        for label,setup in [('fresh',''),('installed','CREATE EXTENSION witness_1'),
                            ('member','ALTER EXTENSION witness_1 ADD TABLE public.witness_1')]:
            if setup:
                db.execute(setup)
            ctx = extension_snapshot(db,package)
            answers = observed(db,rows,probe)
            require(extension_snapshot(db,package)==ctx,'extension rollback')
            yield label,dict(tables=[],extensionState=ctx),rows,answers
    for i,ddl in [(2167,'CREATE SEQUENCE witness_1'),
                  (2168,'CREATE VIEW witness_1 AS SELECT 1 AS k'),
                  (2169,'CREATE MATERIALIZED VIEW witness_1 AS SELECT 1 AS k WITH NO DATA'),
                  (2171,'CREATE FOREIGN DATA WRAPPER inert NO HANDLER; CREATE SERVER empty FOREIGN DATA WRAPPER inert; '
                        'CREATE FOREIGN TABLE witness_1(k int) SERVER empty')]:
        with db.transaction(force_rollback=True):
            db.execute('CREATE EXTENSION witness_1')
            db.execute(ddl)
            selected = [r for r in rows if r[0]==i]
            ctx = extension_snapshot(db,package)
            answers = observed(db,selected,probe)
            require(extension_snapshot(db,package)==ctx and answers[i][0]=='00000',('member kind',i))
            yield 'member-'+str(i),dict(tables=[],extensionState=ctx),selected,answers


def extra_moves(db,rows):
    # These fixtures use only built-in text search, btree and encoding routines.
    for schema,ids in [('public',{175,177,180,181,186,187,189}),('witness_1',{4315,4320,4321,4331,4333})]:
        selected = [r for r in rows if r[0] in ids]
        with db.transaction(force_rollback=True):
            db.execute(f"""CREATE SCHEMA witness_1;
                CREATE ACCESS METHOD witness_1 TYPE INDEX HANDLER pg_catalog.bthandler;
                CREATE OPERATOR CLASS {schema}.witness_1 FOR TYPE int USING witness_1 AS OPERATOR 1 <;
                CREATE TEXT SEARCH PARSER {schema}.witness_1 (START=pg_catalog.prsd_start,
                  GETTOKEN=pg_catalog.prsd_nexttoken, END=pg_catalog.prsd_end, LEXTYPES=pg_catalog.prsd_lextype);
                CREATE TEXT SEARCH TEMPLATE {schema}.witness_1
                  (INIT=pg_catalog.dsimple_init, LEXIZE=pg_catalog.dsimple_lexize);
                CREATE TABLE fresh(i int,j int);
                CREATE STATISTICS {schema}.witness_1 ON i,j FROM fresh""")
            contexts,queries = address.snapshot(db)
            ctx = contexts['schemaMoveState']
            state = ctx['schemaMoveState']
            inventory = state['catalog']['inventory']
            db.execute(f"""CREATE CONVERSION {schema}.witness_1 FOR 'LATIN1' TO 'UTF8'
                        FROM pg_catalog.iso8859_1_to_utf8""")
            db.execute('CREATE EXTENSION witness_1 SCHEMA public')
            require(read(db,"SELECT NOT condefault FROM pg_conversion WHERE conname='witness_1'"),
                    'unexpected default conversion')
            extra = [r for r in read(db,address.OBJECTS) if r['catalog'] in {'pg_conversion','pg_extension'}
                     and r['name']=='witness_1']
            require(len(extra)==2,'extra move objects')
            objects = inventory['owners']['objects']
            objects.extend(extra)
            extension = read(db,"""SELECT json_build_object('oid',oid::bigint,'relocatable',extrelocatable,
                'members','[]'::json,'noRelocate','[]'::json) FROM pg_extension e WHERE extname='witness_1'
                AND NOT EXISTS(SELECT FROM pg_depend d WHERE d.refclassid='pg_extension'::regclass
                  AND d.refobjid=e.oid)""")
            require(extension and extension['relocatable'],'unexpected extension dependencies')
            state['extensions'].append(extension)
            locations = address.location_sql(objects,inventory['members'])
            state.update(read(db,locations))
            queries = (*queries[:3],locations)
            answers = {}
            for i,q,c in selected:
                answers[i] = address.observe(db,queries,q)
                require(answers[i]==address.observe(db,queries,c),('registered move',i))
            yield 'move-'+schema,ctx,selected,answers


def fixtures(bins,rows,work):
    def pick(ids):
        return [r for r in rows if r[0] in ids]
    require(len(rows)==63 and digest(rows[:59])==REVIEWED and
            digest([(q,c) for i,q,c in rows[59:]])==CONTROL_HASH,'unreviewed utility pairs')
    with local_cluster(bins) as db:
        yield from owned(db,pick(OWNED))
        yield from moves(db,pick(MOVES))
    local,dest = private_package(bins,work)
    with local_cluster(local) as db:
        yield from absent_package(db,pick(EXT)+rows[59:])
        package = install_package(dest)
        yield from extensions(db,pick(EXT)+rows[59:],package)
        yield from extra_moves(db,pick(MOVES))


def role(spec):
    if isinstance(spec,dict):
        return dict(kind='named',name=spec['named']['name'])
    kinds = {'currentRole':'current-role','currentUser':'current-user','sessionUser':'session-user'}
    return dict(kind=kinds[spec]) if spec else None


def move_identity(target):
    if 'typePath' in target:
        return dict(catalog='pg_type',**target['typePath'])
    form,detail = next(iter(target['catalog']['target'].items()))
    if form=='named':
        catalogs = {'collation':'pg_collation','conversion':'pg_conversion','statistics':'pg_statistic_ext',
                    'tsParser':'pg_ts_parser','tsTemplate':'pg_ts_template','tsDictionary':'pg_ts_dict',
                    'tsConfig':'pg_ts_config','extension':'pg_extension'}
        return dict(catalog=catalogs[detail['kind']],path=detail['path'])
    if form=='routine':
        return dict(catalog='pg_proc',path=detail['path'],routineKind=detail['kind'].upper(),arity=len(detail['direct']))
    ref = detail['ref']
    return dict(catalog='pg_opclass' if detail['isClass'] else 'pg_opfamily',
                path=[x for x in (ref['schema'],ref['name']) if x],method=detail['method'])


def profile(i):
    name = 'extension' if i in EXT or i>=30000 else 'catalog-schema-moves' if i in MOVES else 'bulk-ownership'
    return 'sqlean-pg16-'+name+'-v0.1'


def prerequisite(i,doc):
    if i in EXT or i>=30000:
        cmd = doc['ast']['extensionDDL']['command']
        edit,detail = next(iter(cmd['edit'].items()))
        os = detail.get('options',[])
        vs = [o['version']['value'] for o in os if isinstance(o,dict) and 'version' in o]
        schemas = [o['schema']['name'] for o in os if isinstance(o,dict) and 'schema' in o]
        target = None
        if edit=='member':
            edit = 'add' if detail['add'] else 'drop'
            r = detail['target']
            target = dict(path=[x for x in (r['database'],r['schema'],r['name']) if x],
                          kind={'materializedView':'MATERIALIZED VIEW','foreignTable':'FOREIGN TABLE'}.get(
                              detail['kind'],detail['kind'].upper()))
        expected = dict(name=cmd['name'],operation=edit,target=target,guarded=detail.get('ifNotExists',False),
                        cascadeCount=os.count('cascade'),versions=detail.get('versions',vs),schemas=schemas)
        kind,field,contract,code = 'extension','extensionState','ExtensionContract','extension.catalog'
    elif i in OWNED:
        cmd = doc['ast']['ownedCommand']['command']
        edit,detail = next(iter(cmd['edit'].items()))
        expected = dict(sources=[role(s) for s in cmd['sources']],operation=edit,
                        recipient=role(detail.get('recipient')),cascade=detail.get('cascade',False))
        kind,field,contract,code = 'bulk-ownership','ownershipState','OwnershipContract','ownership.state'
    else:
        cmd = doc['ast']['schemaMove']['cmd']
        expected = dict(destination=cmd['destination'],target=move_identity(cmd['target']))
        kind,field,contract,code = 'schema-move','schemaMoveState','SchemaMoveContract','schema_move.catalog'
    failed = i in {2152,2159,30001,30002}
    status = 'invalid' if failed else 'unsupported'
    expected.update(kind=kind+'-prerequisites',stage='catalog-check',status=status,
                    resolution='declaration-refutation' if failed else 'registration',
                    obligations=[dict(field=field,type=contract+'.State')])
    row = doc['static']
    plan = dict(row['staticContract'])
    require(plan.pop('conditions') and plan==expected and row['profile']==profile(i) and
            row['status']==status and row['diagnostic']['code']==('extension.option_conflict' if failed else code)
            and row['evidence']=='none' and row.get('refutation')==('extension-declaration' if failed else None)
            and not any(k.startswith('output') for k in row),('prerequisites',i,row,expected))


def earlier(i, item):
    if i in OWNED:
        from check_privilege_lookup_cli import generated
        return dict(item, static=generated(i, item["static"]))
    if i in MOVES:
        from check_move_transitions_cli import generated
        return dict(item, static=generated(i, item["static"]))
    if i not in EXT or i in (2152, 2159):
        return item
    from check_package_file_actions_cli import previous
    row = item["static"]
    request = row["staticContract"]
    state = "0A000" if request["operation"] == "create" else "42704"
    require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql." + state and
            row["packageAction"] == dict(kind="extension-version-path", name="witness_1",
                                        controlAvailable=False, before=[], after=[], paths=[]), (i, row))
    return dict(item, static=previous(row))


def pairs(binary,path):
    data = probes()
    ids = sorted(EXT|OWNED|MOVES)
    require(len(ids)==59 and all(data[i]['mode']=='default' for i in ids),'production set changed')
    sources = [data[i]['sql'] for i in ids]+CONTROLS
    ids.extend(range(30000,30000+len(CONTROLS)))
    left = typed(binary,path,sources,dict(tables=[]))
    rows = [(i,q,row['canonical']) for i,q,row in zip(ids,sources,left,strict=True)]
    require(digest(rows[:59])==REVIEWED and digest([(q,c) for i,q,c in rows[59:]])==CONTROL_HASH,
            ('unreviewed targets',digest(rows[:59]),rows[59:]))
    # IF NOT EXISTS skips duplicate option checks only when already installed.
    # The fresh decision must agree with the uninstalled fixture. Preserve
    # the lookup obligation for unrelated user tables and installed packages.
    prior = [earlier(i, a) for i, a in zip(ids, left, strict=True)]
    guarded = [j for j, a in enumerate(left) if 'standaloneDDL' in a['static']]
    require(tuple(ids[j] for j in guarded)==GUARDED_OPTIONS, 'unexpected conditional extension decisions')
    fresh = typed(binary,path,[sources[j] for j in guarded],None)
    for j, initial in zip(guarded, fresh, strict=True):
        row = left[j]['static']
        require(row['standaloneDDL']==dict(rule='administration',sqlstate='42601') and
                row['status']=='invalid' and row['diagnostic']['code']=='postgresql.42601',
                ('duplicate extension options',ids[j],row))
        prior[j] = dict(left[j], static=before_ddl(row, initial['static'], sources[j]))
    for ctx in [dict(tables=[],rawModeVariables=[]),dict(tables=[dict(name='witness_1',columns=[dict(name='k',type='int')])])]:
        other = typed(binary,path,sources,ctx)
        expected = prior if ctx["tables"] else left
        require([r['static'] for r in expected]==[r['static'] for r in other],'table-only context changed')
    for ctx in [None,dict(tables=[],currentDatabase='postgres'),dict(tables=[],extra=True),
                dict(tables=[],rawModeVariables=['variable'])]:
        tests = typed(binary,path,[data[i]['sql'] for i in [29,96,2152,2159]],ctx)
        for test in tests:
            require(test['static'].get('staticContract',{}).get('kind') not in {
                'schema-move-prerequisites','bulk-ownership-prerequisites','extension-prerequisites'},
                ('unexpected projection',test['canonical']))
    right = typed(binary,path,[c for i,q,c in rows],dict(tables=[]))
    for (i,q,c),a,b,old in zip(rows,left,right,prior,strict=True):
        require(a['canonical']==c==b['canonical'] and a['ast']==b['ast'] and a['static']==b['static'],
                ('bare rendering',i))
        prerequisite(i,old)
        for text in (q,c):
            checked_report(binary,path,text,a['static'])
    return rows


def compare(i,row,ctx,answer):
    require(row['profile']==profile(i) and 'staticContract' not in row,('explicit inventory',i,row.get('diagnostic')))
    code,after = answer
    if code!='00000':
        if i in EXT or i>=30000:
            names = {'0A000':'unavailable','42704':'missing','42710':'exists','42601':'options','42809':'member','55000':'member'}
            reason = 'extension.'+names[code]
            if code=='42601':
                require(after is None and row==dict(assurance='declarative',status='invalid',evidence='none',
                        profile=profile(i),diagnostic=dict(code=reason,message='Conflicting extension options')),
                        ('duplicate extension options',i,row))
        else:
            reason = 'postgresql.'+code
        require(row['status']=='invalid' and row['diagnostic']['code']==reason and
                not any(k.startswith('output') for k in row),('native refusal',i,code,row))
        return
    field,out = (('extensionState','outputExtensionState') if i in EXT or i>=30000 else ('ownershipState','outputOwnershipState'))
    require(row['status']=='valid' and row['evidence']=='declarative-derivation' and row['outputColumns']==[] and
            row.get('catalogUnchanged',False)==(ctx[field]==after),('successful transition',i,row.get('diagnostic')))
    require(row[out]==after,('successor',i,[k for k in after if after[k]!=row[out].get(k)]))


def replay(binary,path,ctx,rows,answers):
    if 'schemaMoveState' in ctx:
        address.replay(binary,path,{'schemaMoveState':ctx},rows,answers)
        return
    left = typed(binary,path,[q for i,q,c in rows],ctx)
    right = typed(binary,path,[c for i,q,c in rows],ctx)
    for (i,q,c),a,b in zip(rows,left,right,strict=True):
        require(a['canonical']==c==b['canonical'] and a['ast']==b['ast'] and a['static']==b['static'],
                ('registered rendering',i))
        compare(i,a['static'],ctx,answers[i])
        for text in (q,c):
            checked_report(binary,path,text,a['static'])


def incomplete(binary,path,label,ctx,rows,answers):
    # Explicit but incomplete inventories retain their own diagnostic.
    partial = deepcopy(ctx)
    if label=='fresh':
        partial['extensionState'].update(packages=[],closedPackages=[])
        # Without a package inventory, a single CASCADE still needs
        # package lookup. Duplicate options fail before that lookup.
        target,code = 2149,'extension.catalog'
        duplicates = [r for r in rows if r[0]==2152 or r[0]>=30000]
        require(len(duplicates)==5 and all(answers[i]==('42601',None) for i,_,_ in duplicates),
                'incomplete extension option controls changed')
        replay(binary,path,partial,duplicates,answers)
    elif label=='own_local':
        partial['ownershipState'].update(clearRoles=[])
        target,code = 96,'ownership.dependencies'
    elif label=='move-table':
        partial['schemaMoveState'].update(locations=[],dependencies=[])
        target,code = 29,'schema_move.catalog'
    else:
        return
    texts = next([q,c] for i,q,c in rows if i==target)
    for sql,doc in zip(texts,typed(binary,path,texts,partial),strict=True):
        row = doc['static']
        require(row['status']=='unsupported' and row['diagnostic']['code']==code and
                'staticContract' not in row and not any(k.startswith('output') for k in row),
                ('partial registration',target,row))
        checked_report(binary,path,sql,row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    counts = {}
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/'schema.json'
        rows = pairs(args.binary,path)
        outcomes = {i:set() for i,q,c in rows}
        for label,ctx,subset,answers in fixtures(args.local_bin,rows,Path(tmp)):
            codes = [(i,v[0]) for i,v in answers.items() if i<30000]
            require(digest(codes)==NATIVE[label],('native outcomes changed',label,codes))
            for i,(state,_) in answers.items():
                outcomes[i].add(state)
                if i>=30000:
                    expected = '42601' if label in {'fresh','no-package'} else ('00000' if i in GUARDED_OPTIONS else '42710')
                    require(state==expected,('option guard precedence',label,i,state))
            counts[label] = dict(Counter(code for i,code in codes))
            replay(args.binary,path,ctx,subset,answers)
            incomplete(args.binary,path,label,ctx,subset,answers)
    require(set(counts)==set(NATIVE) and sum(sum(v.values()) for v in counts.values())==213,'missing registration')
    require(all(states-{'00000'} for states in outcomes.values()) and
            {i for i,states in outcomes.items() if '00000' not in states}=={2152,2159,30001,30002} and
            outcomes[2152]=={'42710','42601'} and outcomes[2159]=={'42704','42601'},
            'unexpected success, failure or first SQLSTATE')
    print('Passed 26 extension, 24 schema move and nine ownership pairs with two compact exclusions, '
          '213 registered comparisons and four additional controls.',counts)


if __name__=='__main__':
    main()
