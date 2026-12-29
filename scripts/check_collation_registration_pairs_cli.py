#!/usr/bin/env python3
"""Compare collation definitions and version refreshes with PostgreSQL 16.15 inventories."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest, read
from check_assurance_cli import EXE
from check_collation_bindings_cli import previous
from check_domain_production_pairs_cli import typed
from check_definition_lookup_cli import COLLATIONS, reviewed as lookup
from check_initial_database_transitions_cli import local_cluster
from check_maintenance_lookup_cli import previous as before_refresh
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes


IDS = [16,333,334,335,336,*range(2680,2686),4770]
REFRESH = {16,4770}
CONFLICT = {333,334,2680,2681}
MISSING_SOURCE = {335,336,2682,2684}
REVIEWED = '9661338856b92f2f50d01f301ee259547a21c536358145b62c3431cf17931f4c'
CREATE = 'collationDefinitionState'
VERSION = 'collationVersionState'
PROFILES = {CREATE:'sqlean-pg16-create-collation-v0.1', VERSION:'sqlean-pg16-collation-version-v0.1'}
SCHEMA = 'CREATE SCHEMA witness_1;'
STALE = SCHEMA + "CREATE COLLATION witness_1.witness_1 (provider=icu,locale='en-US',version='stale');"
SETUPS = {
    'absent': '',
    'empty': SCHEMA,
    'icu': STALE,
    'libc': SCHEMA + 'CREATE COLLATION public.witness_1 FROM pg_catalog."C";',
    'restricted': STALE + """CREATE ROLE coll_reader; GRANT USAGE ON SCHEMA witness_1 TO coll_reader;
                            SET LOCAL ROLE coll_reader;""",
}
NATIVE = {
    'absent': '522ee972ca744762441848cebafd6e0245ae00b90f8551fb23cfb476feaf1601',
    'empty': '403babf3468c38d4469783f1b2bcd8b7e6359b3549314f6356c42b1c8bc1b57b',
    'icu': '7f2065e20058e38137cf5da1c565c6a0e1a45643ecad2362ecbec11d631bfe8d',
    'libc': '2abf71223b4178724379c8606104428f557391a4b2766fabdac03b3caf18ad72',
    'restricted': '7215cdc5c92ae3f9e977fc0b1a5cfa371e53a8cac362f028d365960f9b18ea41',
}


def snapshot(db):
    names = read(db,"""SELECT json_build_object('database',current_database(),'actor',current_user,
        'superuser',(SELECT rolsuper FROM pg_roles WHERE rolname=current_user),
        'schemas',ARRAY(SELECT nspname FROM pg_namespace ORDER BY nspname),
        'usable',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE') ORDER BY nspname),
        'writable',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'CREATE') ORDER BY nspname),
        'searchPath',current_schemas(true),'creationSchema',current_schema())""")
    roles = read(db,"SELECT ARRAY(SELECT rolname FROM pg_roles WHERE pg_has_role(oid,'USAGE') ORDER BY rolname)")
    encoding = read(db,"SHOW server_encoding")
    rows = read(db,"""SELECT json_agg(json_build_object('oid',c.oid::int,'schema',nspname,
        'name',collname,'owner',pg_get_userbyid(collowner),'actual',pg_collation_actual_version(c.oid),
        'locale',json_build_object('encoding', CASE WHEN collencoding>=0 THEN pg_encoding_to_char(collencoding) END,
        'provider',collprovider,'collate',collcollate,'ctype',collctype,'icu',colliculocale,'rules',collicurules,
        'deterministic',collisdeterministic,'version',collversion)) ORDER BY c.oid)
        FROM pg_collation c JOIN pg_namespace n ON n.oid=c.collnamespace WHERE collname='witness_1'""") or []
    versions = []
    providers = []
    for row in rows:
        locale = row['locale']
        actual = row.pop('actual')
        versions.append(dict(oid=row['oid'],schema=row['schema'],name=row['name'],owner=row['owner'],
                             encoding=locale['encoding'],provider=locale['provider'],stored=locale['version'],
                             actual=actual,observed=True))
        if locale['provider']=='i':
            require(encoding=='UTF8' and actual is not None,'ICU provider observation')
            fact = dict(provider='i',collate=locale['collate'],ctype=locale['ctype'],icu=locale['icu'],
                        rules=locale['rules'],canonicalIcu=locale['icu'],actualVersion=actual,
                        encodingCompatible=True,loadError=None)
            if fact not in providers:
                providers.append(fact)
    return {
        CREATE: dict(names=names,encoding=encoding,closedNames=['witness_1'],rows=rows,providers=providers,fresh=[]),
        VERSION: dict(database=names['database'],encoding=encoding,superuser=names['superuser'],ownedRoles=roles,
                      schemas=names['schemas'],usable=names['usable'],searchPath=names['searchPath'],collations=versions),
    }


def observe(db,before,field,text):
    import psycopg
    with db.transaction(force_rollback=True):
        try:
            db.execute(text)
        except psycopg.Error as exc:
            return exc.sqlstate,before,None,None
        after = snapshot(db)[field]
    # The OID allocator is not transactional. Bind each spelling to its own
    # observed fresh OID and normalize only that OID for the pair comparison.
    normalized = after
    if field==CREATE:
        oids = {row['oid'] for row in before['rows']}
        fresh = [row['oid'] for row in after['rows'] if row['oid'] not in oids]
        require(len(fresh)<=1,'unexpected pg_collation allocation')
        before = dict(before,fresh=fresh)
        normalized = dict(after,rows=[dict(r,oid=None) if r['oid'] in fresh else r for r in after['rows']])
    return '00000',before,after,normalized


def fixtures(db,rows):
    require([i for i,q,c in rows]==IDS and digest(rows)==REVIEWED,'unreviewed collations')
    for label,setup in SETUPS.items():
        with db.transaction(force_rollback=True):
            db.execute('SET LOCAL search_path TO public,witness_1')
            if setup:
                db.execute(setup)
            ctx = snapshot(db)
            for i,q,c in rows:
                field = VERSION if i in REFRESH else CREATE
                answers = [observe(db,ctx[field],field,sql) for sql in (q,c)]
                require(answers[0][::3]==answers[1][::3],('native collation rendering',label,i))
                yield label,i,field,(q,c),answers
            require(snapshot(db)==ctx,'collation rollback')


def pairs(binary,path):
    data = probes()
    require(all(data[i]['mode']=='default' for i in IDS),'unexpected collation mode')
    texts = [data[i]['sql'] for i in IDS]
    source = typed(binary,path,texts,dict(tables=[]))
    rows = [(i,q,a['canonical']) for i,q,a in zip(IDS,texts,source,strict=True)]
    require(digest(rows)==REVIEWED,('changed collations',digest(rows)))
    raw = typed(binary,path,texts,dict(tables=[],rawModeVariables=[]))
    require([x['static'] for x in source]==[x['static'] for x in raw],'raw-variable collations changed')
    populated = dict(tables=[dict(name='witness_1',columns=[dict(name='witness_1',type='int')])])
    original = typed(binary,path,texts,populated)
    for i,a,b in zip(IDS,source,original,strict=True):
        prior = previous(a['static']) if i in MISSING_SOURCE else a['static']
        if i in REFRESH:
            prior = before_refresh(prior)
        if i in COLLATIONS:
            prior = lookup(i,prior)
        require(prior==b['static'],('table-only collation prerequisites changed',i))
    for ctx in [None,dict(tables=[],rawModeVariables=['x']),dict(tables=[],extra=True),dict(tables=[],currentDatabase='postgres')]:
        for d in typed(binary,path,texts,ctx):
            require(d['static'].get('staticContract',{}).get('kind') not in {
                'collation-version-prerequisites','collation-definition-prerequisites'},('unexpected fallback',d['canonical']))
    canonical = typed(binary,path,[c for i,q,c in rows],dict(tables=[]))
    for (i,q,c),a,b in zip(rows,source,canonical,strict=True):
        row = a['static']
        require(a['ast']==b['ast'] and a['canonical']==b['canonical']==c and row==b['static'],('rendering',i))
        for sql in (q,c):
            checked_report(binary,path,sql,row)
        if i in COLLATIONS:
            row = lookup(i,row)
        if i in MISSING_SOURCE:
            require(row['status']=='invalid' and row['diagnostic']['code']=='postgresql.42704'
                    and row['evidence']=='none' and row['externalConditions']
                    and row['collationBinding']==dict(kind='collation-registration',sqlstate='42704',inserted=None)
                    and not any(k.startswith('output') for k in row),('empty application source',i,row))
            row = previous(row)
        if i in REFRESH:
            state = '42704' if i == 16 else '3F000'
            require(row['status']=='invalid' and row['diagnostic']['code']=='postgresql.' + state and
                    row['maintenanceLookup']['kind']=='collation' and
                    row['maintenanceLookup']['sqlstate']==state and row['externalConditions'],
                    ('missing collation or namespace', i, row))
            row = before_refresh(row)
            ref = a['ast']['refreshCollation']['target']
            target = [name for name in (ref['database'],ref['schema'],ref['name']) if name is not None]
            expected = dict(kind='collation-version-prerequisites',target=target)
            field,spec,prior = VERSION,'CollationVersionContract.State','collation_version.state'
        else:
            cmd = a['ast']['createCollation']['command']
            definition = cmd['source']
            expected = dict(kind='collation-definition-prerequisites',target=cmd['name'],guarded=cmd['ifNotExists'],
                            source=definition.get('copy',{}).get('source'),
                            optionNames=[r['name'] for r in definition.get('options',{}).get('values',[])])
            field,spec,prior = CREATE,'CollationDefinitionContract.State','create_collation.catalog'
        failed = i in CONFLICT
        status = 'invalid' if failed else 'unsupported'
        expected.update(stage='catalog-check',status=status,obligations=[dict(field=field,type=spec)],
                        resolution='declaration-refutation' if failed else 'registration')
        diagnostic = 'create_collation.option_names' if failed else prior
        plan = dict(row['staticContract'])
        require(plan.pop('conditions') and plan==expected and row['profile']==PROFILES[field] and
                row['status']==status and row['diagnostic']['code']==diagnostic and row['evidence']=='none' and
                row.get('refutation')==('collation-declaration' if failed else None) and
                not any(k.startswith('output') for k in row),('collation prerequisites',i,row,expected))
    return rows


def compare(binary,path,label,i,field,sql,answer):
    code,before,after,_ = answer
    ctx = {'tables':[],field:before}
    row = typed(binary,path,[sql],ctx)[0]['static']
    require(row['profile']==PROFILES[field] and 'staticContract' not in row,('inventory superseded',label,i))
    if code!='00000':
        require(row['status']=='invalid' and row['diagnostic']['code']=='postgresql.'+code and
                not any(k.startswith('output') for k in row),('refusal',label,i,code,row))
    else:
        key = 'outputCollationVersionState' if field==VERSION else 'outputCollationDefinitionState'
        require(row['status']=='valid' and row['evidence']=='declarative-derivation' and row['outputColumns']==[] and
                row.get('catalogUnchanged',False)==(before==after) and row[key]==after,('successor',label,i,row,after))
    checked_report(binary,path,sql,row)


def controls(db,binary,path):
    with db.transaction(force_rollback=True):
        db.execute(SETUPS['libc'])
        ctx = snapshot(db)
        sql = "CREATE COLLATION IF NOT EXISTS public.witness_1 (locale='C',locale='C')"
        a = typed(binary,path,[sql],dict(tables=[]))[0]
        text = a['canonical']
        b = typed(binary,path,[text],dict(tables=[]))[0]
        row = a['static']
        require(a['ast']==b['ast'] and row==b['static'] and row['status']=='invalid' and
                row['diagnostic']['code']=='create_collation.option_names','duplicate guarded declaration')
        for spelling in (sql,text):
            checked_report(binary,path,spelling,row)
        for spelling in (sql,text):
            answer = observe(db,ctx[CREATE],CREATE,spelling)
            require(answer[0]=='42601','duplicate option precedence')
            compare(binary,path,'duplicate',None,CREATE,spelling,answer)
    with db.transaction(force_rollback=True):
        db.execute(SETUPS['restricted'])
        state = snapshot(db)[VERSION]
        sql = 'ALTER COLLATION missing.witness_1 REFRESH VERSION'
        doc = typed(binary,path,[sql],dict(tables=[],collationVersionState=state))[0]
        row = doc['static']
        require(row['status']=='unsupported' and row['diagnostic']['code']=='collation_version.namespace' and
                'staticContract' not in row,'ordinary role with partial visible namespace information')
        checked_report(binary,path,sql,row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    observed = {k:[] for k in SETUPS}
    outcomes = {i:set() for i in IDS}
    counts = Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp)/'schema.json'
        rows = pairs(args.binary,path)
        controls(db,args.binary,path)
        for label,i,field,texts,answers in fixtures(db,rows):
            code = answers[0][0]
            if i in MISSING_SOURCE and label=='empty':
                require(code=='42704',('standalone definition requires a source',i))
            observed[label].append((i,code))
            outcomes[i].add(code=='00000')
            counts[code] += 1
            for sql,answer in zip(texts,answers,strict=True):
                compare(args.binary,path,label,i,field,sql,answer)
    require({k:digest(v) for k,v in observed.items()}==NATIVE,'collation SQLSTATE drift')
    require(all(states==({False} if i in CONFLICT else {True,False}) for i,states in outcomes.items()),outcomes)
    print(f'PASS: {len(IDS)} paired collation declarations, {len(CONFLICT)} structural refusals, '
          f'{counts["00000"]} successes and {counts.total()-counts["00000"]} failures with supplied inventories.')


if __name__=='__main__':
    main()
