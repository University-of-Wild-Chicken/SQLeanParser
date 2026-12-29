#!/usr/bin/env python3
"""Compare CREATE RULE production pairs and surviving rule entries in private catalogs."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_rule_cli import PROFILE, RULES, TARGETS


IDS = [127,*range(4588,4592),*range(4593,4610)]
REVIEWED = 'a873b5a91291432c6753f4109a43215362cbeab66545d292c5ef7410f0ffac69'
SETUPS = {
    'table': 'CREATE TABLE witness_1(witness_1 integer)',
    'view': 'CREATE VIEW witness_1 AS SELECT 1 AS witness_1',
    'duplicate': '''CREATE TABLE witness_1(witness_1 integer);
        CREATE RULE witness_1 AS ON UPDATE TO witness_1 DO NOTHING''',
    'reader': '''CREATE TABLE witness_1(witness_1 integer);
        GRANT SELECT ON witness_1 TO rule_reader;
        SET LOCAL ROLE rule_reader''',
}


def reviewed(binary,path):
    population = probes()
    queries = [population[i]['sql'] for i in IDS]
    docs = typed(binary,path,queries,dict(tables=[]))
    pairs = [(i,q,d['canonical']) for i,q,d in zip(IDS,queries,docs,strict=True)]
    require(digest(pairs)==REVIEWED, 'unreviewed CREATE RULE pairs')
    return pairs


def snapshot(db):
    path = db.execute('SELECT current_schemas(true)').fetchone()[0]
    targets = db.execute(TARGETS).fetchone()[0]
    require(len(targets)==1 and targets[0]['name']=='witness_1',targets)
    columns = db.execute("""SELECT attname,format_type(atttypid,atttypmod)
        FROM pg_attribute WHERE attrelid='witness_1'::regclass
        AND attnum>0 AND NOT attisdropped ORDER BY attnum""").fetchall()
    table = dict(schema='app',name='witness_1',exposeUnqualified=True,
                 columns=[dict(name=n,type=t) for n,t in columns])
    return dict(tables=[table],ruleState=dict(database='postgres',searchPath=path,usableSchemas=path,
                                              targets=targets,rules=db.execute(RULES).fetchone()[0]))


def observe(db,q):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(q)
            return '00000',db.execute(RULES).fetchone()[0]
    except psycopg.Error as error:
        return error.sqlstate,None


def compact(binary,path,rows):
    # The same targets remain undecided when a table is supplied but
    # rule registration and ownership metadata are still absent.
    present = dict(tables=[dict(name='witness_1', columns=[dict(name='k', type='int')])])
    for i,q,c in rows:
        if i in (4589,4590,4591):
            a,b = typed(binary,path,[q,c],present)
            plan = a['static']
            require(plan == b['static'] and plan['status'] == 'unsupported' and
                    plan['diagnostic']['code'] == 'rule.catalog' and
                    plan['staticContract']['resolution'] == 'lookup' and
                    plan['staticContract']['obligations'] == [dict(field='ruleState',type='RuleContract.State')],
                    ('open rule prerequisites',i,plan))
            checked_report(binary,path,c,plan)
    left = typed(binary,path,[q for i,q,c in rows],dict(tables=[]))
    right = typed(binary,path,[c for i,q,c in rows],dict(tables=[],rawModeVariables=[]))
    for (i,q,c),a,b in zip(rows,left,right,strict=True):
        r = a['static']
        require(a['ast']==b['ast'] and r==b['static'] and b['canonical']==c and
                r['profile']==PROFILE and 'outputRules' not in r, ('rule pair',i))
        cmd = a['ast']['rule']['cmd']
        independent = i not in {4589,4590,4591}
        status,code = 'invalid', 'rule.return_rule' if independent else 'rule.missing_relation'
        facts = dict(kind='rule-prerequisites',stage='catalog-check',status=status,
                     resolution='return-rule' if independent else 'closed-tables',target=['witness_1'],
                     name='witness_1',event=cmd['event'].upper(),instead=cmd['instead'],
                     replace=cmd['replace'],actions=len(cmd['actions']),qualified=cmd['predicate'] is not None,
                     obligations=[dict(field='ruleState',type='RuleContract.State')])
        if not independent:
            facts.update(missingRelation=['witness_1'],obstruction=code,conditions=r['externalConditions'],obligations=[])
            require(r['refutation']=='closed-rule-target' and facts['conditions'], ('rule target',i,r))
        require(r['status']==status and r['diagnostic']['code']==code and r['staticContract']==facts,
                ('rule prerequisites',i,r))
        checked_report(binary,path,c,r)


def replay(db,binary,path,rows,mode,setup):
    expected = {
        'table': {'42809':18,'00000':3,'42601':1},
        'view': {'0A000':18,'00000':3,'42601':1},
        'duplicate': {'42809':18,'42710':3,'42601':1},
        'reader': {'42501':21,'42601':1},
    }
    counts = Counter()
    with db.transaction(force_rollback=True):
        db.execute(setup)
        state = snapshot(db)
        left = typed(binary,path,[q for i,q,c in rows],state)
        right = typed(binary,path,[c for i,q,c in rows],state)
        for (i,q,c),a,b in zip(rows,left,right,strict=True):
            code,after = observe(db,q)
            require((code,after)==observe(db,c),('native rule rendering',mode,i))
            counts[code] += 1
            r = a['static']
            require(r==b['static'] and a['ast']==b['ast'] and r['profile']==PROFILE,
                    ('typed rule rendering',mode,i))
            if code=='00000':
                require(i in (4589,4590,4591) and r['status']=='valid' and r['outputRules']==after,
                        ('rule registration',mode,i,r))
            else:
                # View DML as a rule action is outside ordinary mutation
                # analysis. Return-rule shape still excludes registration.
                structural = mode=='view' and i in (4598,4599,4600,4606,4607,4608)
                diagnostic = 'rule.return_rule' if structural else 'postgresql.'+code
                require(r['status']=='invalid' and r['diagnostic']['code']==diagnostic and
                        'outputRules' not in r,('rule rejection',mode,i,code,r))
        require(counts==expected[mode] and snapshot(db)==state,('rule rollback',mode,counts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as folder,local_cluster(args.local_bin) as db:
        path = Path(folder)/'schema.json'
        rows = reviewed(args.binary,path)
        compact(args.binary,path,rows)
        db.execute('''CREATE SCHEMA app; CREATE ROLE rule_reader; GRANT USAGE ON SCHEMA app TO rule_reader;
                      SET search_path=app,pg_catalog,public''')
        for mode,setup in SETUPS.items():
            replay(db,args.binary,path,rows,mode,setup)
    print('Passed 22 CREATE RULE pairs across four inventories with 19 structural rejections.')


if __name__=='__main__':
    main()
