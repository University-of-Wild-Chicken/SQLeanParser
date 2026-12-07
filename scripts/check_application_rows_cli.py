#!/usr/bin/env python3
"""Replay River array inserts, aggregate CTEs and scoped reads in a disposable migrated PG16 cluster."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import INPUTS, install
from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import ROOT, connection

PARAMS = {
    'jobInsertFastManyNoReturning': 'jsonb[],timestamptz[],text[],smallint[],jsonb[],smallint[],text[],timestamptz[],river_job_state[],text[],bytea[],integer[]',
    'jobCountByQueueAndState': 'text[]',
    'indexesExist': 'text,text[]',
    'jobSchedule': 'timestamptz,bigint',
    'leaderResign': 'timestamptz,text,boolean,text,text',
}


def cert(sql, path, params, expected):
    report = invoke(['--assurance','contract','--schema',str(path),'--param-types',
                     ','.join(ty+'?' for ty in params.split(','))], stdin=sql)
    data = json.loads(report.stdout)
    assert (data['status'],report.returncode)==(expected,EXIT_CODES[expected]), (sql,data,report.stderr)
    return data


def run(args):
    registry = json.loads((INPUTS/'contract_schemas.json').read_text())
    cases = {c['symbol']:c['sql'] for c in map(json.loads,(INPUTS/'river.jsonl').read_text().splitlines()) if c['symbol'] in PARAMS}
    cache = ROOT/'.lake/application-schemas'
    cache.mkdir(parents=True,exist_ok=True)
    with connection(args) as db, TemporaryDirectory() as tmp:
        setup,catalog = install(db,'river',registry['river'],cache)
        path = Path(tmp)/'catalog.json'
        path.write_text(json.dumps(catalog))
        for symbol,source in cases.items():
            params = PARAMS[symbol]
            for sql in (source,canonical(source)):
                report = cert(sql,path,params,'valid')
                pre = 'BEGIN; '+setup+' PREPARE bound AS '+sql+'; '
                if symbol == 'jobInsertFastManyNoReturning':
                    assert report['profile']=='sqlean-pg16-partial-arbiter-v0.1' and report['outputColumns']==[]
                    args = "ARRAY['{}'::jsonb],ARRAY[now()],ARRAY['job'],ARRAY[2::smallint],ARRAY['{}'::jsonb],ARRAY[1::smallint],ARRAY['q'],ARRAY[now()],ARRAY['available'::river_job_state],ARRAY['red,blue'],ARRAY['abc'::bytea],ARRAY[1]"
                    execute = 'EXECUTE bound('+args+'); '
                    waived = 'EXECUTE bound('+args.replace('ARRAY[1]','ARRAY[0]')+'); '
                    rows = native(db,pre+execute*2+waived*2+"SELECT tags::text,unique_states::text,count(*) FROM river_job GROUP BY 1,2 ORDER BY 2 NULLS LAST; ROLLBACK")
                    assert rows.splitlines()==['{red,blue}|00000001|1','{red,blue}||2'],rows
                    native(db,pre+'EXECUTE bound('+args.replace("ARRAY['job']","ARRAY[]::text[]")+'); ROLLBACK','23502')
                elif symbol == 'jobCountByQueueAndState':
                    rows=native(db,pre+"INSERT INTO river_job(args,kind,max_attempts,queue,state) VALUES ('{}','a',1,'one','available'),('{}','b',1,'one','running'); EXECUTE bound(ARRAY['one','two','two']); ROLLBACK")
                    assert rows.splitlines()==['one|1|1','two|0|0'],rows
                elif symbol == 'jobSchedule':
                    assert report['profile']=='sqlean-pg16-scoped-writable-with-v0.1'
                    assert len(report['outputColumns'])==19 and report['outputColumns'][-1]['name']=='conflict_discarded'
                    seed = """INSERT INTO river_job(kind,args,max_attempts,state,unique_key,unique_states,scheduled_at) VALUES
                      ('existing','{}',1,'available','busy',B'00000001','2000-01-01'),
                      ('conflict','{}',1,'scheduled','busy',B'00000001','2000-01-01'),
                      ('first','{}',1,'scheduled','fresh',B'00000001','2000-01-01'),
                      ('second','{}',1,'scheduled','fresh',B'00000001','2000-01-01'),
                      ('plain','{}',1,'scheduled',NULL,NULL,'2000-01-01');"""
                    query = "SELECT kind,state,finalized_at IS NOT NULL FROM river_job ORDER BY kind;"
                    lines = native(db,pre+seed+"EXECUTE bound('2020-01-01',10);"+query+"ROLLBACK").splitlines()
                    assert len(lines)==9 and lines[-5:]==['conflict|discarded|t','existing|available|f','first|available|f',
                                                          'plain|available|f','second|discarded|t'],lines
                    assert sorted(line.split('|')[-1] for line in lines[:4])==['f','f','t','t'],lines
                elif symbol == 'indexesExist':
                    rows=native(db,pre+"EXECUTE bound(NULL,ARRAY['river_job_unique_idx','absent_idx']); ROLLBACK")
                    assert rows.splitlines()==['river_job_unique_idx|t','absent_idx|f'],rows
                else:
                    rows=native(db,pre+"INSERT INTO river_leader VALUES('2020-01-01','2020-01-02','lead','default'); EXECUTE bound('2020-01-01','other',false,NULL,'resign'); SELECT count(*) FROM river_leader; EXECUTE bound('2020-01-01','lead',true,NULL,'resign'); SELECT count(*) FROM river_leader; ROLLBACK")
                    assert rows.splitlines()==['1','0'],rows
        sql=cases['jobInsertFastManyNoReturning']; params=PARAMS['jobInsertFastManyNoReturning']
        for weak in (sql.replace('unique_key IS NOT NULL','true'),sql.replace('ON CONFLICT (unique_key)','ON CONFLICT (kind)')):
            for spelling in (weak,canonical(weak)):
                cert(spelling,path,params,'unsupported')
                # Arbiter selection is planned at Bind/Execute, after SQL PREPARE succeeds.
                native(db,'BEGIN; '+setup+'PREPARE bad AS '+spelling+'; EXPLAIN EXECUTE bad('+','.join(['NULL']*12)+'); ROLLBACK','42P10')
        schedule = cases['jobSchedule']
        # The join qualifier in the immutable function call must resolve in this CTE.
        bad = schedule.replace('river_job.unique_states, river_job.state)', 'absent.unique_states, river_job.state)')
        assert bad != schedule
        for spelling in (bad,canonical(bad)):
            cert(spelling,path,PARAMS['jobSchedule'],'unsupported')
            native(db,setup+'PREPARE bad AS '+spelling,'42P01')
        state = catalog['indexInferenceState']
        catalog['indexInferenceState'] = dict(state,functions=[])
        path.write_text(json.dumps(catalog)); cert(schedule,path,PARAMS['jobSchedule'],'unsupported')
        catalog['indexInferenceState'] = state
        index = next(i for i in catalog['indexInferenceState']['indexes'] if i['name']=='river_job_unique_idx')
        function = next(f for f in catalog['indexInferenceState']['functions'] if f['id']['name']=='river_job_state_in_bitmask')
        assert index['predicate'] == [{'functionOid':None,'columns':['unique_key']},{'functionOid':None,'columns':['unique_states']},
                                      {'functionOid':function['oid'],'columns':['unique_states','state']}]
        index['predicate'][-1]['functionOid'] += 1
        path.write_text(json.dumps(catalog)); cert(sql,path,params,'unsupported')
    print('PASS: five River inputs in both spellings, duplicate-key and NULL-mask effects, padding, ordered scheduling and conflicts, scoped counts, catalog lookup, notification and unmatched arbiter controls')


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--local-bin',required=True);run(parser.parse_args())

if __name__=='__main__':
    main()
