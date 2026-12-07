#!/usr/bin/env python3
"""Replay every fixed CREATE TABLE source in a fresh session/transaction on PostgreSQL 16.15."""
import argparse
import hashlib
import json
import re
import sys
import struct
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from application_index_catalog import nodes
from check_assurance_cli import EXIT_CODES, ROOT
from check_postgresql_cli import connection, sql_literal
from table_creation_catalog import NAMESPACE_SQL

INITIAL = """BEGIN; SET search_path=ddl,pg_catalog; CREATE TEMP TABLE warm(); DROP TABLE warm;
CREATE FUNCTION pg_temp.observe_create(src text) RETURNS text LANGUAGE plpgsql AS $$
BEGIN EXECUTE src; RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $$;"""
PHYSICAL = """SELECT json_build_object('schemas',(SELECT json_agg(nspname ORDER BY nspname) FROM pg_namespace),
 'tempSchema',(SELECT nspname FROM pg_namespace WHERE oid=pg_my_temp_schema()),
 'tempPrivilege',has_database_privilege(current_database(),'TEMP'),
 'builtinNamespace',(NOT EXISTS (
  SELECT FROM pg_type p WHERE p.typnamespace=ANY(current_schemas(true)::regnamespace[]) AND p.typnamespace<>'pg_catalog'::regnamespace
    AND EXISTS (SELECT FROM pg_type b WHERE b.typnamespace='pg_catalog'::regnamespace AND p.typname=b.typname)
  UNION ALL SELECT FROM pg_proc p WHERE p.pronamespace=ANY(current_schemas(true)::regnamespace[]) AND p.pronamespace<>'pg_catalog'::regnamespace
    AND EXISTS (SELECT FROM pg_proc b WHERE b.pronamespace='pg_catalog'::regnamespace AND p.proname=b.proname)
  UNION ALL SELECT FROM pg_operator p WHERE p.oprnamespace=ANY(current_schemas(true)::regnamespace[]) AND p.oprnamespace<>'pg_catalog'::regnamespace
    AND EXISTS (SELECT FROM pg_operator b WHERE b.oprnamespace='pg_catalog'::regnamespace AND p.oprname=b.oprname)
  UNION ALL SELECT FROM pg_collation p WHERE p.collnamespace=ANY(current_schemas(true)::regnamespace[]) AND p.collnamespace<>'pg_catalog'::regnamespace
    AND EXISTS (SELECT FROM pg_collation b WHERE b.collnamespace='pg_catalog'::regnamespace AND p.collname=b.collname))
  AND NOT EXISTS (SELECT FROM pg_type t WHERE t.typnamespace='pg_catalog'::regnamespace AND NOT has_type_privilege(t.oid,'USAGE'))),
 'accessMethods',(SELECT json_agg(amname ORDER BY amname) FROM pg_am WHERE amtype='t'),
 'indexAccessMethods',(SELECT json_agg(amname ORDER BY amname) FROM pg_am WHERE amtype='i'),
 'tablespaces',(SELECT json_agg(spcname ORDER BY spcname) FROM pg_tablespace),'simpleParents','[]'::json,
 'partitionTrees','[]'::json,'compositeTypes','[]'::json,'stored','[]'::json)"""
RELATIONS = """SELECT coalesce(json_agg(json_build_object('id',json_build_array(nspname,relname),
 'persistence',relpersistence,'kind',relkind,'bound',pg_get_expr(r.relpartbound,r.oid),'rowType',r.reltype::int,'options',r.reloptions,
 'toastOptions',(SELECT aux.reloptions FROM pg_class aux WHERE aux.oid=r.reltoastrelid),
 'partition',(SELECT json_build_object('strategy',CASE partstrat WHEN 'r' THEN 'range' WHEN 'l' THEN 'list' ELSE 'hash' END,
  'attrs',to_json(partattrs::int2[]),'nodes',partexprs::text,'classes',(SELECT json_agg(opcname ORDER BY ord) FROM unnest(partclass) WITH ORDINALITY h(oid,ord) JOIN pg_opclass c USING(oid)),
  'collations',(SELECT json_agg(collname ORDER BY ord) FROM unnest(partcollation) WITH ORDINALITY h(oid,ord) LEFT JOIN pg_collation c USING(oid))) FROM pg_partitioned_table WHERE partrelid=r.oid),
 'sequences',coalesce((SELECT json_agg(json_build_object('name',seq.relname,'column',a.attname,'dependency',dep.deptype,'type',format_type(p.seqtypid,NULL),
   'start',p.seqstart,'increment',p.seqincrement,'min',p.seqmin,'max',p.seqmax,
   'defaultDependency',EXISTS(SELECT FROM pg_attrdef d JOIN pg_depend ad ON ad.classid='pg_attrdef'::regclass AND ad.objid=d.oid
     WHERE d.adrelid=r.oid AND d.adnum=a.attnum AND ad.refclassid='pg_class'::regclass AND ad.refobjid=seq.oid AND ad.deptype='n')) ORDER BY seq.relname)
   FROM pg_depend dep JOIN pg_class seq ON seq.oid=dep.objid AND seq.relkind='S' JOIN pg_sequence p ON p.seqrelid=seq.oid
   JOIN pg_attribute a ON a.attrelid=r.oid AND a.attnum=dep.refobjsubid
   WHERE dep.classid='pg_class'::regclass AND dep.refclassid='pg_class'::regclass AND dep.refobjid=r.oid AND dep.deptype IN ('a','i')),'[]'),
 'constraints',coalesce((SELECT json_agg(json_build_object('name',c.conname,'kind',c.contype,'deferrable',c.condeferrable,
   'deferred',c.condeferred,'noInherit',c.connoinherit,'valid',c.convalidated,'keys',c.conkey,'check',c.conbin::text,
   'referencedTable',(SELECT json_build_array(ns.nspname,fr.relname) FROM pg_class fr JOIN pg_namespace ns ON ns.oid=fr.relnamespace WHERE fr.oid=c.confrelid),
   'referencedColumns',(SELECT array_agg(fa.attname ORDER BY pos) FROM unnest(c.confkey) WITH ORDINALITY keys(num,pos) JOIN pg_attribute fa ON fa.attrelid=c.confrelid AND fa.attnum=keys.num),
   'referencedIndex',ir.relname,'match',c.confmatchtype,'update',c.confupdtype,'delete',c.confdeltype,'deleteColumns',c.confdelsetcols,
   'indexAttributes',idx.indkey::smallint[],'keyCount',idx.indnkeyatts,'nullsNotDistinct',idx.indnullsnotdistinct,
   'indexOptions',ir.reloptions,'operators',c.conexclop::int[],'method',am.amname,'expressions',idx.indexprs::text,'predicate',idx.indpred::text) ORDER BY c.conname)
   FROM pg_constraint c LEFT JOIN pg_index idx ON idx.indexrelid=c.conindid LEFT JOIN pg_class ir ON ir.oid=idx.indexrelid
   LEFT JOIN pg_am am ON am.oid=ir.relam WHERE c.conrelid=r.oid),'[]'),
 'physical',coalesce((SELECT json_agg(json_build_array(attname,attstorage,attcompression,attidentity,attgenerated,adbin::text) ORDER BY attnum)
  FROM pg_attribute LEFT JOIN pg_attrdef ON adrelid=attrelid AND adnum=attnum WHERE attrelid=r.oid AND attnum>0 AND NOT attisdropped),'[]'),
 'ofType',(SELECT json_build_array(ns.nspname,typname) FROM pg_type t
 JOIN pg_namespace ns ON ns.oid=t.typnamespace WHERE t.oid=reloftype),
 'parents',coalesce((SELECT json_agg(json_build_array(pn.nspname,p.relname) ORDER BY inhseqno) FROM pg_inherits i JOIN pg_class p ON p.oid=i.inhparent
 JOIN pg_namespace pn ON pn.oid=p.relnamespace WHERE i.inhrelid=r.oid),'[]'),
 'columnCollations',coalesce((SELECT json_object_agg(a.attname,co.collname) FROM pg_attribute a JOIN pg_collation co ON co.oid=a.attcollation WHERE a.attrelid=r.oid AND a.attnum>0 AND NOT a.attisdropped),'{}'),
 'columns',coalesce((SELECT json_agg(json_build_array(attname,format_type(atttypid,atttypmod),NOT attnotnull) ORDER BY attnum)
 FROM pg_attribute WHERE attrelid=r.oid AND attnum>0 AND NOT attisdropped),'[]')) ORDER BY nspname,relname),'[]')
 FROM pg_class r JOIN pg_namespace n ON n.oid=r.relnamespace WHERE (n.nspname='ddl' OR n.oid=pg_my_temp_schema()) AND relkind IN ('r','p')"""


def pg(db, sql):
    run = subprocess.run([*db,'-XqAt','-v','ON_ERROR_STOP=1'],input=sql,text=True,capture_output=True,timeout=40)
    if run.returncode:
        raise AssertionError((run.stderr,sql[:400]))
    return run.stdout.strip().splitlines()


def observe(db,sql,initial=INITIAL):
    lines = pg(db,initial+'\n'+NAMESPACE_SQL+';\n'+PHYSICAL+';\n'+RELATIONS+';\n SELECT pg_temp.observe_create('+sql_literal(sql)+');\n'+RELATIONS+';\n'+NAMESPACE_SQL+'; ROLLBACK;')
    before, physical, initial_relations, state, relations, after = lines
    tables=[]
    for r in json.loads(initial_relations):
        tables.append({'schema':r['id'][0],'name':r['id'][1],'exposeUnqualified':True,'columns':[{'name':n,'type':t,'nullable':v} for n,t,v in r['columns']]})
    return ({'tables':tables,'tableNamespace':json.loads(before),'tableStorage':json.loads(physical)},state,json.loads(relations),json.loads(after))


def typed(binary, sql, args):
    return subprocess.run([binary,*args],input=sql,text=True,capture_output=True,timeout=30)


def contract(binary,path,sql):
    result = typed(binary,sql,['--assurance','contract','--schema',str(path)])
    if not result.stdout.strip():
        assert result.returncode != 0 and 'parse error:' in result.stderr, (sql,result)
        return None
    doc=json.loads(result.stdout)
    assert result.returncode==EXIT_CODES[doc['status']], (sql,doc,result.stderr)
    return doc


# The server emits a Datum byte vector for constants in pg_node_tree. The local
# cluster uses the same endianness as this process. Preserve the exact bytes.
def expression_nodes(text):
    def replace(match):
        return ':constvalue ' + bytes(int(n) & 255 for n in match[1].split()).hex()
    return nodes(re.sub(r':constvalue \d+ \[ ([^]]*)\]', replace, text))


def prefix_expr(node, row_type):
    tag = node['tag']
    if tag == 'VAR':
        assert node[':varno'] == '1' and node[':varlevelsup'] == '0'
        return ['var', node[':varattno']]
    if tag == 'CONST':
        if node[':constisnull'] == 'true' and node[':consttype'] == '23':
            return ['int4-null']
        raw = bytes.fromhex(node[':constvalue'])
        if node[':consttype'] == '23':
            return ['int', str(int.from_bytes(raw[:4], sys.byteorder, signed=True))]
        if node[':consttype'] == '25':
            return ['text', raw[4:].decode('utf-8')]
    children = [prefix_expr(part, row_type) for part in node.get(':args', [])]
    if tag == 'OPEXPR':
        if node[':opno'] == '2780':
            [left, right] = children
            assert left[0] == 'var' and right[0] == 'text'
            return ['int4-text-concat', left[1], right[1]]
        op = {'551': '+', '555': '-', '514': '*', '528': '/', '530': '%'}[node[':opno']]
        assert node[':opresulttype'] == '23'
        return ['int4', op] + sum(children, [])
    if tag == 'FUNCEXPR' and node[':funcid'] == '883':
        [var, offset] = children
        assert var[0] == 'var' and offset[0] == 'int'
        return ['substr', var[1], offset[1]]
    if tag == 'ROWEXPR':
        assert node[':row_typeid'] == str(row_type) and all(c[0] == 'var' for c in children)
        return ['selfrow'] + [c[1] for c in children]
    raise AssertionError(node)


def compare_constraints(properties, table, row):
    expected = {c['name']: dict(c) for c in properties['constraints']}
    for name, columns in table['namedKeys'].items():
        expected.setdefault(name, dict(name=name, kind='p' if columns==table['primaryKey'] else 'u',
                                       deferrable=False, deferred=False, noInherit=True, definition=columns))
    observed = {}
    for item in row['constraints']:
        assert item['valid']
        value = {key:item[key] for key in ('name','kind','deferrable','deferred','noInherit')}
        if 'index' in expected[item['name']]:
            value['index'] = dict(attributes=item['indexAttributes'], keyCount=item['keyCount'],
                                  nullsNotDistinct=item['nullsNotDistinct'], options=item['indexOptions'] or [])
        if item['kind']=='f':
            value['foreignKey'] = dict(target=item['referencedTable'],referencedColumns=item['referencedColumns'],
                                       referencedIndex=item['referencedIndex'], matchType=item['match'],
                                       updateAction=item['update'],deleteAction=item['delete'],
                                       deleteColumns=item['deleteColumns'] or [])
        if item['kind'] in ('p','u','f'):
            value['definition'] = [row['columns'][i-1][0] for i in item['keys']]
        elif item['kind']=='c':
            expr = expression_nodes(item['check'])
            if expr['tag'] == 'NULLTEST':
                var = expr[':arg']
                assert expr[':argisrow'] == 'false' and var['tag'] == 'VAR' and var[':varno'] == '1'
                value['definition'] = ['null-test', {'0':'null','1':'not-null'}[expr[':nulltesttype']], var[':varattno']]
            elif expr['tag'] == 'OPEXPR':
                assert expr[':opresulttype'] == '16' and expr[':opno'] in ('96','518','97','523','521','525')
                left, right = expr[':args']
                var = left if left['tag'] == 'VAR' else right
                assert var[':vartype'] == '23' and {left['tag'], right['tag']} == {'VAR','CONST'}
                value['definition'] = ['int4-compare', expr[':opno']] + prefix_expr(left, None) + prefix_expr(right, None)
            else:
                assert expr['tag']=='CONST' and expr[':consttype']=='16' and expr[':constisnull']=='false'
                value['definition'] = ['bool','false' if bytes.fromhex(expr[':constvalue'])[0]==0 else 'true']
        elif item['kind']=='x':
            definition = [item['method']]
            exprs = iter(expression_nodes(item['expressions']) if item['expressions'] else [])
            for i,op in zip(item['keys'],item['operators'],strict=True):
                operator = {96:'=',1513:'&&'}[op]
                if i:
                    definition += ['var',str(i),operator]
                else:
                    expr = next(exprs)
                    assert expr['tag']=='COERCEVIAIO' and expr[':resulttype']=='718'
                    var = expr[':arg']
                    assert var['tag']=='VAR' and var[':vartype']=='25'
                    definition += ['circle',var[':varattno'],operator]
            assert list(exprs)==[]
            if item['predicate']:
                pred = expression_nodes(item['predicate'])
                assert pred['tag']=='OPEXPR' and pred[':opno']=='713'
                call,pt = pred[':args']
                assert call['tag']=='FUNCEXPR' and call[':funcid']=='1472' and pt[':consttype']=='600'
                [var]=call[':args']
                assert var['tag']=='VAR' and var[':vartype']=='718'
                x,y=struct.unpack('=dd',bytes.fromhex(pt[':constvalue']))
                assert x.is_integer() and y.is_integer()
                definition+=['center-ne',var[':varattno'],str(int(x)),str(int(y))]
            value['definition']=definition
        else:
            raise AssertionError(item)
        observed[item['name']]=value
    assert expected==observed,(expected,observed)


def properties(row):
    return dict(bound=None, attributes=[], constraints=[], partition=None, sequences=[], options=row.get('options') or [])


def compare_properties(expected, row):
    assert expected['options'] == (row['options'] or [])
    assert expected.get('toastOptions',[]) == (row.get('toastOptions') or []), (expected,row)
    bound=expected['bound']
    if bound is None:
        assert row['bound'] is None
    elif bound['kind']=='default':
        assert row['bound']=='DEFAULT'
    elif bound['kind']=='list':
        joined=', '.join('NULL' if n is None else str(n) for n in bound['values'])
        assert row['bound']==f'FOR VALUES IN ({joined})'
    elif bound['kind']=='range':
        lo=bound['lowerLimit'] if bound['lowerLimit'] is not None else 'MINVALUE'
        hi=bound['upperLimit'] if bound['upperLimit'] is not None else 'MAXVALUE'
        assert row['bound']==f'FOR VALUES FROM ({lo}) TO ({hi})'
    else:
        raise AssertionError(bound)
    observed = {a[0]: a[1:] for a in row['physical']}
    for setting in expected['attributes']:
        storage, compression, identity, generated, expr = observed[setting['column']]
        if setting['storage'] is not None:
            assert storage == setting['storage']
        assert compression == (setting['compression'] or '') and identity == (setting['identity'] or '')
        if setting['generated']:
            assert generated == 's'
            assert prefix_expr(expression_nodes(expr), row['rowType']) == setting['generated']
    seqs=[]
    for observed in row['sequences']:
        summary=dict(observed)
        assert summary.pop('defaultDependency') == (summary['dependency']=='a')
        seqs.append(summary)
    assert sorted(seqs,key=lambda q:q['name']) == sorted(expected['sequences'],key=lambda q:q['name'])
    native = row['partition']
    if expected['partition'] is None:
        assert row['kind'] == 'r' and native is None
    else:
        method, keys = expected['partition']
        assert row['kind'] == 'p' and method == native['strategy']
        exprs = iter(expression_nodes(native['nodes']) if native['nodes'] else [])
        got = []
        for attribute, opclass, coll in zip(native['attrs'], native['classes'], native['collations'], strict=True):
            got.append(dict(attnum=attribute, operatorClass=opclass, collation=coll,
                            expression=[] if attribute else prefix_expr(next(exprs),row['rowType'])))
        assert list(exprs) == [] and got == keys, (method, got, keys)


def normalized(t):
    t=t.lower().replace('varchar(', 'character varying(').replace('"pg_catalog".', '')
    if t.startswith('"') and t.endswith('"') and t != '"char"':
        t=t[1:-1]
    if t.startswith('bit varying'):
        return t
    if t.startswith('bit('):
        return t
    # The oracle cluster has no user-defined type shadowing these pg_catalog names.
    # format_type prints SQL spellings, while table receipts preserve written aliases.
    return {'int2': 'smallint', 'int4': 'integer', 'int8': 'bigint', 'float4': 'real',
            'varchar':'character varying','int':'integer','int32':'integer','bool':'boolean','timestamp':'timestamp without time zone','timestamptz':'timestamp with time zone','float8':'double precision', 'char':'character(1)', 'time':'time without time zone', 'bit':'bit(1)'}.get(t,t)


def compare(catalog,rels,native_namespace):
    def sorted_ns(data):
        return {k:(sorted(v) if k in ('relations','types') else v) for k,v in data.items()}
    assert sorted_ns(catalog['tableNamespace'])==sorted_ns(native_namespace)
    expected={tuple(r['id']):r for r in rels}
    stored={tuple(r['id']):r for r in catalog['tableStorage']['stored']}
    tables={(t['schema'],t['name']):t for t in catalog['tables']}
    assert expected.keys()==tables.keys()==stored.keys(),(expected.keys(),tables.keys(),stored.keys())
    for key,r in expected.items():
        t=tables[key]; meta=stored[key]
        assert (r['persistence'],r['ofType'],r['parents'])==(meta['persistence'],meta['ofType'],meta['parents'])
        actual=[[c['name'],normalized(c['type']),c.get('nullable',True)] for c in t['columns']]
        assert actual==r['columns'],(key,actual,r['columns'])
        for entry in t.get('columnCollations', []):
            assert r['columnCollations'].get(entry['column']) == entry['collation'], (entry,r)
        for seq in meta['properties']['sequences']:
            column=next(c for c in t['columns'] if c['name']==seq['column'])
            if seq['dependency']=='a':
                assert 'nextval' in column['default'] and seq['name'] in column['default'], (seq,column)
            else:
                assert 'default' not in column
        compare_properties(meta['properties'],r)
        compare_constraints(meta['properties'],t,r)


def controls(db,path,binary):
    cases=[
        ("CREATE TYPE pair AS (id int,label text);", "CREATE TABLE typed OF pair", 'typed'),
        ("CREATE TABLE parent(id int NOT NULL,label text);", "CREATE TABLE child(extra int) INHERITS(parent)", 'inherits'),
        ("CREATE TABLE parent(id int NOT NULL,label text);", "CREATE TABLE copied(LIKE parent EXCLUDING ALL)", 'like'),
        ("", "CREATE TEMP TABLE tx_end() ON COMMIT DROP", 'drop'),
        ("", "CREATE TEMP TABLE tx_end(id int) ON COMMIT DELETE ROWS", 'delete'),
    ]
    for setup,sql,kind in cases:
        for spelling in (sql,typed(binary,sql,['--postgres']).stdout.strip()):
            doc,state,rows,after=observe(db,spelling,INITIAL+setup)
            st=doc['tableStorage']
            if kind=='typed':
                st['compositeTypes']=[{'id':['ddl','pair'],'fields':[['id','int4'],['label','text']],'usable':True}]
            if kind in ('inherits','like'):
                st['simpleParents']=[['ddl','parent']]
                st['stored']=[{'id':['ddl','parent'],'persistence':'p','onCommit':None,'ofType':None,'parents':[],'properties':properties({})}]
            path.write_text(json.dumps(doc));result=contract(binary,path,spelling)
            assert state=='00000' and result['status']=='valid',(sql,state,result)
            compare(result['outputCatalog'],rows,after)
            if kind in ('drop','delete'):
                entry=result['outputCatalog']['tableStorage']['stored'][0]
                assert entry['onCommit']==kind
                if kind=='drop':
                    assert pg(db,INITIAL+spelling+"; COMMIT; SELECT to_regclass('pg_temp.tx_end') IS NULL;")==['t']
                else:
                    assert pg(db,INITIAL+spelling+"; INSERT INTO tx_end VALUES (1); COMMIT; SELECT count(*) FROM tx_end;")==['0']


def partition_controls(db,path,binary):
    programs=[
        ("range",[
            ("CREATE TABLE low PARTITION OF p FOR VALUES FROM (MINVALUE) TO (0)",'valid','00000'),
            ("CREATE TABLE high PARTITION OF p FOR VALUES FROM (0) TO (10)",'valid','00000'),
            ("CREATE TABLE crossing PARTITION OF p FOR VALUES FROM (-2) TO (1)",'invalid','42P17'),
            ("CREATE TABLE inverted PARTITION OF p FOR VALUES FROM (8) TO (5)",'invalid','42P17'),
            ("CREATE TABLE fallback PARTITION OF p DEFAULT",'valid','00000'),
            ("CREATE TABLE duplicate_fallback PARTITION OF p DEFAULT",'invalid','42P17'),
            ("CREATE TABLE needs_scan PARTITION OF p FOR VALUES FROM (12) TO (20)",'unsupported','00000')]),
        ("list",[
            ("CREATE TABLE some_values PARTITION OF p FOR VALUES IN (2,NULL,1,2)",'valid','00000'),
            ("CREATE TABLE other_values PARTITION OF p FOR VALUES IN (3)",'valid','00000'),
            ("CREATE TABLE duplicate_value PARTITION OF p FOR VALUES IN (3,4)",'invalid','42P17'),
            ("CREATE TABLE duplicate_null PARTITION OF p FOR VALUES IN (NULL)",'invalid','42P17')])]
    for strategy,cases in programs:
        setup=INITIAL
        metadata=None
        root=f"CREATE TABLE p (k int, label text NOT NULL) PARTITION BY {strategy}(k)"
        for sql,status,code in [(root,'valid','00000')]+cases:
            original,actual,rows,after=observe(db,sql,setup)
            if metadata is not None:
                assert sorted(metadata['tableNamespace']['relations'])==sorted(original['tableNamespace']['relations'])
                original=metadata
            path.write_text(json.dumps(original))
            alternate=typed(binary,sql,['--postgres'])
            assert alternate.returncode==0,alternate.stderr
            report=contract(binary,path,sql)
            assert report==contract(binary,path,alternate.stdout.strip())
            assert report['status']==status and actual==code,(sql,report,actual)
            _,canonical,second,ns=observe(db,alternate.stdout.strip(),setup)
            assert canonical==actual
            if status=='valid':
                metadata=report['outputCatalog']
                compare(metadata,rows,after)
                compare(metadata,second,ns)
                setup+=sql+';'
            elif status=='invalid':
                assert report['refutation']==('postgresql-raw-action' if raw_partition_error(sql) else 'table-storage-derivation') and report['diagnostic']['code']=='postgresql.'+code
        test="INSERT INTO p VALUES (2,'a'),(0,'b'); SELECT k,tableoid::regclass FROM p ORDER BY k;"
        if strategy=='range':
            assert pg(db,setup+test+'ROLLBACK;')==['0|high','2|high']
        else:
            assert pg(db,setup+"INSERT INTO p VALUES (2,'a'),(3,'b'); SELECT k,tableoid::regclass FROM p ORDER BY k; ROLLBACK;")==['2|some_values','3|other_values']


def raw_partition_error(sql):
    strategy = re.search(r'\bPARTITION\s+BY\s+([\w"]+)', sql, re.I)
    return strategy and strategy[1].strip('"').lower() not in {'hash','list','range'}


def resolution_controls(db,path,binary):
    pg(db,"CREATE ROLE restricted_creator; GRANT USAGE ON SCHEMA ddl TO restricted_creator;")
    setup=INITIAL+"CREATE TABLE existing();"
    controls=[
        ("CREATE TABLE existing()",setup,'invalid','42P07'),
        ("CREATE TABLE IF NOT EXISTS existing()",setup,'valid','00000'),
        ("CREATE TABLE IF NOT EXISTS existing() PARTITION BY mystery(a)",setup,'invalid','22023'),
        ("CREATE TABLE IF NOT EXISTS existing()",setup+"SET ROLE restricted_creator;",'invalid','42501'),
        ("CREATE TABLE missing_type_user(x no_type)",setup+"SET ROLE restricted_creator;",'invalid','42501'),
        ("CREATE TABLE missing_schema.t() PARTITION BY mystery(a)",setup,'invalid','22023'),
        ("CREATE TABLE pg_temp.implicit_temporary()",setup,'unsupported','00000')]
    for sql,initial,status,code in controls:
        schema,native,rows,after=observe(db,sql,initial)
        path.write_text(json.dumps(schema))
        result=contract(binary,path,sql)
        assert native==code and result['status']==status,(sql,native,result)
        if status=='invalid':
            assert result['refutation']==('postgresql-raw-action' if raw_partition_error(sql) else 'table-storage-derivation') and result['diagnostic']['code']=='postgresql.'+code
        if status=='valid':
            assert result['catalogUnchanged'] and result['outputCatalog']['tableNamespace']==after


def storage_write_controls(db,path,binary):
    sql='CREATE TABLE ids (id integer GENERATED ALWAYS AS IDENTITY, note text)'
    before,state,rows,after=observe(db,sql)
    path.write_text(json.dumps(before))
    descriptor=contract(binary,path,sql)
    assert state=='00000' and descriptor['status']=='valid'
    compare(descriptor['outputCatalog'],rows,after)
    path.write_text(json.dumps(descriptor['outputCatalog']))
    for mutation,code in [
        ("INSERT INTO ids VALUES (7,'bad')",'428C9'),
        ("UPDATE ids SET id=7",'428C9'),
        ("INSERT INTO ids (note) VALUES ('ok')",'00000'),
        ("DELETE FROM ids",'00000'),
        ("ALTER TABLE ids DROP COLUMN id",'00000'),
        ("DROP TABLE ids",'00000')]:
        result=contract(binary,path,mutation)
        assert result['status']=='unsupported' and result['diagnostic']['code']=='ddl.storage_sensitive_target',(mutation,result)
        got=pg(db,INITIAL+sql+"; SELECT pg_temp.observe_create("+sql_literal(mutation)+"); ROLLBACK;")
        assert got==[code],(mutation,got)
    query=contract(binary,path,'SELECT * FROM ids')
    assert query['status']=='valid' and [c['name'] for c in query['outputColumns']]==['id','note']
    assert pg(db,INITIAL+sql+"; INSERT INTO ids (note) VALUES ('ok'); SELECT id,note FROM ids; ROLLBACK;")==['1|ok']


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--local-bin',required=True)
    parser.add_argument('--binary',type=Path,default=ROOT/'.lake/build/bin/sqlean');parser.add_argument('--report-json',type=Path)
    args=parser.parse_args();binary=args.binary.resolve()
    concrete=[r for r in map(json.loads,(ROOT/'fixtures/statement_families/concrete.jsonl').read_text().splitlines()) if r['grammar_family']=='CreateStmt']
    generated=[r for r in json.loads((ROOT/'fixtures/postgresql_grammar/synthetic.json').read_text()) if r['grammar_family']=='CreateStmt']
    assert len(concrete)==len(generated)==50
    rows=[]
    with connection(args) as db, TemporaryDirectory() as tmp:
        assert pg(db,'SHOW server_version_num;')==['160015']; pg(db,'CREATE SCHEMA ddl;')
        path=Path(tmp)/'schema.json'
        controls(db,path,binary)
        storage_write_controls(db,path,binary)
        resolution_controls(db,path,binary)
        partition_controls(db,path,binary)
        for cohort,records in [('concrete',concrete),('generated',generated)]:
            for r in records:
                sql=r['sql']; digest=hashlib.sha256(sql.encode()).hexdigest()
                if cohort=='concrete': assert sql==r['raw_sql'] and digest==r['sql_sha256']
                schema,native,relations,after=observe(db,sql);path.write_text(json.dumps(schema))
                report=contract(binary,path,sql)
                status=report['status'] if report else 'parse_error'
                row={'id':r['id'],'cohort':cohort,'sha256':digest,'native_sqlstate':native,'status':status}
                if status=='valid':
                    assert native=='00000' and report['evidence']=='declarative-derivation',(r['id'],native,report)
                    compare(report['outputCatalog'],relations,after)
                if status=='invalid':
                    assert report['refutation']==('postgresql-raw-action' if raw_partition_error(sql) else 'table-storage-derivation') and report['diagnostic']['code']=='postgresql.'+native,(r['id'],native,report)
                if status in ('valid','invalid'):
                    render=typed(binary,sql,['--postgres']);assert not render.returncode, (r['id'],render.stderr)
                    spelling=render.stdout.strip();again=contract(binary,path,spelling)
                    assert again==report,(r['id'],again,report)
                    s,state,rels,ns=observe(db,spelling)
                    assert s==schema and state==native and ns==after,r['id']
                    if status=='valid': compare(again['outputCatalog'],rels,ns)
                rows.append(row)
    counts={cohort:{status:sum(row['cohort']==cohort and row['status']==status for row in rows) for status in ('valid','invalid','unsupported','parse_error')} for cohort in ('concrete','generated')}
    expected_counts={
        'concrete':{'valid':23,'invalid':27,'unsupported':0,'parse_error':0},
        'generated':{'valid':22,'invalid':26,'unsupported':0,'parse_error':2}}
    assert counts==expected_counts,counts
    expected_hashes={'concrete':'2f56c596a0e6ee00bc2362038467ebe148cbc768181e957897326408476948ff',
                     'generated':'8a4c8a4968ff445145e47126578ff138f86c2f8d5b8939a1408167213a213f54'}
    for cohort,pin in expected_hashes.items():
        contents=''.join(f"{r['id']} {r['sha256']}\n" for r in rows if r['cohort']==cohort)
        assert hashlib.sha256(contents.encode()).hexdigest()==pin,cohort
    assert all(r['native_sqlstate']=='42601' for r in rows if r['status']=='parse_error')
    print('CREATE TABLE fixed source/native outcomes',json.dumps(counts,sort_keys=True))
    if args.report_json:
        args.report_json.write_text(json.dumps({'version':160015,'binary_sha256':hashlib.sha256(binary.read_bytes()).hexdigest(),'counts':counts,'cases':rows},indent=2)+'\n')

if __name__=='__main__':main()
