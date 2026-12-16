#!/usr/bin/env python3
"""Replay every fixed CREATE TABLE source in a fresh session/transaction on PostgreSQL 16.15."""
import argparse
from datetime import date, timedelta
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
from table_creation_catalog import NAMESPACE_SQL, namespace_sql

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
_RELATION_FIELDS = """SELECT coalesce(json_agg(json_build_object('id',json_build_array(nspname,relname),
 'persistence',relpersistence,'kind',relkind,'bound',pg_get_expr(r.relpartbound,r.oid),'rowType',r.reltype::int,'relOid',r.oid::int,'options',r.reloptions,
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
   'equalityOps',json_build_array(c.conpfeqop::int[],c.conppeqop::int[],c.conffeqop::int[]),
   'indexKind',ir.relkind,'unique',idx.indisunique,'indexValid',idx.indisvalid,'immediate',idx.indimmediate,
   'indexClasses',(SELECT json_agg(json_build_array(opcname,opcintype::int) ORDER BY ord)
      FROM unnest(idx.indclass) WITH ORDINALITY h(oid,ord) JOIN pg_opclass oc USING(oid)),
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
 FROM pg_class r JOIN pg_namespace n ON n.oid=r.relnamespace WHERE """


def relation_sql(*, include_public=False):
    names = "n.nspname IN ('ddl','public')" if include_public else "n.nspname='ddl'"
    return _RELATION_FIELDS + f"({names} OR n.oid=pg_my_temp_schema()) AND relkind IN ('r','p')"


RELATIONS = relation_sql()


def pg(db, sql):
    run = subprocess.run([*db,'-XqAt','-v','ON_ERROR_STOP=1'],input=sql,text=True,capture_output=True,timeout=40)
    if run.returncode:
        raise AssertionError((run.stderr,sql[:400]))
    return run.stdout.strip().splitlines()


def observation_sql(sql,initial=INITIAL,*,include_public=False):
    namespace = namespace_sql(include_public=include_public)
    relation_query = relation_sql(include_public=include_public)
    return (initial+'\n'+namespace+';\n'+PHYSICAL+';\n'+relation_query+';\n SELECT pg_temp.observe_create('+sql_literal(sql)+');\n'+relation_query+';\n'+namespace+'; ROLLBACK;')


def decode_observation(lines, *, include_public=False):
    before, physical, initial_relations, state, relations, after = lines
    tables=[]
    if include_public:
        assert not json.loads(initial_relations), "the expanded destination gate assumes no prior user tables"
    for r in json.loads(initial_relations):
        tables.append({'schema':r['id'][0],'name':r['id'][1],'exposeUnqualified':True,'columns':[{'name':n,'type':t,'nullable':v} for n,t,v in r['columns']]})
    return ({'tables':tables,'tableNamespace':json.loads(before),'tableStorage':json.loads(physical)},state,json.loads(relations),json.loads(after))


def observe(db, sql, initial=INITIAL, *, include_public=False):
    query = observation_sql(sql, initial, include_public=include_public)
    return decode_observation(pg(db, query), include_public=include_public)


def observe_pair(db, source, canonical):
    # The namespace contains the backend slot number. Other connections
    # (including autovacuum) may occupy that slot between psql invocations.
    # Keep the backend fixed while rolling back each observation separately.
    lines = pg(db, observation_sql(source) + "\n" + observation_sql(canonical))
    assert len(lines) == 12, ("incomplete paired observation", len(lines))
    return decode_observation(lines[:6]), decode_observation(lines[6:])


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
    if tag == 'COERCEVIAIO':
        var = node[':arg']
        assert node[':coerceformat'] == '1' and var['tag'] == 'VAR'
        assert node[':resulttype'] == '23' and node[':resultcollid'] == '0'
        assert var[':vartype'] == '25' and var[':varcollid'] == '100'
        return ['text-to-int4'] + prefix_expr(var, row_type)
    if tag == 'CONST':
        if node[':constisnull'] == 'true' and node[':consttype'] == '23':
            return ['int4-null']
        raw = bytes.fromhex(node[':constvalue'])
        if node[':consttype'] == '23':
            return ['int', str(int.from_bytes(raw[:4], sys.byteorder, signed=True))]
        if node[':consttype'] == '1082':
            days = int.from_bytes(raw[:4], sys.byteorder, signed=True)
            return ['date', (date(2000, 1, 1) + timedelta(days=days)).isoformat()]
        if node[':consttype'] == '25':
            return ['text', raw[4:].decode('utf-8')]
    children = [prefix_expr(part, row_type) for part in node.get(':args', [])]
    if tag == 'NULLIFEXPR':
        left, right = node[':args']
        assert (node[':opno'], node[':opfuncid'], node[':opresulttype']) == ('96', '65', '23')
        assert left[':vartype'] == right[':consttype'] == '23'
        assert node[':inputcollid'] == node[':opcollid'] == '0'
        return ['nullif-int4'] + sum(children, [])
    if tag == 'OPEXPR':
        if node[':opno'] == '2780':
            [left, right] = children
            assert left[0] == 'var' and right[0] == 'text'
            return ['int4-text-concat', left[1], right[1]]
        if node[':opno'] == '654':
            assert node[':opfuncid'] == '1258' and node[':opresulttype'] == '25'
            assert node[':inputcollid'] == node[':opcollid'] == '100'
            assert len(children) == 2
            for arg in node[':args']:
                field = {'VAR': ':vartype', 'CONST': ':consttype', 'OPEXPR': ':opresulttype'}[arg['tag']]
                assert arg[field] == '25'
            return ['text-concat'] + sum(children, [])
        if node[':opno'] == '690':
            left, right = node[':args']
            assert node[':opfuncid'] == '1276' and node[':opresulttype'] == left[':vartype'] == '20'
            assert right[':consttype'] == '23' and node[':inputcollid'] == node[':opcollid'] == '0'
            return ['int84', '*'] + sum(children, [])
        op = {'551': '+', '555': '-', '514': '*', '528': '/', '530': '%'}[node[':opno']]
        assert node[':opresulttype'] == '23'
        return ['int4', op] + sum(children, [])
    if tag == 'FUNCEXPR':
        if node[':funcid'] == '3179':
            var, = node[':args']
            assert var['tag'] == 'VAR' and var[':vartype'] in ('1007', '1009')
            assert node[':inputcollid'] == var[':varcollid'] == ('100' if var[':vartype'] == '1009' else '0')
            assert node[':funccollid'] == '0' and node[':funcresulttype'] == '23'
            assert node[':funcretset'] == node[':funcvariadic'] == 'false'
            return ['cardinality', var[':varattno']]
        # pg_proc identities, argument types and result types for PostgreSQL 16.
        fn, types, result = {
            '883': ('substr', ['25', '23'], '25'),
            '877': ('substr', ['25', '23', '23'], '25'),
            '875': ('ltrim', ['25', '25'], '25'),
            '870': ('lower', ['25'], '25'),
            '1317': ('length', ['25'], '23'),
            '1381': ('char_length', ['25'], '23'),
            '1397': ('abs', ['23'], '23'),
        }[node[':funcid']]
        var, *args = node[':args']
        assert var['tag'] == 'VAR' and all(arg['tag'] == 'CONST' for arg in args)
        assert [var[':vartype'], *(arg[':consttype'] for arg in args)] == types
        assert node[':funcresulttype'] == result and node[':funcretset'] == node[':funcvariadic'] == 'false'
        assert node[':inputcollid'] == var[':varcollid']
        assert node[':funccollid'] == (var[':varcollid'] if result == '25' else '0')
        if node[':funcid'] != '883':
            assert var[':varcollid'] == ('100' if types[0] == '25' else '0')
        for arg in args:
            assert arg[':constcollid'] == ('100' if arg[':consttype'] == '25' else '0')
            assert arg[':constisnull'] == 'false'
        return [fn] + [value for _, value in children]
    if tag == 'BOOLEXPR':
        var, = node[':args']
        assert node[':boolop'] == 'not' and var['tag'] == 'VAR'
        assert var[':vartype'] == '16' and var[':varcollid'] == '0'
        return ['not', var[':varattno']]
    if tag == 'ROWEXPR':
        assert node[':row_typeid'] == str(row_type) and all(c[0] == 'var' for c in children)
        return ['selfrow'] + [c[1] for c in children]
    raise AssertionError(node)


# Class name, opclass input type and the same-type equality operator.
BTREE_KEYS = {
    'smallint': ('int2_ops', 21, 94), 'integer': ('int4_ops', 23, 96),
    'bigint': ('int8_ops', 20, 410), 'text': ('text_ops', 25, 98),
    'inet': ('inet_ops', 869, 1201),
}


def check_supporting_index(row, table, item):
    name = item['referencedIndex']
    members = item['indexAttributes'][:item['keyCount']]
    assert item['unique'] and item['indexValid'] and item['method'] == 'btree', item
    assert item['indexKind'] == ('I' if row['kind'] == 'p' else 'i')
    assert not item['predicate'] and not item['expressions']
    assert table['namedKeys'][name] == [row['columns'][i-1][0] for i in members]
    for i, observed in zip(members, item['indexClasses'], strict=True):
        ty = row['columns'][i-1][1]
        if ty in BTREE_KEYS:
            assert observed == list(BTREE_KEYS[ty][:2]), (name, ty, observed)
    if item['kind'] != 'f':
        assert name == item['name'] and members == item['keys']
        return
    assert item['immediate'] and row['id'] == item['referencedTable']
    assert sorted(table['namedKeys'][name]) == sorted(item['referencedColumns'])
    # REFERENCES can permute the key. The three pg_constraint operator
    # arrays are in FOREIGN KEY order, independently of indkey.
    types = {n: ty for n, ty, _ in row['columns']}
    local = [row['columns'][i-1][1] for i in item['keys']]
    assert local == [types[n] for n in item['referencedColumns']]
    assert item['equalityOps'] == [[BTREE_KEYS[ty][2] for ty in local]] * 3


# pg_operator OID -> pg_proc OID for exact stock CHECK signatures.
CHECK_OPERATORS = {
    ('23', '23'): ('int4-compare', {96: 65, 518: 144, 97: 66, 523: 149, 521: 147, 525: 150}),
    ('20', '23'): ('int84-compare', {416: 474, 417: 475, 418: 476, 420: 478, 419: 477, 430: 479}),
    ('1082', '1082'): ('date-compare', {1093: 1086, 1094: 1091, 1095: 1087, 1096: 1088, 1097: 1089, 1098: 1090}),
    ('701', '701'): ('float8-compare', {i: i - 377 for i in range(670, 676)}),
    ('25', '25'): ('text-compare', {98: 67, 531: 157, 664: 740, 665: 741, 666: 742, 667: 743}),
}


def numeric_float8(node):
    # This profile accepts short nonnegative numeric constants only. Read
    # the base-10000 digits, weight and scale before the implicit float8 cast.
    assert node['tag'] == 'FUNCEXPR' and node[':funcid'] == '1746' and node[':funcformat'] == '2'
    arg, = node[':args']
    assert arg['tag'] == 'CONST' and arg[':consttype'] == '1700' and arg[':constisnull'] == 'false'
    data = bytes.fromhex(arg[':constvalue'])
    header, *digits = struct.unpack('=' + 'H' * ((len(data) - 4) // 2), data[4:])
    assert header & 0xe000 == 0x8000 and all(d < 10000 for d in digits)
    scale = (header >> 7) & 63
    weight = (header & 63) - (header & 64)
    value = sum(d * 10000 ** i for i, d in enumerate(reversed(digits)))
    power = 4 * (weight + 1 - len(digits)) + scale
    scaled, remainder = divmod(value * 10 ** max(power, 0), 10 ** max(-power, 0))
    assert not remainder and scale > 0
    whole, fraction = divmod(scaled, 10 ** scale)
    return ['numeric-to-float8', f'{whole}.{fraction:0{scale}d}']


def check_condition(item):
    referenced = []

    def operand(node):
        if node['tag'] == 'CONST':
            assert node[':constisnull'] == 'false'
            return node[':consttype']
        if node['tag'] == 'FUNCEXPR' and node[':funcid'] == '1746':
            return node[':funcresulttype']
        if node['tag'] == 'COERCEVIAIO':
            cast = node[':arg']
            assert cast['tag'] == 'RELABELTYPE' and cast[':resulttype'] == '2205'
            var = cast[':arg']
            assert var['tag'] == 'VAR' and (var[':varattno'], var[':vartype']) == ('-6','26')
            assert node[':resulttype'] == '25' and node[':resultcollid'] == '100'
            referenced.append(-6)
            return '25'
        var = node
        if node['tag'] == 'FUNCEXPR':
            var, = node[':args']
            assert node[':funcid'] in ('1317', '1381', '3179')
        assert var['tag'] == 'VAR'
        referenced.append(int(var[':varattno']))
        return node[':funcresulttype'] if node['tag'] == 'FUNCEXPR' else var[':vartype']

    def walk(expr):
        if expr['tag'] == 'VAR':
            assert operand(expr) == '16'
            return prefix_expr(expr, None)
        if expr['tag'] == 'BOOLEXPR':
            args = expr[':args']
            if expr[':boolop'] == 'not':
                arg, = args
                return ['not'] + walk(arg)
            assert expr[':boolop'] in ('and', 'or') and len(args) >= 2
            return [expr[':boolop'], str(len(args))] + sum((walk(arg) for arg in args), [])
        if expr['tag'] == 'BOOLEANTEST':
            code = int(expr[':booltesttype'])
            assert 0 <= code <= 5 and expr[':arg']['tag'] == 'VAR'
            value = ('true', 'false', 'unknown')[code // 2]
            return ['is-not' if code % 2 else 'is', value] + walk(expr[':arg'])
        if expr['tag'] == 'NULLTEST':
            var = expr[':arg']
            assert expr[':argisrow'] == 'false' and var['tag'] == 'VAR' and var[':varno'] == '1'
            operand(var)
            return ['null-test', {'0': 'null', '1': 'not-null'}[expr[':nulltesttype']], var[':varattno']]
        if expr['tag'] == 'OPEXPR':
            left, right = expr[':args']
            tag, operators = CHECK_OPERATORS[operand(left), operand(right)]
            assert operators[int(expr[':opno'])] == int(expr[':opfuncid'])
            assert expr[':opresulttype'] == '16' and expr[':opretset'] == 'false'
            assert expr[':opcollid'] == '0' and expr[':inputcollid'] == ('100' if tag == 'text-compare' else '0')
            lhs = ['oid-regclass-text', '-6'] if left['tag'] == 'COERCEVIAIO' else prefix_expr(left, None)
            rhs = numeric_float8(right) if tag == 'float8-compare' else prefix_expr(right, None)
            return [tag, expr[':opno']] + lhs + rhs
        assert expr['tag'] == 'CONST' and expr[':consttype'] == '16' and expr[':constisnull'] == 'false'
        return ['bool', 'false' if bytes.fromhex(expr[':constvalue'])[0] == 0 else 'true']

    definition = walk(expression_nodes(item['check']))
    assert list(dict.fromkeys(referenced)) == (item['keys'] or []), item
    return definition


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
            check_supporting_index(row, table, item)
            value['definition'] = [row['columns'][i-1][0] for i in item['keys']]
        elif item['kind']=='c':
            value['definition'] = check_condition(item)
        elif item['kind']=='x':
            definition = [item['method']]
            exprs = iter(expression_nodes(item['expressions']) if item['expressions'] else [])
            for i,op in zip(item['keys'],item['operators'],strict=True):
                operator = {96:'=', 500:'&&', 1513:'&&', 3882:'=', 3888:'&&'}[op]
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
            if len(item['indexAttributes']) > item['keyCount']:
                definition += ['include'] + list(map(str, item['indexAttributes'][item['keyCount']:]))
            assert item['keys'] == item['indexAttributes'][:item['keyCount']]
            classes = {96: ['int4_ops',23], 500: ['box_ops',603], 1513: ['circle_ops',718],
                       3882: ['range_ops',3831], 3888: ['range_ops',3831]}
            assert item['indexClasses'] == [classes[oid] for oid in item['operators']]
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
    assert {name for name, data in observed.items() if data[3]} == {
        attr['column'] for attr in expected['attributes'] if attr['generated']}
    for setting in expected['attributes']:
        storage, compression, identity, generated, expr = observed[setting['column']]
        if setting['storage'] is not None:
            assert storage == setting['storage']
        assert compression == (setting['compression'] or '') and identity == (setting['identity'] or '')
        if setting['generated']:
            assert generated == 's'
            node = expression_nodes(expr)
            if node['tag'] == 'VAR':
                dest_type = next(c[1] for c in row['columns'] if c[0] == setting['column'])
                assert node[':vartype'] == {'integer': '23', 'character varying': '1043'}[dest_type]
                assert node[':vartypmod'] == '-1'
            if setting['generated'] == ['tableoid-self'] or setting['generated'][:1] == ['tableoid-oid']:
                assert node['tag'] == 'OPEXPR' and node[':opno'] == '607' and node[':opfuncid'] == '184'
                var, relabel = node[':args']
                assert var['tag'] == 'VAR' and var[':varattno'] == '-6' and var[':vartype'] == '26'
                assert relabel['tag'] == 'RELABELTYPE' and relabel[':resulttype'] == '26'
                const = relabel[':arg']
                assert const['tag'] == 'CONST' and const[':consttype'] == '2205'
                expected_oid = row['relOid']
                if setting['generated'][0] == 'tableoid-oid':
                    _, spelling = setting['generated']
                    expected_oid = int(spelling)
                assert int.from_bytes(bytes.fromhex(const[':constvalue'])[:4], sys.byteorder) == expected_oid
            else:
                assert prefix_expr(node, row['rowType']) == setting['generated']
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
    # format_type spells SQL CHAR(n) as character(n). Preserve both the
    # declared width and PostgreSQL's distinct quoted internal "char" type.
    t=re.sub(r'^char\(', 'character(', t)
    # PostgreSQL preserves the VARBIT width under the BIT VARYING spelling.
    t=re.sub(r'^"varbit"(?=\(|$)', 'bit varying', t)
    if t.endswith("[]"):
        return normalized(t[:-2]) + "[]"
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
            label = entry['collation']
            if label.startswith('custom:'):
                env, = [e for e in catalog['collations']['entries'] if e['id'] == label]
                assert env['schema'] == 'pg_catalog' and env.get('deterministic', True)
                label = env['name']
            assert r['columnCollations'].get(entry['column']) == label, (entry,r)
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
        ("CREATE TABLE pg_temp.implicit_temporary()",setup,'valid','00000'),
        ("CREATE TEMP TABLE pg_temp.direct_temporary()",setup,'valid','00000'),
        ("CREATE UNLOGGED TABLE pg_temp.conflicting()",setup,'invalid','42P16')]
    for sql,initial,status,code in controls:
        schema,native,rows,after=observe(db,sql,initial)
        path.write_text(json.dumps(schema))
        result=contract(binary,path,sql)
        assert native==code and result['status']==status,(sql,native,result)
        if status=='invalid':
            assert result['refutation']==('postgresql-raw-action' if raw_partition_error(sql) else 'table-storage-derivation') and result['diagnostic']['code']=='postgresql.'+code
        if status=='valid':
            if 'pg_temp.' in sql:
                assert not result['catalogUnchanged']
                # The existing table in setup is outside the stored registry.
                created, = result['outputCatalog']['tableStorage']['stored']
                assert created['persistence'] == 't' and created['id'][0] == schema['tableStorage']['tempSchema']
                assert created['id'] in after['relations']
                formal = result['outputCatalog']['tableNamespace']
                assert all(sorted(formal[key]) == sorted(value) if key in ('relations','types') else
                           formal[key] == value for key, value in after.items())
            else:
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
        assert result['profile']=='sqlean-pg16-table-storage-v0.1' and result['externalConditions'],(mutation,result)
        if code=='428C9':
            assert result['status']=='invalid' and result['diagnostic']['code']=='postgresql.428C9'
            assert result['refutation']=='table-identity-derivation' and 'outputCatalog' not in result
        elif mutation.startswith(('INSERT','DELETE')):
            assert result['status']=='valid' and result['catalogUnchanged']
            assert result['identityDefaults']==([['id']] if mutation.startswith('INSERT') else [])
        else:
            assert result['status']=='valid' and not result['catalogUnchanged']
            if mutation.startswith('DROP TABLE'):
                assert result['outputCatalog']==before
            else:
                table,=result['outputCatalog']['tables']
                item,=result['outputCatalog']['tableStorage']['stored']
                assert [c['name'] for c in table['columns']]==['note']
                assert not item['properties']['sequences'] and not item['properties']['attributes']
                assert ['ddl','ids_id_seq'] not in result['outputCatalog']['tableNamespace']['relations']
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
                render=typed(binary,sql,['--postgres'])
                if render.returncode:
                    schema,native,relations,after=observe(db,sql)
                else:
                    spelling=render.stdout.strip()
                    (schema,native,relations,after),printed=observe_pair(db,sql,spelling)
                path.write_text(json.dumps(schema))
                report=contract(binary,path,sql)
                status=report['status'] if report else 'parse_error'
                row={'id':r['id'],'cohort':cohort,'sha256':digest,'native_sqlstate':native,'status':status}
                if status=='valid':
                    assert native=='00000' and report['evidence']=='declarative-derivation',(r['id'],native,report)
                    compare(report['outputCatalog'],relations,after)
                if status=='invalid':
                    assert report['refutation']==('postgresql-raw-action' if raw_partition_error(sql) else 'table-storage-derivation') and report['diagnostic']['code']=='postgresql.'+native,(r['id'],native,report)
                if status in ('valid','invalid'):
                    assert not render.returncode, (r['id'],render.stderr)
                    again=contract(binary,path,spelling)
                    assert again==report,(r['id'],again,report)
                    s,state,rels,ns=printed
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
