#!/usr/bin/env python3
"""Compare complete stock relation descriptors and read-only Parse/Describe results."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from application_system_catalog import pg_system_metadata
from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE, ROOT
from check_initial_standalone_calls_cli import compare as compare_call
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

MODULE = ROOT / 'SQLean/InitialCatalog/SystemRelations.lean'
PROFILE = 'sqlean-pg16-initial-relations-v0.1'
REGISTERED = ('pg_class', 'pg_namespace', 'pg_stat_activity')
SCALARS = {
    16: '.bool', 17: '.bytea', 18: '.catalogAtom .internalChar', 19: '.name', 20: '.int64', 21: '.smallInt',
    22: '.catalogAtom .int2vector', 23: '.int32', 24: '.catalogAtom .regproc', 25: '.text',
    26: '.catalogAtom .oid', 28: '.catalogAtom .xid',
    30: '.catalogAtom .oidvector', 194: '.catalogAtom .nodeTree', 700: '.real',
    701: '.doublePrecision', 869: '.catalogAtom .inet', 1000: '.array .bool',
    1002: '.array (.catalogAtom .internalChar)', 1003: '.array .name',
    1005: '.array .smallInt', 1009: '.array .text', 1021: '.array .real', 1022: '.array .doublePrecision',
    1028: '.array (.catalogAtom .oid)', 1034: '.array (.catalogAtom .aclitem)', 1184: '.timestampTZ []',
    1186: '.interval []', 1700: '.numeric []', 2206: '.catalogAtom .regtype',
    2277: '.catalogAtom .anyarray', 3361: '.catalogAtom .pgNdistinct',
    3402: '.catalogAtom .pgDependencies', 5017: '.catalogAtom .pgMcvList',
    10028: '.array (.catalogAtom .pgStatistic)',
    2211: '.array (.catalogAtom .regtype)', 3220: '.catalogAtom .pgLsn', 5069: '.catalogAtom .xid8',
}
COLLATIONS = {None: 'none', 'C': 'some .c', 'default': 'some .databaseDefault'}


def descriptors(conn):
    require(conn.info.server_version == 160015 and conn.execute("SHOW transaction_read_only").fetchone() == ('on',),
            "expected a read-only connection to PostgreSQL 16.15")
    rows = conn.execute("""
        SELECT r.relname, r.relkind, pg_table_is_visible(r.oid), a.attnum, a.attname,
               t.typnamespace::regnamespace::text, t.typname, a.atttypid, a.atttypmod,
               NOT a.attnotnull, c.collnamespace::regnamespace::text, c.collname
          FROM pg_catalog.pg_class r JOIN pg_catalog.pg_attribute a ON a.attrelid = r.oid
          JOIN pg_catalog.pg_type t ON t.oid = a.atttypid
          LEFT JOIN pg_catalog.pg_collation c ON c.oid = a.attcollation
         WHERE r.relnamespace = 'pg_catalog'::regnamespace AND r.relkind IN ('r', 'v')
           AND a.attnum > 0 AND NOT a.attisdropped
         ORDER BY r.relname COLLATE "C", a.attnum""").fetchall()
    require(all(row[7] in SCALARS for row in rows), 'unrepresented catalog field type')
    require(conn.execute("""
        SELECT t.typtype, t.typelem, e.typname
          FROM pg_type t JOIN pg_type e ON t.typelem=e.oid
         WHERE t.oid=10028 AND e.typnamespace='pg_catalog'::regnamespace
    """).fetchall() == [('b', 10029, 'pg_statistic')], 'statistics array type')
    result = {}
    for name, kind, visible, number, column, ns, typ, oid, mod, nullable, coll_ns, collation in rows:
        if name in REGISTERED:
            continue
        tag, fields = result.setdefault(name, (kind, []))
        require(kind == tag and kind in ('r', 'v') and visible and number == len(fields) + 1, (name, column))
        require(ns == 'pg_catalog' and mod == -1 and coll_ns in (None, 'pg_catalog'), (name, column))
        fields.append(f'⟨"{column}", "{typ}", {oid}, {SCALARS[oid]}, {json.dumps(nullable)}, {COLLATIONS[collation]}⟩')
    return result


INFO_DOMAINS = {
    'sql_identifier': (19, -1, '.name'),
    'character_data': (1043, -1, '.varchar []'),
    'yes_or_no': (1043, 7, '.varchar [3]'),
    'cardinal_number': (23, -1, '.int32'),
    'time_stamp': (1184, 2, '.timestampTZ [2]'),
}


def information_descriptors(conn):
    rows = conn.execute("""
        SELECT r.relname, r.relkind, pg_table_is_visible(r.oid), a.attnum, a.attname,
               t.typnamespace::regnamespace::text, t.typname, t.oid, t.typtype, t.typbasetype, t.typtypmod,
               a.atttypmod, NOT a.attnotnull, c.collnamespace::regnamespace::text, c.collname
          FROM pg_catalog.pg_class r JOIN pg_catalog.pg_attribute a ON a.attrelid=r.oid
          JOIN pg_catalog.pg_type t ON t.oid=a.atttypid
          LEFT JOIN pg_catalog.pg_collation c ON c.oid=a.attcollation
         WHERE r.relnamespace='information_schema'::regnamespace AND r.relkind IN ('r','v')
           AND a.attnum>0 AND NOT a.attisdropped
         ORDER BY r.relname COLLATE "C", a.attnum""").fetchall()
    result, domains = {}, {}
    for name, kind, visible, number, column, ns, typ, oid, tag, base, tmod, mod, nullable, coll_ns, coll in rows:
        k, fields = result.setdefault(name, (kind, []))
        require(k == kind and not visible and number == len(fields) + 1, (name, column))
        require(mod == -1 and coll_ns in (None, 'pg_catalog'), (name, column))
        if tag == 'd':
            b, m, atom = INFO_DOMAINS[typ]
            require(ns == 'information_schema' and (base, tmod) == (b, m), (name, column, typ))
        else:
            require(tag == 'b' and ns == 'pg_catalog', (name, column, typ))
            atom = SCALARS[oid]
        fields.append(f'⟨"{column}", "{typ}", {oid}, {atom}, {json.dumps(nullable)}, {COLLATIONS[coll]}⟩')
        domains.setdefault(name, []).append((typ if tag == 'd' else None, nullable, coll))
    return result, domains


def render(result, part='part', name_list='descriptors'):
    rows = []
    for name, (kind, fields) in result.items():
        rows.append(f'⟨"{name}", "{kind}", [\n    ' + ',\n    '.join(fields) + ']⟩')
    # Keep the generated Lean declarations small enough for elaboration.
    parts = []
    for start in range(0, len(rows), 12):
        fields = ',\n   '.join(rows[start:start + 12])
        parts.append(f'private def {part}{len(parts)} : List Descriptor :=\n  [{fields}]')
    names = ', '.join(f'{part}{i}' for i in range(len(parts)))
    parts.append(f'def {name_list} : List Descriptor :=\n  [{names}].flatten')
    return '\n\n'.join(parts)


def typed(binary, queries, schema=None):
    args = [binary, '--postgres-typed'] + (['--schema', schema] if schema else [])
    output = []
    for start in range(0, len(queries), 12):
        batch = queries[start:start + 12]
        sql = ';\n'.join(q.strip().rstrip(';') for q in batch) + ';'
        response = subprocess.run(args, input=sql, text=True, capture_output=True, timeout=60, check=True)
        rows = json.loads(response.stdout)['statements']
        require(len(rows) == len(batch), ('wrong query count', batch))
        output.extend((row['static'], row['canonical']) for row in rows)
    return output


def compare(conn, cache, binary, queries, explicit, profile=PROFILE):
    from check_catalog_projection_cli import PROFILE as PROJECTION, inspect
    originals = typed(binary, queries)
    rendered = typed(binary, [canonical for _, canonical in originals])
    with_schema = typed(binary, queries, explicit)
    for query, (result, canonical), (reply, _), (bound, _) in zip(
            queries, originals, rendered, with_schema, strict=True):
        require(reply == result and reply['status'] == 'valid' and reply['profile'] == profile, (query, result, reply))
        if query in STOCK_PROJECTIONS:
            # A supplied environment must use the separate stock-signature
            # rule. Its result columns conservatively permit null values.
            require(bound['profile'] == 'sqlean-pg16-select-obligations-v0.1' and
                    bound['status'] == 'valid' and bound['evidence'] == 'declarative-derivation' and
                    bound.get('procedureOid') == STOCK_PROJECTIONS[query] and
                    bound['catalogUnchanged'] is True and bound['externalConditions'] and
                    bound['outputColumns'] == [dict(c, nullable=True) for c in reply['outputColumns']] and
                    bound['outputCollations'] == reply['outputCollations'], (query, bound, reply))
            require(typed(binary, [canonical], explicit) == [(bound, canonical)], (query, bound))
        elif query in (LOOKUP_RESULTS[0], CATALOG_RESULTS[3]):
            rule = 'checked-inputs' if query == LOOKUP_RESULTS[0] else 'catalog-columns'
            require(bound['status'] == 'valid' and bound['externalConditions'] and bound['catalogUnchanged'] and
                    bound['tableSourceLookup'] == dict(name=None, priorReason='table_function_descriptor',
                                                       rule=rule, sqlstate=None) and
                    bound['outputColumns'] == reply['outputColumns'] and
                    bound['outputCollations'] == reply['outputCollations'] and
                    typed(binary, [canonical], explicit) == [(bound, canonical)], (query, bound, reply))
        elif query == LOOKUP_RESULTS[3]:
            require(bound['status'] == 'valid' and bound['catalogUnchanged'] and bound['externalConditions']
                    and bound['expressionResolution']['rule'] == 'lookup-inputs'
                    and bound['outputColumns'] == reply['outputColumns']
                    and bound['outputCollations'] == reply['outputCollations']
                    and typed(binary, [canonical], explicit) == [(bound, canonical)], (query, bound, reply))
        elif 'systemSource' in bound:
            from check_system_sources_cli import descriptor
            require(bound['status'] == 'valid' and bound['catalogUnchanged'] and bound['externalConditions'] and
                    bound['systemSource']['relations'] and bound['systemSource']['sqlstate'] is None and
                    all(bound.get(k) == reply.get(k) for k in ('outputColumns', 'outputCollations', 'sqlOutputTypes')) and
                    typed(binary, [canonical], explicit) == [(bound, canonical)], (query, bound, reply))
            for r in bound['systemSource']['relations']:
                descriptor(conn, r)
        elif 'standaloneCalls' in bound:
            compare_call(bound, observe(conn, query, cache))
            require(bound['outputColumns'] == reply['outputColumns']
                    and bound['outputCollations'] == reply['outputCollations']
                    and typed(binary, [canonical], explicit) == [(bound, canonical)], (query, bound, reply))
        elif bound['profile'] == PROJECTION:
            inspect(bound)
            require(bound['outputColumns'] == reply['outputColumns'] and
                    bound['outputCollations'] == reply['outputCollations'] and
                    typed(binary, [canonical], explicit) == [(bound, canonical)], (query, bound, reply))
        else:
            require(bound['status'] != 'valid', ('explicit catalog reached bootstrap', query))
        for sql in (query, canonical):
            native = observe(conn, sql, cache)
            require(native['status'] == 'described' and not native['parameters'], (sql, native))
            fields = reply['outputColumns']
            require(len(native['columns']) == len(fields) and all(
                c['name'] == name and same_type(c['type'], ty)
                for c, (name, ty) in zip(fields, native['columns'])), (sql, fields, native))
    return [result for result, _ in originals]


REJECTIONS = [
    ("SELECT oid FROM pg_class WHERE oid=ANY(ARRAY['no_table','pg_class']::regclass[])", '42P01'),
    ("SELECT oid FROM pg_type WHERE oid IN (SELECT relid FROM pg_partition_tree('no_table'))", '42P01'),
    ("SELECT no_such_function((SELECT oid FROM pg_type WHERE typname='int4'))", '42883'),
    ("SELECT oid FROM pg_class WHERE oid=(SELECT oid FROM pg_type WHERE oid='missing_name'::regtype)", '42704'),
    ("SELECT oid FROM pg_class a WHERE NOT EXISTS (SELECT 1 FROM pg_class b WHERE "
     "b.oid=a.oid AND b.oid='no_table'::regclass)", '42P01'),
    ("SELECT attname FROM pg_attribute WHERE attrelid::regclass IN ('missing_table','pg_class')", '42P01'),
    ("SELECT typname FROM pg_type WHERE oid='missing_type[]'::regtype", '42704'),
    ("SELECT typname FROM pg_type WHERE typname COLLATE no_collation='x'", '42704'),
    ("SELECT no_such_fn(stavalues1) FROM pg_statistic", '42883'),
    ("SELECT DISTINCT ON (missing_col) * FROM pg_stats", '42703'),
    ("SELECT attnum, attmissingval FROM pg_attribute WHERE attrelid='no_table'::regclass", '42P01'),
    ("SELECT * FROM pg_stats WHERE missing = 'x'", '42703'),
    ("SELECT starelid::regclass FROM pg_statistic WHERE starelid IN ('no_table'::regclass)", '42P01'),
    ("SELECT conname FROM pg_constraint WHERE conrelid='no_table'::regclass", '42P01'),
    ("SELECT count(*) FROM pg_trigger WHERE tgrelid='not_there'::regclass AND tgname='test'", '42P01'),
    ("SELECT indexrelid::regclass FROM pg_index WHERE indrelid='no_table'::regclass", '42P01'),
    ("SELECT pg_get_triggerdef(oid,true) FROM pg_trigger WHERE tgrelid='no_table'::regclass", '42P01'),
    ("SELECT pg_get_indexdef(i.indexrelid) FROM pg_index i JOIN pg_class c ON i.indexrelid=c.oid "
     "WHERE i.indrelid='no_table'::regclass", '42P01'),
    ("SELECT pg_describe_object(classid,objid,objsubid) FROM pg_depend "
     "WHERE classid='pg_class'::regclass AND objid='no_table'::regclass", '42P01'),
    ("SELECT member::regrole FROM pg_auth_members WHERE roleid='no_such_member'::regrole", '42704'),
    ("SELECT enumlabel FROM pg_enum WHERE enumtypid='missing_type'::regtype", '42704'),
    ("SELECT proname FROM pg_proc WHERE oid IN ('no_function'::regproc, 'abs'::regproc)", '42883'),
    ("SELECT * FROM pg_database WHERE missing = pg_database.datname", '42703'),
    ("SELECT * FROM pg_database WHERE pg_database.datname = missing", '42703'),
    ("SELECT missing FROM pg_database WHERE oid='no_table'::regclass", '42703'),
    ("SELECT 'no_table'::regclass, missing FROM pg_database", '42P01'),
    ("SELECT datname FROM pg_database WHERE missing = 'no_table'::regclass", '42703'),
]
# Unknown or failing earlier expressions must prevent a later lookup from
# supplying the diagnostic. Numeric inputs, keywords and whole rows need
# distinct judgments, not negative decisions from this registry.
BOUNDARIES = [
    ("SELECT oid FROM pg_class a WHERE NOT EXISTS (SELECT 1 FROM pg_type t WHERE t.oid=a.oid)", '00000'),
    ("SELECT 'pg_catalog.int4[]'::regtype FROM pg_type", '00000'),
    ("SELECT 'pg_catalog.float8'::regtype FROM pg_type", '00000'),
    ("SELECT attrelid::regclass FROM pg_attribute WHERE attname='x' ORDER BY 1", '00000'),
    ("SELECT DISTINCT ON (pg_stats) * FROM pg_stats", '42883'),
    ("SELECT attrelid FROM pg_attribute WHERE attrelid::regclass IN ('unknown_table',missing)", '42703'),
    ("SELECT attmissingval IS NULL FROM pg_attribute", '00000'),
    ("SELECT 'int'::regtype FROM pg_type", '00000'),
    ("SELECT 'integer'::regtype FROM pg_type", '00000'),
    ("SELECT 'pg_class'::regclass FROM pg_type", '00000'),
    ("SELECT '12345'::regclass FROM pg_type", '00000'),
    ("SELECT 'sqlean_test'::regrole FROM pg_type", '00000'),
    ("SELECT pg_database FROM pg_database", '00000'),
    ("SELECT xmin FROM pg_database", '00000'),
    ("SELECT 'bad'::int FROM pg_database WHERE oid='no_table'::regclass", '22P02'),
    ("SELECT 'no_table'::regclass FROM pg_database x JOIN pg_roles y ON x.bad=y.oid", '42703'),
]


# These queries (including the volatile void-returning function) only
# enter the Parse/Describe protocol. Do not bind or execute them.
ADDRESS_ROUNDTRIP = """WITH src(k,n,a) AS (VALUES ('table','{a, b}'::text[],'{}'::text[]), ('index','{q}','{}'))
SELECT (pg_identify_object(l.classid,l.objid,l.objsubid)).*,
ROW(pg_identify_object(l.classid,l.objid,l.objsubid)) = ROW(pg_identify_object(r.classid,r.objid,r.objsubid)) AS ok
FROM src, pg_get_object_address(k,n,a) l,
pg_identify_object_as_address(classid,objid,objsubid) x (key,ns,a),
pg_get_object_address(key,ns,x.a) r ORDER BY l.classid"""

LOOKUP_RESULTS = [
    ADDRESS_ROUNDTRIP,
    "select pg_get_function_arg_default('pg_type'::regclass,2) as def",
    "select pg_stat_reset_single_table_counters('pg_class'::regclass) AS cnt",
    "with src(a,b,c) as (values ('pg_class'::regclass,0,1),('pg_type'::regclass,'pg_enum'::regclass,0)) select row(pg_identify_object(src.a,src.b,src.c)) as i, pg_describe_object(src.a,src.b,src.c) as d from src order by src.a",
]

CATALOG_RESULTS = [
    "SELECT '(-2147483648,0)'::tid AS min_block, '(4294967295,65535)'::tid AS max_block",
    "SELECT pg_catalog.pg_my_temp_schema()::regnamespace AS temp_id",
    """SELECT '"sqlean_test"=r*/"sqlean_test"'::aclitem AS access""",
    "SELECT classid::regclass, (SELECT parname FROM pg_parameter_acl WHERE oid=a.objid) AS p "
    "FROM pg_get_object_address('parameter ACL', '{work_mem}', '{}') a",
    "SELECT json_build_object('a',array[1,2]::int[],'b',(SELECT row_to_json(x) FROM "
    "(SELECT oid::regclass AS r, relkind FROM pg_class) x))",
    "SELECT label, attname FROM (SELECT relname::information_schema.sql_identifier AS label, * FROM "
    "(SELECT * FROM pg_class) p) d RIGHT JOIN pg_attribute a ON a.attrelid=d.oid WHERE attnum=1",
    "WITH x AS (SELECT proname,proowner,procost::numeric,pronargs,array_to_string(proargnames,',') AS args "
    "FROM pg_proc), y AS (SELECT xmlelement(name root,xmlagg(xmlelement(name f,"
    "xmlforest(proname,proowner,procost,pronargs,args)))) AS doc FROM x), "
    "z AS (SELECT xmltable.* FROM y,LATERAL xmltable('/root/f' PASSING doc COLUMNS "
    "proname name,proowner oid,procost float,pronargs int,args text)) "
    "SELECT * FROM z EXCEPT SELECT * FROM x",
]

STOCK_PROJECTIONS = {
    LOOKUP_RESULTS[1]: 3808,   # pg_get_function_arg_default
    LOOKUP_RESULTS[2]: 3776,   # pg_stat_reset_single_table_counters
    CATALOG_RESULTS[0]: None,  # tid literals
    CATALOG_RESULTS[1]: 2854,  # pg_my_temp_schema
}

CATALOG_REJECTIONS = [
    ('select makeaclitem(\'absent"role\'::regrole, \'sqlean_test\'::regrole,\'SELECT\',true)', '42704'),
    ('select point(1,2) <<@@ polygon(circle(point(3,4),6))', '42883'),
    ("with v(x) as (values(x'00'),(x'ff')) select * from (select x::integer::no_type::float4 as f from v offset 0) q", '42704'),
    ("select case 'a'::text when 'a' then array['x'] || enum_range(null::missing_enum)::text[] else array['z'] end", '42704'),
    ("select absent_func(1,(select string_agg(chr(2+(random()*40)::int),'') from generate_series(1,10)),3,5)", '42883'),
    ('select count(*) from (values (point(1,2))) v(p) where exists(select * from missing_box b)', '42P01'),
    ('explain (costs off)\nselect p from\n  (values (box(point(0,0), point(0.5,0.5))),\n          (box(point(0.5,0.5), point(0.75,0.75))),\n          (box(point(0.8,0.8), point(1.0,1.0)))) as v(bb)\ncross join lateral\n  (select p from gist_tbl where p <@ bb order by p <-> bb[0] limit 2) ss', '42P01'),
    ("WITH rand_value AS (SELECT string_agg(fipshash((-i)::text),'') AS val FROM generate_series(1,60) s(i))\nINSERT INTO brintest_3\nSELECT val, val, val, val FROM rand_value", '42883'),
    ("SELECT '(-2147483649,0)'::tid", '22P02'),
    ("SELECT '(4294967296,0)'::tid", '22P02'),
    ("SELECT '(0,-1)'::tid", '22P02'),
    ("SELECT '(0,65536)'::tid", '22P02'),
    ("""SELECT '"sqlean_test"=r*/""'::aclitem""", '22P02'),
    ("""SELECT '"no""role"=r*/""'::aclitem""", '42704'),
    ("SELECT string_to_array('abc'::char(3) COLLATE missing_collation,',')", '42704'),
    ("SELECT absent_pair('a','b' COLLATE \"en-x-icu\")", '42883'),
    ("WITH RECURSIVE names(v) AS (SELECT v FROM (VALUES ('a' COLLATE \"en-x-icu\"),('b')) seeds(v) "
     "UNION ALL SELECT (v||'z') COLLATE \"de-x-icu\" FROM names WHERE length(v)<4) SELECT * FROM names", '42P21'),
    ("SELECT * FROM absent_set((SELECT oid FROM pg_class))", '42883'),
    ("SELECT * FROM pg_depend WHERE objid='==(bool,bool)'::regoperator", '42883'),
    ("SELECT max(mode::no_lock_mode) FROM pg_locks", '42704'),
    ("SELECT d.relid::regclass FROM (SELECT unnest(indkey) AS k, indexrelid FROM pg_index) d", '42703'),
    ("SELECT array_agg(a.attname ORDER BY k.ord) FROM pg_statistic_ext s "
     "CROSS JOIN LATERAL unnest(s.stxkeys::int2[]) WITH ORDINALITY AS k(attnum,ord) "
     "JOIN pg_attribute a ON a.attrelid=s.stxrelid AND a.attnum=k.attnum "
     "WHERE s.stxrelid IN ('absent_table'::regclass)", '42P01'),
    ("WITH q AS (SELECT attname, ARRAY(SELECT t.oid FROM pg_type t "
     "WHERE t.oid=a.atttypid ORDER BY t.oid) AS ids FROM pg_attribute a) "
     "SELECT attname, missing_length(ids) FROM q", '42883'),
]

MISSING_POINT_COORDINATE = 'select count(*) from (values (point(1,no_column))) v(p) where exists(select * from missing_box b)'
CATALOG_BOUNDARIES = [
    (ADDRESS_ROUNDTRIP.replace("key,ns,x.a", "key,ns,a"), "42702"),
    (ADDRESS_ROUNDTRIP.replace("'{q}'", "'{q'"), "22P02"),
    (ADDRESS_ROUNDTRIP.replace("::text[]", ""), "42883"),
    (ADDRESS_ROUNDTRIP.replace("classid,objid,objsubid)", "classid,objid,name)"), "42703"),
    ("select makeaclitem('sqlean_test'::regrole, 'sqlean_test'::regrole,'SELECT',true)", '00000'),
    ('select point(1,2) <@ polygon(circle(point(3,4),6))', '00000'),
    ('select point(1,2) <<@@ polygon(circle(point(3,no_column),6))', '42703'),
    ("with v(x) as (values(x'00'),(x'ff')) select * from (select missing::integer::no_type::float4 as f from v offset 0) q", '42704'),
    ("with v(x) as (values(x'00'),(x'ff')) select * from (select x::integer::int::float4 as f from v offset 0) q", '00000'),
    (MISSING_POINT_COORDINATE, '42703'),
    ("SELECT '(0,0)trailing'::tid", '00000'),
    ("SELECT '(0,)'::tid", '00000'),
    ("SELECT * FROM pg_depend WHERE objid='=(bool,bool)'::regoperator", '00000'),
    ("SELECT missing_column, max(mode::no_lock_mode) FROM pg_locks", '42703'),
    ("SELECT * FROM absent_set((SELECT no_field FROM pg_class))", '42703'),
    ("SELECT max(mode::int) FROM pg_locks", '00000'),
    ("SELECT a.attnum::regclass FROM (SELECT unnest(indkey) AS attnum,indexrelid FROM pg_index) a", '00000'),
]


def registry_controls(conn, cache, binary, explicit):
    text = MODULE.read_text().split('private def typeKeywords : List String :=', 1)[1].split('\n\n', 1)[0]
    require(json.loads(text) == [n for n, in conn.execute(
        'SELECT word FROM pg_get_keywords() ORDER BY word COLLATE "C"')], 'regtype keyword vocabulary')
    functions = {
        'obj_description': ['26', '26 19'], 'pg_describe_object': ['26 26 23'],
        'pg_get_indexdef': ['26', '26 23 16'], 'pg_get_constraintdef': ['26', '26 16'],
        'pg_get_ruledef': ['26', '26 16'], 'pg_get_triggerdef': ['26', '26 16'],
    }
    actual = conn.execute("""
        SELECT proname, proargtypes::text, prorettype, prokind, proretset
        FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname=ANY(%s)
        """, (list(functions),))
    require(sorted(actual) == sorted((key, args, 25, 'f', False)
                                      for key, vals in functions.items() for args in vals),
            'catalog description function overloads')
    unique = json.loads(MODULE.read_text().split('private def uniqueRoutines : List String :=', 1)[1].split('\n\n', 1)[0])
    require(sorted(unique) == sorted(p for p, in conn.execute(
        "SELECT proname FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname=ANY(%s)",
        (unique,))), 'ambiguous regproc input')
    signatures = {
        'pg_get_function_arg_default': (25, ['26 23']), 'pg_stat_reset_single_table_counters': (2278, ['26']),
        'point': (600, ['601', '603', '604', '701 701', '718']),
        'circle': (718, ['600 701', '603', '604']), 'polygon': (604, ['23 718', '602', '603', '718']),
        'chr': (25, ['23']), 'random': (701, ['']),
        'pg_my_temp_schema': (26, ['']), 'pg_get_object_address': (2249, ['25 1009 1009']),
        'json_build_object': (114, ['', '2276']), 'row_to_json': (114, ['2249', '2249 16']),
        'array_to_string': (25, ['2277 25', '2277 25 25']),
        'hash_aclitem': (23, ['1033']), 'hash_aclitem_extended': (20, ['1033 20']),
        'pg_indexam_has_property': (16, ['26 25']), 'pg_index_has_property': (16, ['2205 25']),
        'pg_index_column_has_property': (16, ['2205 23 25']), 'pg_wal_lsn_diff': (1700, ['3220 3220']),
        'pg_get_function_arg_default': (25, ['26 23']), 'pg_stat_reset_single_table_counters': (2278, ['26']),
        'point': (600, ['601', '603', '604', '701 701', '718']),
        'circle': (718, ['600 701', '603', '604']), 'polygon': (604, ['23 718', '602', '603', '718']),
        'chr': (25, ['23']), 'random': (701, ['']),
        'pg_my_temp_schema': (26, ['']), 'pg_char_to_encoding': (23, ['19']),
        'getdatabaseencoding': (19, ['']), 'version': (25, ['']), 'to_json': (114, ['2283']),
        'string_to_array': (1009, ['25 25', '25 25 25']), 'pg_get_object_address': (2249, ['25 1009 1009']),
        'pg_identify_object': (2249, ['26 26 23']), 'pg_identify_object_as_address': (2249, ['26 26 23']),
        'regexp_replace': (25, ['25 25 25', '25 25 25 25', '25 25 25 23', '25 25 25 23 23', '25 25 25 23 23 25']),
        'amvalidate': (16, ['26']), 'array_ndims': (23, ['2277']), 'current_database': (19, ['']),
        'format_type': (25, ['26 23']), 'pg_get_expr': (25, ['194 26', '194 26 16']),
        'pg_get_userbyid': (19, ['26']), 'pg_relation_filenode': (26, ['2205']),
        'pg_filenode_relation': (2205, ['26 26']), 'pg_relation_size': (20, ['2205', '2205 25']),
        'pg_get_statisticsobjdef': (25, ['26']), 'pg_stat_reset_subscription_stats': (2278, ['26']),
        'lo_unlink': (23, ['26']), 'pg_log_backend_memory_contexts': (16, ['23']),
        'shobj_description': (25, ['26 19']), 'pg_statistics_obj_is_visible': (16, ['26']),
        'pg_tablespace_location': (25, ['26']), 'pg_backend_pid': (23, ['']),
        'has_parameter_privilege': (16, ['25 25', '19 25 25', '26 25 25']),
    }
    for function in ('has_table_privilege', 'has_server_privilege', 'has_foreign_data_wrapper_privilege'):
        signatures[function] = 16, ['19 25 25', '19 26 25', '26 25 25', '26 26 25', '25 25', '26 25']
    actual = conn.execute("""
        SELECT proname, proargtypes::text, prorettype, prokind, proretset
        FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname=ANY(%s)
        """, (list(signatures),))
    require(sorted(actual) == sorted((key, args, ret, 'f', False)
                                      for key, (ret, vals) in signatures.items() for args in vals),
            'stock scalar overloads')
    require(conn.execute('''
        SELECT proname, proretset, proallargtypes::text, proargnames::text
          FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace
           AND proname IN ('pg_identify_object', 'pg_identify_object_as_address', 'pg_mcv_list_items')
         ORDER BY proname COLLATE "C"
    ''').fetchall() == [
        ('pg_identify_object', False, '{26,26,23,25,25,25,25}', '{classid,objid,objsubid,type,schema,name,identity}'),
        ('pg_identify_object_as_address', False, '{26,26,23,25,1009,1009}',
         '{classid,objid,objsubid,type,object_names,object_args}'),
        ('pg_mcv_list_items', True, '{5017,23,1009,1000,701,701}', '{mcv_list,index,values,nulls,frequency,base_frequency}'),
    ], 'catalog range function result descriptors')
    require(sorted(conn.execute('''
        SELECT proname, proargtypes::text, prorettype, prokind, proretset FROM pg_proc
        WHERE pronamespace='pg_catalog'::regnamespace AND
          ((proname IN ('max','min') AND proargtypes='2277'::oidvector)
            OR proname IN ('pg_partition_tree','pg_tablespace_databases'))
    ''')) == [
        ('max', '2277', 2277, 'a', False), ('min', '2277', 2277, 'a', False),
        ('pg_partition_tree', '2205', 2249, 'f', True), ('pg_tablespace_databases', '26', 26, 'f', True),
    ], 'catalog set-returning and aggregate signatures')
    require(conn.execute("""
        SELECT proretset, prorettype, proallargtypes::text, proargnames::text FROM pg_proc
        WHERE proname='ts_token_type' AND pronamespace='pg_catalog'::regnamespace
          AND proargtypes='26'::oidvector
    """).fetchall() == [(True, 2249, '{26,23,25,25}', '{parser_oid,tokid,alias,description}')],
            'token list set result')
    # A matching underscore name is only a sufficient array witness in this exact inventory.
    require(not conn.execute('''
        SELECT t.typname FROM pg_type t JOIN pg_type a
          ON t.typnamespace=a.typnamespace AND a.typname='_' || t.typname
        WHERE t.typnamespace='pg_catalog'::regnamespace AND (t.typarray<>a.oid OR a.typelem<>t.oid)
    ''').fetchall(), 'noncanonical array type pair')
    require(conn.execute("""
        SELECT oprname FROM pg_operator
         WHERE oprnamespace='pg_catalog'::regnamespace AND oprleft=16 AND oprright=16
         ORDER BY oprname COLLATE "C"
    """).fetchall() == [(x,) for x in ("<", "<=", "<>", "=", ">", ">=")],
            "stock bool/bool operator identities")
    require(conn.execute("""
        SELECT proallargtypes::text, proargnames::text FROM pg_proc
         WHERE proname='pg_get_object_address' AND pronamespace='pg_catalog'::regnamespace
    """).fetchall() == [('{25,1009,1009,26,26,23}', '{type,object_names,object_args,classid,objid,objsubid}')],
            'object address result schema')
    compare(conn, cache, binary, LOOKUP_RESULTS, explicit, 'sqlean-pg16-initial-lookup-inputs-v0.1')
    outputs = compare(conn, cache, binary, CATALOG_RESULTS, explicit)
    require(outputs[-2]['sqlOutputTypes'] == ['information_schema.sql_identifier', 'name'] and
            outputs[-2]['outputCollations'] == ['C', 'C'] and
            [c['nullable'] for c in outputs[-2]['outputColumns']] == [True, False],
            'derived domain through an outer join')
    require(outputs[-1]['outputCollations'] == ['C', None, None, None, 'C'],
            'XMLTABLE set comparison preserves non-default catalog collations')
    cases = REJECTIONS + CATALOG_REJECTIONS + BOUNDARIES + CATALOG_BOUNDARIES
    queries = [sql for sql, _ in cases]
    source = typed(binary, queries)
    rendered = typed(binary, [canonical for _, canonical in source])
    supplied = typed(binary, queries, explicit)
    for (sql, code), (result, canonical), (replay, _), (bound, _) in zip(
            cases, source, rendered, supplied, strict=True):
        require(result == replay, (sql, canonical, result, replay))
        for text in (sql, canonical):
            observed = observe(conn, text, cache)
            require(observed.get('sqlstate', '00000') == code, (text, observed, code))
        diagnostic = result.get('diagnostic', {}).get('code')
        if (sql, code) in REJECTIONS + CATALOG_REJECTIONS:
            require(result['status'] == 'invalid' and diagnostic == 'postgresql.' + code, (sql, result))
            if sql in (REJECTIONS[0][0], REJECTIONS[3][0]):
                require(bound['status'] == 'invalid' and bound['diagnostic']['code'] == diagnostic and
                        bound['systemSource']['rule'] == 'binding' and bound['externalConditions'] and
                        typed(binary, [canonical], explicit) == [(bound, canonical)], (sql, bound))
            elif sql in {CATALOG_REJECTIONS[i][0] for i in (1, 2, 3, 4, 7, 8, 10, 12, 13, 15, 17)}:
                require(bound['status'] == 'invalid' and bound['diagnostic']['code'] == diagnostic
                        and bound['expressionResolution']['sqlstate'] == code and bound['externalConditions']
                        and typed(binary, [canonical], explicit) == [(bound, canonical)], (sql, bound))
            elif 'standaloneCalls' in bound:
                compare_call(bound, observed)
                require(bound['diagnostic']['code'] == diagnostic and
                        typed(binary, [canonical], explicit) == [(bound, canonical)], (sql, bound))
            elif sql == CATALOG_REJECTIONS[0][0]:
                # An unquoted embedded double quote is part of the role
                # spelling here. Only a complete role inventory rules it out.
                from check_stock_query_analysis_cli import compare as compare_query
                compare_query(bound, 'cast_type', dict(occurrence=sql, sqlstate=code, fields=[]))
                require(bound['queryAnalysis']['rule'] == 'registry-input' and
                        typed(binary, [canonical], explicit) == [(bound, canonical)], (sql, bound))
                richer = explicit.with_name('richer.json')
                richer.write_text('{"tables":[],"rawModeVariables":["v"]}')
                for fallback, _ in typed(binary, [sql, canonical], richer):
                    require(fallback['status'] == 'unsupported' and 'queryAnalysis' not in fallback
                            and fallback['diagnostic'] == bound['priorDiagnostic'], fallback)
            elif sql == CATALOG_REJECTIONS[6][0]:
                require(bound['status'] == 'invalid' and bound['diagnostic']['code'] == diagnostic and
                        bound['querySource'] == dict(lookup='relation', name='gist_tbl',
                                                    priorReason='function_signature', sqlstate='42P01') and
                        typed(binary, [canonical], explicit) == [(bound, canonical)], (sql, bound))
            elif sql in (CATALOG_REJECTIONS[9][0], CATALOG_REJECTIONS[11][0]):
                require(bound['status'] == 'invalid' and bound['diagnostic']['code'] == diagnostic and
                        bound['profile'] == 'sqlean-pg16-type-bindings-v0.1' and bound['externalConditions'] and
                        typed(binary, [canonical], explicit) == [(bound, canonical)], (sql, bound))
            else:
                require(bound.get('diagnostic', {}).get('code') != diagnostic, (sql, bound))
        elif sql == MISSING_POINT_COORDINATE:
            # The input VALUES row has no namespace for no_column. The
            # aggregate checker rejects it before reaching the absent table.
            require(code == '42703' and result['status'] == 'invalid' and
                    result['profile'] == 'sqlean-pg16-aggregate-v0.1' and diagnostic == 'column_binding'
                    and 'no_column' in result['diagnostic']['message'] and bound == result, (sql, result, bound))
        elif (sql, code) in CATALOG_BOUNDARIES and code != '00000':
            require(result['status'] == 'unsupported' or diagnostic == 'postgresql.' + code, (sql, result))
        elif code == '00000':
            require(result['status'] != 'invalid', (sql, result))
        else:
            require(diagnostic != 'postgresql.42P01', ('later registry failure masked an earlier error', sql, result))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--local-bin', type=Path, required=True)
    parser.add_argument('--binary', type=Path, default=EXE)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as tmp:
        path = Path(tmp) / 'explicit.json'
        path.write_text('{"tables":[]}')
        stock = pg_system_metadata(pg)
        require(tuple(stock['visible']) == REGISTERED and
                stock['builtinNamespace'], stock)
        with psycopg.connect(host=pg[pg.index('-h')+1], user=pg[pg.index('-U')+1], dbname='postgres',
                             options='-c default_transaction_read_only=on', autocommit=True) as conn:
            observed = descriptors(conn)
            source = MODULE.read_text()
            info, domains = information_descriptors(conn)
            inventory = (ROOT / 'SQLean/PgCatalogContract/StockFields.lean').read_text()
            embedded = inventory[inventory.index('private def part0'):inventory.index('\n\nend SQLean.InitialCatalog.SystemRelations')]
            require(render(observed) == embedded, 'system relation descriptor mismatch')
            info_text = source[source.index('private def info0'):source.index('\n\nprivate def Descriptor.table')]
            require(render(info, 'info', 'informationViews') == info_text, 'information_schema descriptor mismatch')
            cache = {}
            registry_controls(conn, cache, args.binary, path)
            stars = {}
            for name in observed:
                # The unqualified read exercises the initial search path. The
                # qualified star and the join must preserve every attribute.
                queries = [
                    f'SELECT * FROM {name}',
                    f'SELECT s.* FROM pg_catalog.{name} AS s',
                    f'SELECT s.* FROM pg_catalog.pg_class AS c CROSS JOIN pg_catalog.{name} AS s',
                ]
                fields = conn.execute("""
                    SELECT NOT a.attnotnull, col.collname FROM pg_attribute a
                    LEFT JOIN pg_collation col ON a.attcollation=col.oid
                    WHERE attrelid=%s::regclass AND attnum>0 AND NOT attisdropped ORDER BY attnum
                """, ('pg_catalog.' + name,)).fetchall()
                stars.update(dict.fromkeys(queries, fields))
            outputs = compare(conn, cache, args.binary, list(stars), path)
            for (query, fields), result in zip(stars.items(), outputs, strict=True):
                require(fields == [(c['nullable'], coll) for c, coll in
                                   zip(result['outputColumns'], result['outputCollations'], strict=True)], query)
            info_stars = {}
            for name, fields in domains.items():
                queries = [
                    f'SELECT * FROM information_schema.{name}',
                    f'SELECT s.* FROM information_schema.{name} AS s',
                    f'SELECT s.* FROM information_schema.views v CROSS JOIN information_schema.{name} AS s',
                ]
                info_stars.update(dict.fromkeys(queries, fields))
            info_outputs = compare(conn, cache, args.binary, list(info_stars), path)
            for (sql, fields), result in zip(info_stars.items(), info_outputs, strict=True):
                require(len(fields) == len(result['sqlOutputTypes']), sql)
                for (domain, nullable, coll), col, label, sqltype in zip(
                        fields, result['outputColumns'], result['outputCollations'], result['sqlOutputTypes'], strict=True):
                    require((nullable, coll) == (col['nullable'], label), (sql, col))
                    if domain:
                        require(sqltype == 'information_schema.' + domain, (sql, domain, sqltype))
                    else:
                        require(sqltype == col['type'], (sql, col, sqltype))
            controls = [
                "SELECT array_agg(indkey), array_agg(indcollation) FROM pg_index",
                'SELECT c.relname, t.spcname FROM pg_class c JOIN pg_tablespace t ON c.reltablespace = t.oid',
                'SELECT count(*) FROM pg_class WHERE relkind = \'i\'',
                'SELECT unnest(reloptions) FROM pg_class WHERE relname = \'sample\'',
                'SELECT n.nspname, r.rolname FROM pg_namespace n JOIN pg_roles r ON n.nspowner = r.oid',
                'SELECT (ts_token_type(cfgparser)).tokid AS n FROM pg_ts_config',
                'SELECT v, hash_aclitem(v)::bit(32) AS a, hash_aclitem_extended(v, 1)::bit(32) AS b '
                'FROM (SELECT DISTINCT relacl[1] FROM pg_class LIMIT 10) x(v)',
                'SELECT oid::regclass, oid::regtype, oid::regrole, oid::regnamespace, oid::regproc, '
                'oid::regprocedure, oid::regoperator, oid::regoper, oid::regcollation, '
                'oid::regconfig, oid::regdictionary FROM pg_type',
                "SELECT 'pg_catalog.float8[]'::regtype, 'cstring[]'::regtype FROM pg_type",
                "SELECT local_lsn <> '7c/123A', pg_wal_lsn_diff(remote_lsn, 'F/10') > 0 "
                "FROM pg_replication_origin_status",
                "SELECT min(histogram_bounds) FROM pg_stats WHERE tablename='x'",
                'SELECT max(most_common_vals) FROM pg_stats',
                'SELECT t.typname FROM pg_type t WHERE NOT EXISTS '
                '(SELECT 1 FROM pg_range r WHERE r.rngtypid=t.oid)',
                'SELECT c.relname FROM pg_class c WHERE c.relnatts != '
                '(SELECT count(*) FROM pg_attribute a WHERE a.attrelid=c.oid AND a.attnum>0)',
                "SELECT oid FROM pg_type WHERE oid <> ALL(ARRAY['regclass','regproc']::regtype[])",
                "SELECT sequence_name FROM information_schema.sequences "
                "WHERE sequence_name ~ ANY(ARRAY['prefix','_seq'])",
                "SELECT a.amname, prop, pg_indexam_has_property(a.oid, prop) "
                "FROM pg_am a, unnest(array['can_order','can_unique']::text[]) WITH ORDINALITY AS u(prop,ord) "
                "ORDER BY a.amname, ord",
                "SELECT pg_relation_size((SELECT reltoastrelid FROM pg_class WHERE oid='pg_proc'::regclass)) > 0",
                "SELECT pg_my_temp_schema()::regnamespace::text, to_json(histogram_bounds) FROM pg_stats",
                'SELECT tableoid, pg_identify_object(tableoid, oid, 0) FROM pg_parameter_acl',
                'SELECT p.* FROM pg_depend, pg_identify_object(classid,objid,objsubid) p',
                'SELECT m.* FROM pg_statistic_ext_data d, pg_mcv_list_items(d.stxdmcv) m',
                'SELECT a.typinput IS DISTINCT FROM b.typinput FROM pg_type a CROSS JOIN pg_type b',
                "SELECT pg_catalog.regexp_replace(pg_tablespace_location(oid),'x','y') FROM pg_tablespace",
                "SELECT has_server_privilege((SELECT oid FROM pg_foreign_server WHERE srvname='s'),'USAGE')",
                "SELECT local_lsn <> '0/0' FROM pg_replication_origin_status",
                'SELECT a.* FROM pg_class c JOIN pg_attribute a ON a.attrelid = c.oid',
                'SELECT d.stxdexpr IS NULL, d.stxdmcv, s.stxname FROM pg_statistic_ext s '
                'LEFT JOIN pg_statistic_ext_data d ON s.oid = d.stxoid',
                "SELECT attrelid::regclass, attname, attmissingval FROM pg_attribute "
                "WHERE attrelid::regclass::text LIKE 'idx%' AND attnum > 0 ORDER BY attrelid::regclass::text COLLATE \"C\"",
                "SELECT attgenerated FROM pg_attribute WHERE attgenerated NOT IN ('','s')",
                "SELECT s.attname, s.most_common_vals FROM pg_stats s WHERE s.tablename = 'stock' ORDER BY 1",
                'SELECT DISTINCT array_ndims(histogram_bounds) FROM pg_stats WHERE histogram_bounds IS NOT NULL',
                "SELECT amname, amvalidate(a.oid) FROM pg_am a WHERE a.oid >= 16384 ORDER BY 1",
                'SELECT t.typname, p.proname FROM pg_type t, pg_proc p '
                "WHERE t.typinput=p.oid AND p.proargtypes[0]='cstring'::regtype AND NOT p.proretset ORDER BY 1",
                "SELECT typname, typsubscript FROM pg_type WHERE typsubscript='array_subscript_handler'::regproc",
                'SELECT DISTINCT typtype, typinput FROM pg_type ORDER BY 2',
                "SELECT pg_get_expr(c.conbin, c.conrelid) AS e FROM pg_constraint c WHERE conname LIKE 'a%'",
                "SELECT pg_describe_object('pg_class'::regclass, t.oid, 0) FROM pg_type t",
                "SELECT has_table_privilege(s.oid,'pg_class','select') FROM "
                "(SELECT oid FROM pg_roles WHERE rolname=current_user) s",
                "SELECT count(*) > 0 AS any_rows FROM pg_stats",
                "SELECT table_name, is_updatable FROM information_schema.views WHERE table_name LIKE 'a%' ORDER BY 1",
                "SELECT routine_name, parameter_name FROM information_schema.parameters "
                "JOIN information_schema.routines USING (specific_schema,specific_name) WHERE routine_schema = 'sample'",
                "SELECT a.routine_name AS n FROM information_schema.routines a JOIN information_schema.parameters b "
                "ON a.specific_name=b.specific_name ORDER BY lower(a.routine_name)",
            ]
            compare(conn, cache, args.binary, controls, path)
            # Character/node tree concatenation is ambiguous. Catalog vectors can
            # select an array overload. pg_node_tree has no array companion.
            failures = [
                ("SELECT length(prosqlbody || 'a') FROM pg_proc", "42725"),
                ("SELECT prokind || prosrc FROM pg_proc", "42725"),
                ("SELECT proargtypes || prosrc FROM pg_proc", "42883"),
                ("SELECT indkey || 'pg_attribute' FROM pg_index", "22P02"),
                ("SELECT ARRAY[adbin] IS NULL FROM pg_attrdef", "42704"),
                ("SELECT ARRAY(SELECT adbin FROM pg_attrdef) IS NULL FROM pg_attrdef", "42704"),
                ("SELECT array_agg(adbin) FROM pg_attrdef", "42704"),
            ]
            for sql, state in failures:
                (result, canonical), = typed(args.binary, [sql])
                (replay, _), = typed(args.binary, [canonical])
                require(result == replay and result["status"] != "valid", (sql, result))
                for text in (sql, canonical):
                    require(observe(conn, text, cache) == {"status": "prepare_error", "sqlstate": state}, text)
            # The collation targets and domains have explicit stock descriptors.
            projected = [
                'SELECT stxdmcv FROM pg_statistic_ext_data ORDER BY stxdmcv COLLATE "C"',
                'SELECT v.is_updatable::oid FROM information_schema.views v',
            ]
            compare(conn, cache, args.binary, projected, path, 'sqlean-pg16-initial-catalog-select-v0.1')
            outside = [
                "SELECT local_lsn < '0/z' FROM pg_replication_origin_status",
                "SELECT pg_wal_lsn_diff(local_lsn, '000000000/ABCDE') FROM pg_replication_origin_status",
                "SELECT 'anyarray[]'::regtype FROM pg_type",
                "SELECT oid FROM pg_type WHERE oid IN (SELECT missing FROM pg_am)",
                "SELECT 1 FROM pg_class c WHERE EXISTS (SELECT 1 FROM pg_am c WHERE c.relname='x')",
                'SELECT tableoid FROM pg_stats',
                'SELECT pg_get_indexdef(oid::regtype::regclass) FROM pg_type',
                'SELECT m.* FROM pg_stats s, pg_mcv_list_items(s.most_common_vals) m',
                'SELECT d.stxdmcv + 1 FROM pg_statistic_ext_data d',
                'SELECT v.* FROM information_schema.views q',
                'SELECT views.* FROM information_schema.views v',
                'SELECT * FROM public.views',
                'SELECT * FROM views',
                'SELECT * FROM pg_attribute a JOIN pg_class c ON a.attmissingval = c.oid',
                'SELECT oid::regtype::regclass FROM pg_type',
                'SELECT stavalues1 IS NULL, * FROM pg_statistic ORDER BY 99',
                'SELECT * FROM information_schema.views ORDER BY 99',
                'SELECT 1::pg_catalog.anyarray FROM pg_statistic',
                'SELECT r.missing FROM pg_class c CROSS JOIN pg_roles r',
                'SELECT oid FROM pg_class c CROSS JOIN pg_tablespace t',
                'SELECT r.* FROM pg_class c CROSS JOIN public.pg_roles r',
            ]
            for query, (result, _) in zip(outside, typed(args.binary, outside), strict=True):
                require(result['status'] != 'valid', query)
    print(f'Checked {len(observed)} complete relations, {sum(len(v) for _, v in observed.values())} live attributes, '
          f'{len(info)} information_schema relations, {sum(len(v) for _, v in info.values())} fields, '
          f'{len(stars) + len(info_stars)} paired stars, {len(controls) + len(projected)} additional queries and {len(outside) + len(failures)} exclusions, '
          f'{len(REJECTIONS)} first errors and {len(BOUNDARIES)} registry controls.')


if __name__ == '__main__':
    main()
