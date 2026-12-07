"""Read immutable boolean functions and plain-key unique indexes from PG16.15.

The predicate decoder only accepts boolean conjunctions of Vars under scalar
NullTest/FuncExpr nodes. An unrecognized node yields an unknown predicate.
"""
import json
import re

FUNCTIONS = """
SELECT coalesce(json_agg(json_build_object('oid',p.oid::int,'id',json_build_object('schema',n.nspname,'name',p.proname),
 'inputs',(SELECT coalesce(json_agg(json_build_object('schema',tn.nspname,'name',t.typname) ORDER BY a.ord),'[]')
   FROM unnest(p.proargtypes) WITH ORDINALITY a(typeoid,ord) JOIN pg_type t ON t.oid=a.typeoid
   JOIN pg_namespace tn ON tn.oid=t.typnamespace),
 'soleQualified',(SELECT count(*)=1 FROM pg_proc other WHERE other.pronamespace=n.oid AND other.proname=p.proname),
 'soleVisible',(SELECT count(*)=1 FROM pg_proc other WHERE other.pronamespace=ANY(current_schemas(true)::regnamespace[]) AND other.proname=p.proname))
 ORDER BY p.oid),'[]') FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace
WHERE n.nspname=current_schema() AND p.prokind='f' AND p.provolatile='i' AND NOT p.proretset
 AND p.prorettype='pg_catalog.bool'::regtype AND p.provariadic=0 AND p.pronargdefaults=0
 AND has_schema_privilege(n.oid,'USAGE') AND has_function_privilege(p.oid,'EXECUTE');
"""
INDEXES = """
SELECT coalesce(json_agg(json_build_object('name',ir.relname,'table',json_build_object('schema',n.nspname,'name',r.relname),
 'keys',(SELECT json_agg(a.attname ORDER BY k.ord) FROM unnest(i.indkey) WITH ORDINALITY k(attnum,ord)
          JOIN pg_attribute a ON a.attrelid=r.oid AND a.attnum=k.attnum WHERE k.ord<=i.indnkeyatts),
 'attributes',(SELECT json_object_agg(attnum,attname) FROM pg_attribute WHERE attrelid=r.oid AND attnum>0 AND NOT attisdropped),
 'nodes',i.indpred::text,'immediate',i.indimmediate) ORDER BY ir.oid),'[]')
FROM pg_index i JOIN pg_class r ON r.oid=i.indrelid JOIN pg_class ir ON ir.oid=i.indexrelid
 JOIN pg_namespace n ON n.oid=r.relnamespace WHERE n.nspname=current_schema()
 AND i.indisunique AND i.indisvalid AND i.indisready AND NOT i.indisexclusion AND i.indexprs IS NULL;
"""


def nodes(source):
    # Specialized reader of PostgreSQL's nodeToString output. Quoted strings,
    # byte vectors and fields outside the admitted nodes need no interpretation.
    tokens = re.findall(r'\(|\)|\{|\}|[^{}()\s]+', source)
    position = 0

    def take():
        nonlocal position
        token = tokens[position]
        position += 1
        return token

    def value():
        token = take()
        if token == '(':
            result = []
            while tokens[position] != ')':
                result.append(value())
            take()
            return result
        if token == '{':
            result = {'tag': take()}
            while tokens[position] != '}':
                key = take()
                if not key.startswith(':') or key in result:
                    raise ValueError('invalid node field')
                result[key] = value()
            take()
            return result
        if token in ('}', ')'):
            raise ValueError('unexpected delimiter')
        return token

    result = value()
    if position != len(tokens):
        raise ValueError('trailing nodes')
    return result


def predicate(source, attributes):
    if source is None:
        return []

    def column(node):
        if node['tag'] != 'VAR' or node[':varno'] != '1' or node[':varlevelsup'] != '0':
            raise ValueError('index argument is not a local attribute')
        return attributes[node[':varattno']]

    def atoms(node):
        if node['tag'] == 'BOOLEXPR' and node[':boolop'] == 'and':
            return [atom for child in node[':args'] for atom in atoms(child)]
        if node['tag'] == 'NULLTEST' and node[':nulltesttype'] == '1' and node[':argisrow'] == 'false':
            return [{'functionOid': None, 'columns': [column(node[':arg'])]}]
        if node['tag'] == 'FUNCEXPR' and node[':funcresulttype'] == '16' and node[':funcretset'] == 'false':
            return [{'functionOid': int(node[':funcid']), 'columns': [column(a) for a in node[':args']]}]
        raise ValueError('unmodeled index predicate')

    try:
        return atoms(nodes(source))
    except (ValueError, TypeError, KeyError, IndexError):
        return None


def read(psql, setup, run):
    functions = json.loads(run(psql, setup + FUNCTIONS).stdout)
    indexes = json.loads(run(psql, setup + INDEXES).stdout)
    for index in indexes:
        index['predicate'] = predicate(index.pop('nodes'), index.pop('attributes'))
    # These projection rules use built-in UNNEST, string_to_array and equality.
    # A competing object in any effective user schema is outside this profile.
    builtins = run(psql, setup + """
      SELECT NOT EXISTS (SELECT FROM pg_proc p JOIN pg_namespace n ON p.pronamespace=n.oid
        WHERE n.nspname=ANY(current_schemas(true)) AND n.nspname<>'pg_catalog'
          AND EXISTS(SELECT FROM pg_proc builtin WHERE builtin.pronamespace='pg_catalog'::regnamespace AND builtin.proname=p.proname)
        UNION ALL SELECT FROM pg_operator o JOIN pg_namespace n ON o.oprnamespace=n.oid
        WHERE n.nspname=ANY(current_schemas(true)) AND n.nspname<>'pg_catalog' AND EXISTS(SELECT FROM pg_operator builtin WHERE builtin.oprnamespace='pg_catalog'::regnamespace AND builtin.oprname=o.oprname));""").stdout.strip()
    if builtins not in ('t','f'):
        raise ValueError('missing built-in namespace check')
    return {'functions': functions, 'indexes': indexes, 'builtinNamespace': builtins == 't'}
