"""Capture stock PostgreSQL information-schema domains and all attributes of the three registered views."""
import json
import subprocess

SYSTEM_VIEW_SQL = """
BEGIN READ ONLY;
SET LOCAL search_path = pg_catalog;
WITH ns AS (SELECT oid FROM pg_namespace WHERE nspname = 'information_schema'),
domains AS (
  SELECT t.oid, t.typname, json_build_object(
    'name', t.typname, 'base', b.typname, 'baseSchema', bn.nspname, 'baseTypmod', t.typtypmod,
    'notNull', t.typnotnull, 'typeKind', t.typtype,
    'collation', (SELECT cn.nspname || '.' || c.collname FROM pg_collation c
                  JOIN pg_namespace cn ON c.collnamespace=cn.oid WHERE c.oid=t.typcollation),
    'constraints', coalesce((SELECT json_agg(pg_get_constraintdef(k.oid) ORDER BY k.conname)
                  FROM pg_constraint k WHERE k.contypid=t.oid),'[]'::json)) AS descriptor
  FROM pg_type t JOIN ns ON t.typnamespace=ns.oid JOIN pg_type b ON b.oid=t.typbasetype
  JOIN pg_namespace bn ON bn.oid=b.typnamespace
  WHERE t.typname IN ('sql_identifier','character_data','cardinal_number','yes_or_no')),
views AS (
  SELECT r.relname, json_build_object('name',r.relname,'kind',r.relkind,'columns',
    (SELECT json_agg(json_build_object('name',a.attname,'typeSchema',tn.nspname,'type',t.typname,
        'nullable',NOT a.attnotnull,'typmod',a.atttypmod,
        'collation',CASE WHEN c.oid IS NULL THEN NULL ELSE cn.nspname||'.'||c.collname END)
      ORDER BY a.attnum) FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid
      JOIN pg_namespace tn ON tn.oid=t.typnamespace LEFT JOIN pg_collation c ON a.attcollation=c.oid
      LEFT JOIN pg_namespace cn ON cn.oid=c.collnamespace
      WHERE a.attrelid=r.oid AND a.attnum>0 AND NOT a.attisdropped)) AS descriptor
  FROM pg_class r JOIN ns ON r.relnamespace=ns.oid WHERE r.relname IN ('tables','columns','schemata'))
SELECT json_build_object('schema','information_schema','serverMajor',current_setting('server_version_num')::int / 10000,
  'domains',(SELECT json_agg(descriptor ORDER BY typname) FROM domains),
  'views',(SELECT json_agg(descriptor ORDER BY relname) FROM views));
ROLLBACK;
"""


def system_view_metadata(psql):
    result = subprocess.run(
        [*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"],
        input=SYSTEM_VIEW_SQL,
        capture_output=True,
        text=True,
        check=True,
        timeout=30,
    )
    return json.loads(result.stdout)

# Resolve visibility in the application's search path before changing paths for
# catalog inspection. All attribute OIDs, modifiers and collations are observed.
PG_SYSTEM_SQL = r"""
SELECT pg_catalog.current_schemas(true)::pg_catalog.text AS catalog_path,
       pg_catalog.pg_table_is_visible('pg_catalog.pg_class'::pg_catalog.regclass) AS class_visible,
       pg_catalog.pg_table_is_visible('pg_catalog.pg_namespace'::pg_catalog.regclass) AS namespace_visible,
       pg_catalog.pg_table_is_visible('pg_catalog.pg_stat_activity'::pg_catalog.regclass) AS activity_visible
\gset
SET LOCAL search_path=pg_catalog;
WITH targets AS (
  SELECT r.oid, r.relname, r.relkind, CASE r.relname WHEN 'pg_class' THEN :'class_visible'::bool
    WHEN 'pg_namespace' THEN :'namespace_visible'::bool ELSE :'activity_visible'::bool END AS visible
  FROM pg_catalog.pg_class r
  WHERE r.relnamespace='pg_catalog'::regnamespace
    AND r.relname IN ('pg_class','pg_namespace','pg_stat_activity')),
relations AS (
  SELECT t.relname,t.visible,json_build_object('name',t.relname,'kind',t.relkind,'columns',
    (SELECT json_agg(json_build_object('name',a.attname,'typeSchema',tn.nspname,'type',ty.typname,
             'oid',a.atttypid::int,'typmod',a.atttypmod,'nullable',NOT a.attnotnull,
             'collation',cn.nspname::text||'.'||c.collname::text) ORDER BY a.attnum)
     FROM pg_catalog.pg_attribute a JOIN pg_catalog.pg_type ty ON ty.oid=a.atttypid
     JOIN pg_catalog.pg_namespace tn ON tn.oid=ty.typnamespace
     LEFT JOIN pg_catalog.pg_collation c ON c.oid=a.attcollation
     LEFT JOIN pg_catalog.pg_namespace cn ON cn.oid=c.collnamespace
     WHERE a.attrelid=t.oid AND a.attnum>0 AND NOT a.attisdropped)) AS descriptor
  FROM targets t),
application_path AS (
  SELECT n.oid FROM unnest(:'catalog_path'::name[]) path(nspname)
  JOIN pg_catalog.pg_namespace n USING(nspname)
  WHERE n.nspname <> 'pg_catalog')
SELECT json_build_object('inventory',json_build_object('schema','pg_catalog',
  'serverMajor',current_setting('server_version_num')::int/10000,
  'relations',(SELECT json_agg(descriptor ORDER BY relname) FROM relations)),
 'visible',(SELECT coalesce(json_agg(relname ORDER BY relname) FILTER (WHERE visible),'[]'::json) FROM relations),
 'builtinNamespace',NOT EXISTS(
  SELECT FROM pg_catalog.pg_proc p JOIN application_path n ON n.oid=p.pronamespace
   WHERE EXISTS(SELECT FROM pg_catalog.pg_proc built WHERE built.pronamespace='pg_catalog'::regnamespace
                AND built.proname=p.proname)
  UNION ALL SELECT FROM pg_catalog.pg_operator o JOIN application_path n ON n.oid=o.oprnamespace
   WHERE EXISTS(SELECT FROM pg_catalog.pg_operator built WHERE built.oprnamespace='pg_catalog'::regnamespace
                AND built.oprname=o.oprname)));
"""


def pg_system_metadata(psql, setup=""):
    result = subprocess.run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"],
                            input="BEGIN READ ONLY;\n" + setup + PG_SYSTEM_SQL + "\nROLLBACK;",
                            capture_output=True, text=True, check=True, timeout=30)
    return json.loads(result.stdout)
