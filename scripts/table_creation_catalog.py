"""Namespace metadata for PostgreSQL CREATE TABLE, with ordered search-path visibility."""
NAMESPACE_SQL = """WITH n AS (
  SELECT oid,nspname FROM pg_namespace WHERE nspname=ANY(current_schemas(true))
), inventory AS (
  SELECT (SELECT json_agg(nspname ORDER BY nspname) FROM n) AS namespaces,
         (SELECT coalesce(json_agg(nspname ORDER BY nspname) FILTER
            (WHERE has_schema_privilege(oid,'CREATE')),'[]') FROM n) AS writable
)
SELECT json_build_object('creationSchema',current_schema(),'namespaces',namespaces,
  'searchPath',current_schemas(true),'createSchemas',writable,
  'relations',(SELECT coalesce(json_agg(json_build_array(n.nspname,r.relname)
                 ORDER BY n.nspname,r.relname),'[]') FROM pg_class r JOIN n ON n.oid=r.relnamespace),
  'types',(SELECT coalesce(json_agg(json_build_array(n.nspname,t.typname)
                 ORDER BY n.nspname,t.typname),'[]') FROM pg_type t JOIN n ON n.oid=t.typnamespace))
FROM inventory"""
