# COMMENT ON

The `sqlean-pg16-object-comment-v0.1` profile resolves native PostgreSQL object addresses for tables, indexes, sequences, views, materialized views, foreign tables, columns, schemas, databases, tablespaces and roles. Use `--assurance contract --schema catalog.json --comment-state comments.json`. The schema file supplies the existing role and namespace inventories. The comment state is a separate snapshot of the current database and cluster.

```json
{"database":"db","actor":"owner","searchPath":["app"],"usableSchemas":["app"],"closedNames":["t"],
 "objects":[{"catalog":"pg_class","oid":17000,"name":"t","schema":"app","owner":"owner","relkind":"r",
             "columns":[{"name":"id","number":3}]}],"comments":[]}
```

Each name in `closedNames` asserts complete resolution for that name across the supported catalogs and schemas. Effective lookup includes implicit search-path schemas in their real order. The input records relation kinds, all live attribute numbers (including applicable system attributes), object OIDs and the current `pg_description` or `pg_shdescription` entries for the registered objects. Attribute numbers keep their physical values after an earlier column is dropped. The current role must own a relation or inherit the owner's rights. Role comments additionally check PostgreSQL's superuser or CREATEROLE and effective ADMIN requirements.

The result includes `commentAddress`, `commentCatalog` and `outputCommentState`. A nonempty string adds or replaces an addressed description. SQL NULL and the empty string remove it. PostgreSQL warns and preserves the catalog for COMMENT ON DATABASE with a missing database. Cross-database relation names and mismatched relation kinds are rejected. Object classes outside the listed syntax and concurrent catalog or privilege changes are outside this profile. The snapshot stays separate from general catalog files so it can be refreshed after external DDL.
