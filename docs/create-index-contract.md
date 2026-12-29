# PostgreSQL column indexes

The typed frontend parses standalone `CREATE [UNIQUE] INDEX` on named columns, with optional explicit name, `IF NOT EXISTS`, schema-qualified table, `ONLY`, access method, per-key collation and operator class, `ASC`/`DESC`, `NULLS FIRST`/`LAST`, `INCLUDE`, and `NULLS [NOT] DISTINCT`. The certified profile covers ordinary B-tree indexes on standalone tables. Both CLI tiers use the independent `IndexContract` transition. The combined Lean API is `StatementContract.parsePostgreSQL`.

## Catalog input and output

A [closed list of standalone tables](stored-targets.md) suffices to rule
out certain missing tables, key columns and included columns. To check
a successful definition and its effect on the catalog, supply an `indexState` property in the `--schema` JSON. This example assumes a public table, no existing standalone indexes, and no additional relation-name collisions.

```json
{
  "tables": [{
    "schema": "public", "name": "orders", "exposeUnqualified": true,
    "columns": [{"name": "customer_id", "type": "int"}]
  }],
  "indexState": {"indexes": [], "otherRelations": []}
}
```

`indexes` contains independent descriptors for ordinary, valid, ready, immediate B-tree indexes. `otherRelations` contains remaining occupied names as objects with `schema` and `name` such as views, sequences or indexes outside the represented kinds. Base tables and named constraint indexes supply their own names from the table metadata. Preexisting keys contributing to conflict inference must be backed by matching table constraint or standalone index metadata. An absent index inventory yields `unsupported`. Ordinary unqualified visibility is supplied by `exposeUnqualified`. Legacy tables without a schema belong to public for this profile.

A new index occupies its table's schema. Each key descriptor records the original column, effective built-in B-tree operator class, collation identity, descending flag and null position. Default classes distinguish integer widths, character types, dates and timestamps, and the other supported built-in scalar types. A collatable column inherits its catalog collation unless `COLLATE` resolves a different visible object. Plain JSON has no default B-tree class. Included attributes preserve their positions, including repeated names. PostgreSQL also permits repeated key columns and a key repeated among the included attributes. Unnamed indexes follow PostgreSQL's table-and-column naming algorithm, including collision suffixes and UTF-8 byte clipping.

`indexCreated` distinguishes creation from a conditional skip. The CLI's `outputCatalog` can be passed into the next invocation. A standalone unique index adds the distinct column names of its key to the table's unique-key metadata. It never adds a named table constraint. `ON CONFLICT (columns)` can infer the new unique index. A conditional skip preserves the prior index and catalog, including a colliding view or table. Its target columns and class/collation choices still require validation.

## Bounds and evidence

Index expressions, partial predicates, storage parameters, tablespaces, partitioned or inherited relation state, non-default operator classes and concurrent build phases remain open. The parser accepts access-method and concurrent syntax. The checker reports `unsupported` for these forms outside its B-tree profile. The model assumes known relation namespace occupancy, unshadowed built-in access methods/classes and a stable table snapshot. Table ownership and schema privileges, actual row uniqueness, disk space, locks and index build completion are external.

All 50 unchanged upstream `IndexStmt` fixtures were checked against the typed parser. Twenty-five produced canonical SQL that reparsed to the same AST. The dedicated native gate compares ten original/canonical catalog transitions with PostgreSQL 16 `pg_index`, `pg_class`, `pg_opclass`, `pg_attribute`, and `pg_collation` rows. It includes wrong-type and missing-column controls, name collisions, repeated attributes, long UTF-8 generated names, and unique-index inference.

```bash
python3 scripts/check_create_index_cli.py --local-bin /path/to/postgresql/16/bin
```
