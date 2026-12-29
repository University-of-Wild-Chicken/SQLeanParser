# Schema children and query destinations

The [Lean checker](../SQLean/InitialCatalog/SchemaMaterialization.lean)
can resolve a CREATE SCHEMA with child commands, a CREATE TABLE AS,
a CREATE MATERIALIZED VIEW, a SELECT INTO or a supported EXPLAIN of
a creation. It applies when the caller provides `{"tables":[]}`,
optionally with an empty `rawModeVariables` list. That input alone
does not determine role permissions, the search path, installed
functions or current prepared statements. Each decision states its
additional PostgreSQL 16.15 assumptions in `externalConditions` and
retains the earlier catalog request in `staticContract`.

## Schema creation

```sql
CREATE SCHEMA example
  CREATE VIEW listed AS SELECT * FROM items
  CREATE TABLE items (id integer);
```

The server schedules the table before the view. The checker first
verifies authorization, the new namespace and any explicit child
qualifiers. The Lean theorem `installed` shows that every checked
schedule extends the original namespace list with the requested
name and owner. A child explicitly placed in a different schema
fails with `42P15`. An occupied namespace can fail earlier with
`42P06`.

The `schemaChildren` field identifies the checked namespace and the
objects introduced by the children. Its `registration` list provides
the extra physical information used when checking foreign keys,
identity columns and partition bounds. Inserts, inherited triggers
and sequence values remain outside that check.

## Query destinations

The `destinationCreation` field distinguishes the following cases.

* A failed source lookup prevents registration. A missing prepared
  statement on a vacant target fails with `26000` before argument
  evaluation.
* A storage result describes the relation, placement and rows before
  transaction-end actions such as ON COMMIT DROP. The physical name
  of the temporary schema is represented by `pg_temp_3`.
* A registration descriptor describes the stored columns. A source
  descriptor covers query analysis. Neither claims that row
  population has completed.
* Plain EXPLAIN leaves the catalog unchanged. EXPLAIN ANALYZE can
  have a storage successor and return the plan descriptor.

## PostgreSQL comparison

The [replay](../scripts/check_schema_materialization_cli.py) checks both
SQL spellings, both assurance levels and both compact inputs. Each
native statement runs in a private PostgreSQL 16.15 cluster under
rollback. The test compares registration with the live catalogs,
including partition parents, foreign keys, owned sequences, indexes,
ordered attributes and, where the contract supplies them, stored rows.
It compares the first SQLSTATE on failure and checks that no relation
or namespace leaked out of the transaction.

| Population | Valid | Invalid |
| --- | ---: | ---: |
| 28 upstream schema statements | 20 | 8 |
| 24 upstream query destinations | 16 | 8 |
| 12 generated schema probes | 7 | 5 |
| 43 generated query destination probes | 37 | 6 |
