# Conditional reads of PostgreSQL catalog relations

Consider a query over two visible catalog relations.

```sql
SELECT c.relname, n.nspname
FROM pg_class AS c
JOIN pg_namespace AS n ON c.relnamespace = n.oid;
```

With `{"tables":[]}`, the checker reports two `name` fields with collation
`C`. The `select-catalog-projection` contract lists `pg_class` and
`pg_namespace` and states the conditions for that answer. Both names
must resolve to the stock PostgreSQL 16.15 UTF8 relation descriptors.
Type, cast, operator, function and collation resolution must also agree
with the stock environment, without competing overloads, parser hooks
or intervening DDL. No claim is made about row values, permissions or
execution.

For example, a user table named `app.pg_class` can precede the stock
relation in the search path. If its `relname` column is a bigint, the
unqualified read of that column returns a bigint. Supplying the table
disables the conditional rule. The [explicit catalog
contract](pg-catalog-read-contract.md) handles a supplied system catalog
inventory and its visibility facts.

## Evidence

The [Lean checker](../SQLean/SelectContract/CatalogProjection.lean)
runs only after a system catalog deferral. It accepts an empty table list
with an optional empty `rawModeVariables` array. It gathers relation
references conservatively and projects the registered stock rows for
those names. The checker requires an existing SELECT, aggregate, nested
aggregate, set-returning or CTE certificate on this projection. The
query checker resolves aliases, CTEs and columns. A failed projection
or derivation leaves the previous diagnostic in place.

`Certificate.transfer` proves that a catalog agreeing on the listed
qualified and unqualified lookups yields the same projection and
supports a derivation on that projection with the same output.
The theorem concerns the projected rows. It does not establish the
visibility premises on a running server.

## PostgreSQL comparison

The [regression check](../scripts/check_catalog_projection_cli.py)
compares 125 previously deferred queries in both source and canonical
form. It checks the names, order and type OIDs of 1,358 attributes in 140
relations. Only descriptors with supported types can enter the projection.
PostgreSQL 16.15 accepted 112 queries and rejected 13 in
the test database. The conditional rule proves 74 descriptors and
leaves 51 cases open, including all 13 server rejections.

For each new decision the check compares field labels, type OIDs and
type modifiers with Parse and Describe. A temporary view inside a
rolled-back transaction exposes the stored attribute collations and
type identities without running the underlying query. Separate controls
cover application and CTE shadowing, missing fields, locking and
incompatible catalog inputs. Three initial-catalog projections now
carry the input collation `C` through `obj_description` or `pg_get_expr`.
The one-argument `obj_description` retains the default collation.
