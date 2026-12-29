# Prepared queries as table sources

A prepared statement is session state. An empty table list gives no
information about its existence, parameter types or output. For example,

```sql
CREATE TEMP TABLE dst AS EXECUTE q(200, 'DTAAAA') WITH NO DATA;
```

has SQLSTATE `26000` in a new session. For the compact input
`{"tables":[]}`, the [projection checker](../SQLean/PreparedMaterialization/Projection.lean)
can instead give a conditional result. Its `preparedProjection` field
specifies this session entry.

```sql
PREPARE q(int4, text) AS SELECT $1 AS c1, $2 AS c2;
```

Under that assumption, the table has two columns named `c1` and `c2`,
of types integer and text. It has no rows. Omitting `WITH NO DATA`
materializes the one projected row. Plain `EXPLAIN` returns a plan column
and leaves the catalog unchanged. `EXPLAIN ANALYZE` runs the command.

## Contract

The checker requires an unresolved `execute_into.coverage` judgment,
an empty table list and at most an additional empty raw variable list.
It builds a typed SELECT, checks its registration and passes the resulting
registry to the [prepared materialization checker](../SQLean/PreparedMaterialization/Checker.lean).
The original `staticContract` describes the inputs required for a
specific catalog. The projected result also depends on the application's
agreement with `externalConditions`, including a free destination name,
existing user schemas, stock tablespaces and privileges.

The zero-argument definition projects `1 AS c1`. Up to 16 nonnegative
int4 and text literals can select corresponding numbered parameters.
Default arguments and arbitrary expressions do not select this rule.
The report shows the exact SELECT, parameter types, destination inventory,
physical placement when applicable and SQLSTATE. The model names the
session's temporary namespace `pg_temp_1`. Its results cannot be applied
to an arbitrary definition of the same prepared statement.

## PostgreSQL comparison

The [gate](../scripts/check_prepared_projection_cli.py) checks both SQL
spellings, ASTs and prior reports before executing selected examples in
a private PostgreSQL 16.15 session. It registers each statement using
independently constructed SQL, observes catalog columns, collations,
storage, owner and table contents, rolls back the transaction and removes
the registry entry. All 13 upstream statements agree, including one
missing tablespace (`42704`). All 22 generated cases succeed.
[Per-statement results](corpus/typed-coverage-v0.37/2026-12-27-query-and-maintenance/prepared-projection.json)
