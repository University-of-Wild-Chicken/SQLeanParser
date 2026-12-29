# Conditional registration of query destinations

```sql
CREATE MATERIALIZED VIEW app.sample (k)
  AS SELECT generate_series(1, 3) WITH NO DATA;
```

With `{"tables":[]}` the checker can supply the target namespace
`app` without adding it to the source search path. Under that assumption
the result is a materialized view with one integer column named `k`,
a row type `app.sample` and an array type `app._sample`. Its
`pg_class.relispopulated` flag is false. In a fresh database without
`app`, the same statement fails with `3F000`.

The [Lean checker](../SQLean/MaterializationContract/Transitions.lean)
uses a PostgreSQL 16.15 bootstrap superuser, stock heap and type catalog,
UTF8, C locale, and `pg_catalog` before `public`. It assumes the target
namespace exists, is writable and has vacant relation, row type and
implicit array names. A guarded creation also uses the vacant branch.
A compact schema can include an empty `rawModeVariables` array. Richer
catalogs retain their existing behavior.

The `materializationAction` field gives the resolved target, options,
registration and addresses added to the catalog. The earlier requirements
for a full reusable materialization state remain in `staticContract`.
The action records physical attribute types, modifiers and collations.
For example, an information schema domain retains its own identity with
attribute modifier −1 even if the wire descriptor reports a modifier for
its base type. A projection with a known row count supplies `rowCount`.
Otherwise the registration describes the catalog on successful execution.
Row values, arbitrary expression evaluation, slot access, side effects
and later refreshes can require additional checks.

## Catalog guarantees

`Report.shape` requires distinct column names, the requested alias prefix,
valid user column names and at most 1,600 columns. The `insert` and
`frame` theorems locate the three new entries and preserve membership
at unrelated addresses. For any previously duplicate-free inventory,
`unique_iff` shows precisely when the resulting projection stays
duplicate-free. A rejection excludes success for the same request and
leaves the projected catalog unchanged.

Query lookup failures precede destination installation. By contrast,
the constant expression `1 / 0` can survive a standalone creation with
`WITH NO DATA`. EXPLAIN ANALYZE still plans the source and can raise
`22012`. An already occupied target can cause IF NOT EXISTS to skip
that step.

## PostgreSQL 16.15 replay

The [native gate](../scripts/check_materialization_transitions_cli.py)
checks both spellings of all 91 distinct upstream statements deferred at
`materialization.catalog` in the previous compact replay.

| Statement | Valid | Invalid |
| --- | ---: | ---: |
| CREATE TABLE AS | 51 | 9 |
| CREATE MATERIALIZED VIEW | 14 | 5 |
| EXPLAIN ANALYZE of either command | 4 | 8 |

All 69 successful registrations matched native catalog metadata.
39 also had checked row counts. The 22 refusals comprise 13 division
errors, five missing types and four missing routines. Supplying the
destination schema changed nine missing-namespace errors into successes.
In one further case a missing source type took priority in both setups.

The gate compares physical columns and row and array type links inside
rolled-back transactions. For the logical decoding query it plans the
original command without execution and creates its descriptor with
`WITH NO DATA`. It never reads or advances a replication slot.
Twelve additional controls exercise error ordering, aliases, namespace
selection and guarded creation. Richer inputs and three deferred
examples check the boundaries of the projection.

```sh
python3 scripts/check_materialization_transitions_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/materialization-transitions.json
```

Use `--baseline` with the previous parser to reproduce the deferred
reports against the same PostgreSQL observations.
