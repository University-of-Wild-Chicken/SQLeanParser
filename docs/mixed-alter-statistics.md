# Mixed ALTER TABLE statistics in PostgreSQL 16.15

The [frozen probe](corpus/typed-coverage-v0.37/2026-12-23-object-removal/new-sql-probe.json)
identified six ALTER TABLE inputs for which PostgreSQL accepted both actions
and SQLean produced no typed tree. For example, the following command
removes the identity sequence on `x` and sets `pg_attribute.attstattarget`
on `y` to 5.

```sql
CREATE TABLE t (x int GENERATED ALWAYS AS IDENTITY, y int);
ALTER TABLE t ALTER x DROP IDENTITY, ALTER y SET STATISTICS 5;
```

The mixed parser now records `RelationAlterStep.statistics` in the written
action order. Its column is a name or an ordinal and its target is a signed
integer. The printer emits explicit `ALTER COLUMN` syntax. Lists consisting
only of relation settings keep the existing `relationSettings` tree.
The grammar action rejects ordinals outside 1 through 32767 with `22023`
before relation lookup, including a guarded miss.

## Static decisions

With a closed empty table inventory, a missing unguarded target excludes
the transition. An unqualified guarded miss skips the actions. With a
supplied `relationAlterState`, lookup, kind and ownership checks precede
the mixed schedule.

The positive contract covers one independent identity edit or
`SET NOT NULL` and one or more statistics assignments on a permanent,
ordinary standalone leaf table. All physical fields must be local.
Identity changes use the existing
[registered sequence contract](relation-alter-prerequisites.md), including
its superuser and isolation requirements. Setting a nullable column to
`NOT NULL` requires an empty table in this projection. A successful
companion edit preserves column names and ordinals. Repeated statistics
targets then apply in their written order. Named targets below −1 fail,
and targets above 10000 are capped at 10000. Numbered targets belong to
indexes and fail on this heap.

`relationAlterState.relationships.statistics` is an optional array of
known column values. An omitted column has an unknown prior value.
The successful output records every assigned column, preserving unrelated
entries. For the example, supplying no prior statistics yields the
following array in `outputRelationAlterState.relationships.statistics`.

```json
[{"table":{"schema":"public","name":"t"},"column":"y","value":5}]
```

Duplicate keys, unresolved attributes and out-of-range stored values
invalidate the supplied projection. Missing sequence evidence, competing
errors in both passes and other unsupported schedules produce no successor.
The general multi-pass ALTER TABLE scheduler remains outside this contract.

## Reproduction

```sh
python3 -B scripts/check_mixed_alter_statistics_cli.py \
  --binary "$BINARY" --local-bin "$PG_BIN"
```

The gate reads the hash-pinned 13 ALTER statements and checks both source
and rendered forms on a private PostgreSQL 16.15 instance. Adding
`--baseline "$PRIOR"` replays the historical six unavailable results
and seven successful controls against a prior executable. The new checks
compare typed trees, catalog decisions, SQLSTATEs, physical attributes,
statistics and owned sequences under rollback. Controls include an
ordinary owner, a non-owner, a superuser with registered sequence facts,
guarded absence and four grammar rejections. These counts describe the
probe and its controls only.
