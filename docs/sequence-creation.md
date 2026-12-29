# CREATE SEQUENCE with an empty table list

For the explicit input `{"tables":[]}`, the checker can describe the
new counter before it knows who can create it. For example,

```sql
CREATE SEQUENCE IF NOT EXISTS ticket
  AS smallint INCREMENT -2 START -3 RESTART WITH -7 CACHE 4 CYCLE;
```

The fresh counter stores a start value of −3. Its first `nextval` returns
−7. A later restart without an explicit value uses −3. The result has
`staticContract.resolution = "conditional-creation"`. Its action includes
the storage mode, required permission, counter parameters and behavior
on a name collision. It provides no concrete catalog successor.

## When the action applies

* Resolve the creation namespace and verify schema CREATE or database
  TEMP permission. Explicit `pg_temp` selects temporary storage.
* If a relation already occupies the target, a guarded command can leave
  the catalog unchanged. An unguarded collision gives `42P07`.
* A fresh target requires a free type name, stable visibility and the
  applicable default privileges. The current user owns the new sequence.
  The contract covers an omitted ownership clause and `OWNED BY NONE`.

The [Lean proof](../SQLean/SequenceContract/Creation.lean)
`Plan.transition_iff` characterizes both successful branches of the
registered transition after storage normalization. `Plan.initial`
establishes legal parameters, an uncalled counter, no column dependency
and no identity flag. To determine the actual branch and output, supply
the [sequence inventories](sequence-ddl.md). A partial snapshot never
selects the empty-table fallback.

An unguarded `AS nosuchtype` cannot succeed in this profile. A missing
type gives `42704` and an enum of that name gives `22023`. The static
diagnostic `sequence.integer_type` rules out success without choosing the
first server error. An occupied guarded target can skip the option check.
Shadowable integer aliases still require binding facts.

## PostgreSQL 16.15 checks

The [replay](../scripts/check_sequence_creation_cli.py) revisits 59
upstream deferrals. It checks 56 conditional plans, one type rejection
and two remaining ownership lookups involving `pg_class.relname` and
`pg_class_oid_index.oid`. It also checks 16 controls. A regular owner
executes the source and canonical SQL in rollback transactions. The test
compares the counter, first value, owner, persistence, dependencies and
behavior on repeated creation. Separate checks cover a missing schema,
denied access and an occupied name.

```sh
python3 scripts/check_sequence_creation_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN"
```
