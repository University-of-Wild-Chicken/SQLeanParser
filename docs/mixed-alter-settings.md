# Mixed ALTER TABLE settings in PostgreSQL 16.15

The [December 23 probe](corpus/typed-coverage-v0.37/2026-12-23-sequences-and-roles/alter-composition.json)
recorded 12 statements accepted by the raw grammar and the native server.
Seven produced typed trees. Five combined individually supported clauses
in ways the typed parser could not compose. For example, these commands
make `x` non-nullable and select the MAIN storage strategy for `y`.

```sql
CREATE TABLE t (x int, y text);
ALTER TABLE t ALTER x SET NOT NULL, ALTER y SET STORAGE MAIN;
```

The five cases cover storage in both action orders, compression, row
security and replica identity. The mixed parser reuses the single setting
grammar and renders each `RelationAlterStep.setting` with the same printer
as a settings-only command. Existing `logged`, `statistics` and legacy
nodes retain their shapes. Delimiters are lexer tokens, so a comma in a
quoted name or comment does not separate actions.

## Supplying a heap

The empty inventory `{"tables":[]}` rules out an unguarded missing table
and skips an unqualified guarded miss. To test the positive transition
for the example, use the ordinary physical table and column facts in
`relationAlterState` and supply this optional array in
`relationAlterState.relationships.settings`. The example server supports
LZ4.

```json
[
  {
    "table": {"schema":"public","name":"t"},
    "rowSecurity": false,
    "forceSecurity": false,
    "replicaIdentity": "d",
    "lz4": true,
    "columns": [
      {"name":"x","ordinal":1,"defaultStorage":"p","storage":"p","compression":""},
      {"name":"y","ordinal":2,"defaultStorage":"x","storage":"x","compression":""}
    ]
  }
]
```

The columns follow physical order, using `pg_attribute.attnum`,
`attstorage` and `attcompression` with `pg_type.typstorage` as the
default. The table flags come from `pg_class`. The example successor
sets `relations[0].columns[0].notNull` to true and
`relationships.settings[0].columns[1].storage` to `"m"` in
`outputRelationAlterState`. Omission of the inventory makes no claim
about a heap's current settings.

The contract checks a permanent, local, ordinary leaf heap without
indexes. It admits a single independent SET NOT NULL or covered identity
edit together with storage, compression, row security, SET WITHOUT OIDS,
replica identity DEFAULT, NOTHING or FULL, and
[column statistics](mixed-alter-statistics.md). The setting pass uses
`RelationSettingsContract.applyOne`. The column edit must preserve the
attribute names and ordinals. For example, adding a NOT NULL requirement
to a nullable column needs proof that the table is empty. An identity
change uses the existing registered sequence conditions.

Changes involving triggers, rules, index propagation or replica identity
USING INDEX still need additional catalog facts. Competing failures
across passes and failing lists of several settings stay unsupported
when the first native error has not been established.

## Reproduction

```sh
python3 -B scripts/check_mixed_alter_settings_cli.py \
  --binary "$BINARY" --local-bin "$PG_BIN"
```

Add `--baseline "$PRIOR"` to replay the frozen parser outcomes. The gate
checks the seven preserved trees and fresh-database decisions, then
compares each mixed tree to its individually parsed clauses. It executes
reviewed source and canonical SQL under rollback in a private PostgreSQL
16.15 cluster. The gate compares full projected successors and SQLSTATEs
for an ordinary owner, a non-owner and an isolated identity sequence.
It also checks malformed syntax, guarded absence, omitted or inconsistent
settings, and the LZ4 build condition. These are bounded checks of
specific combinations.
