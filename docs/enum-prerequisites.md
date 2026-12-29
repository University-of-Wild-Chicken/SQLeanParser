# Enum labels and ordering

Consider an addition to an existing enum.

```sql
ALTER TYPE app.phase ADD VALUE IF NOT EXISTS 'ready' BEFORE 'done';
```

With `{"tables":[]}`, the checker reports a conditional edit. If
`app.phase` has labels `['new', 'done']`, the new order is
`['new', 'ready', 'done']`. If `ready` already exists, the edit
leaves the order unchanged, even when `done` is absent. Only a fresh
insertion requires the neighbor to exist. A missing neighbor then
gives SQLSTATE `22023`.

## Compact contract

The `sqlean-pg16-enum-ddl-v0.1` profile retains the target and
`typeCatalog` obligation in its `enum-prerequisites` contract.
A `valid` result with resolution `conditional-enum` describes the
edit to apply on successful completion. It produces no concrete
`outputCatalog`. The `effect` depends on the command.

| Command | Required lookup and effect |
| --- | --- |
| CREATE TYPE AS ENUM | Resolve the creation namespace. Require free names for the enum and its implicit array. Record the declared labels in source order. |
| ALTER TYPE ADD VALUE | Resolve a visible enum. Reject an existing label or skip it under IF NOT EXISTS. Append a fresh label or insert it immediately before or after the named neighbor. |
| ALTER TYPE RENAME VALUE | Resolve a visible enum. Require the old label to exist and the new label to be free. Change the label at the same position. |

Label equality is exact, including case. An empty label is allowed.
Each stored label must fit in 63 UTF-8 bytes without a NUL. Duplicate
labels in a declaration, a rename to the same label and an unguarded
insertion next to itself fail the existing `enum.labels` check.
Names that would require truncating an implicit array name are outside
the compact creation rule.

The current database must match any written database qualifier. The
effective search path and exact type identities matter, including a
non-enum that hides an enum with the same name. Assume a writable
autocommit session, required schema privileges and ownership for ALTER.
The contract models the resulting order after successful commit.
Internal OIDs, physical sort keys and use of an uncommitted label are
outside this judgment.

## Proof and replay

The [action checker](../SQLean/EnumContract/Actions.lean) proves that
its evaluator returns a successor exactly when the [concrete enum
judgment](../SQLean/EnumContract/Spec.lean) certifies that successor.
Separate lemmas characterize the prefix and suffix around a positioned
insertion or rename and show that a guarded duplicate skips the neighbor
lookup. A supplied inventory keeps the concrete checker in charge. An
absent type in a partial nominal inventory remains unresolved.

The [enum replay](../scripts/check_enum_actions_cli.py) covers 24 CREATE
and 48 ALTER statements from PostgreSQL 16.15 in source and canonical
form. It compares 233 upstream setups, including 74 successes, 48
missing types, 70 duplicates and 41 missing neighbors or old labels.
Every statement succeeds in at least one setup. Fourteen controls cover
identifier, label, qualification and guard boundaries. The checker
also compares stored order after every one of 30 successive insertions
before the same neighbor. There are 284 concrete catalog comparisons
across the independent cases and the insertion sequence.

The [production replay](../scripts/check_enum_production_pairs_cli.py)
compares 16 pairs against an absent type, an empty enum and an enum
containing the requested label. Eight commands are impossible in every
modeled inventory and eight receive a conditional effect.

```sh
python3 scripts/check_enum_actions_cli.py --binary .lake/build/bin/sqlean \
  --local-bin "$PG_BIN" --report-json .lake/enum-actions.json
```

Use `--baseline` with the previous executable to check the 72 prior
deferrals against the same PostgreSQL observations.
