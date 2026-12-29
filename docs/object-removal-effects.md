# Conditional DROP effects with an empty table list

Suppose a caller submits the following statement with `{"tables":[]}`.

```sql
DROP TYPE IF EXISTS absent, x, public.x;
```

The checker can describe the possible effects before the caller supplies
the type catalog. In contract mode a `valid` response certifies those
conditions. Checked mode reports `checked`. The `staticContract` field
retains the [catalog requirements](object-drop-prerequisites.md).
The `objectEffect` field preserves the lookup order and qualifications.

```json
{
  "kind": "conditional-object-removal",
  "catalog": "pg_type",
  "paths": [["absent"], ["x"], ["public", "x"]],
  "domain": false,
  "ifExists": true,
  "cascade": false,
  "whenAbsent": "skip",
  "whenPresent": "resolve-authorize-delete",
  "allSkipped": "unchanged",
  "dependencies": "restrict",
  "survivors": "preserve-order-and-revalidate"
}
```

If all three names are missing, the catalog stays unchanged. If `x` and
`public.x` both resolve to the same enum, the resolved address occurs
twice in the target list and once in the deletion set. Removing that
enum also removes its implicit array type. An ordinary dependent domain
would block this command with `2BP01`. Without permission to remove the
enum, even `IF EXISTS` fails with `42501`.

Only a [concrete deletion graph](object-drop-catalog.md) can supply the
actual addresses, removed objects and successor for a live deletion.
The conditional report omits those fields and `catalogUnchanged`.
The caller must still establish the stated conditions, including a
writable session, visibility, authorization and complete dependency
information.

## What the Lean rules establish

The [specification](../SQLean/ObjectDropContract/Effect.lean) proves
that a certificate exists exactly when the input inventory is legal,
lookup and deletion satisfy the effect, and the successor is legal.
The output is unique. Each source path contributes one result, and only
a guarded lookup can contribute a missing target. Successful commands
remove nothing exactly when no target resolves.

For a live deletion, the [graph proofs](../SQLean/RoutineDropContract/Spec.lean)
require the deletion set to contain the roots, restrict it to reachable,
observed and unpinned addresses, and account for dependents of removed
objects. The surviving entries retain their original order.

The [checker](../SQLean/ObjectDropContract/EffectJson.lean) constructs
two examples for each accepted conditional effect. One permits a live
deletion. The other fails authorization. Neither example supplies
catalog facts on the caller's behalf.

This profile applies to ordinary named targets, including simple type
and domain names, with an empty table list and an optional empty
`rawModeVariables` list. Stock names, temporary schemas, type modifiers
and other specialized syntax have separate requirements. Supplying
an incomplete graph leaves a deletion open if its dependencies are
unknown.

## PostgreSQL 16.15 replay

The [comparison](../scripts/check_object_removal_effects_cli.py) checks
392 distinct upstream statements that previously reported
`object_drop.catalog` in this context. Of these, 379 receive the effect
above across 16 catalogs, including 72 type drops, 59 domain drops and
78 schema drops. A [separate rule](closed-drop.md) covers nine guarded
relation or attachment drops. Four cases remain open, involving
`pg_temp`, `public.pg_attrdef` and two attachments on `pg_description`.

The gate checks both spellings of all 379 commands in a disposable
cluster. The table counts each command and catalog setup once.

| Setup | Commands | PostgreSQL result |
| --- | ---: | --- |
| Missing targets, ordinary role | 379 | 33 unchanged, 271 undefined objects, 75 missing schemas |
| Live targets, superuser | 347 | 347 successful deletions |
| Live targets, ordinary role without authority | 347 | 347 permission errors |

The live setups create objects with the requested names and kinds.
They omit 32 extension commands to avoid installing upstream extensions.
Twelve additional controls exercise the preinstalled `plpgsql` extension,
an ordinary owner, quoted dots, repeated addresses, a missing second
target, a wrong object kind and dependent objects under RESTRICT and
CASCADE. Counting both spellings gives 2,170 native executions.

The gate compares the concrete checker with SQLSTATEs, surviving
catalog addresses and dependency edges observed inside rollback
transactions. It also checks target order and preservation of the
successor inventory. It uses the version and socket checks in the
[local cluster fixture](../scripts/check_initial_database_transitions_cli.py).

```sh
python3 scripts/check_object_removal_effects_cli.py --local-bin "$PG_BIN"
python3 scripts/check_object_removal_effects_cli.py --binary "$PRIOR" --baseline --local-bin "$PG_BIN"
```
