# Missing ALTER TABLE targets

A missing table can settle an entire sequence of actions, even when a
successful edit would need storage or constraint metadata. With a closed
standalone snapshot of `{"tables":[]}`, the following commands illustrate
three different positions of `IF EXISTS`.

Each command runs at top level in autocommit mode. Transaction restrictions
can apply before target lookup. For example, `DETACH PARTITION ... CONCURRENTLY`
inside an explicit transaction can fail even when the target is absent.

| Command | Result |
| --- | --- |
| `ALTER TABLE t DROP CONSTRAINT IF EXISTS c` | The target table must exist. The constraint guard cannot help. |
| `ALTER TABLE IF EXISTS t SET (fillfactor=80)` | PostgreSQL skips the absent target and leaves the catalog unchanged. |
| `ALTER TABLE IF EXISTS private.t ENABLE ROW LEVEL SECURITY` | Schema access may fail before the guarded skip. More evidence is required. |

The [native comparison](../scripts/check_closed_alter_cli.py) repeats
the third command as a role without USAGE on `private`. PostgreSQL
reports `42501`. With an existing public heap, two guarded controls
actually change the table's options and row security. A visible table
alone cannot establish permission for either change.

## What the table list must cover

The supplied standalone tables, named key indexes and PostgreSQL stock
relations must cover every possible relation name on the effective
search path, or in the requested schema. An omitted temporary table,
view, standalone index, sequence or other relation at the requested
name can invalidate the conclusion. A partially exported database
requires a [separate lookup inventory](relation-lookup.md).

The [checker](../SQLean/ClosedAlter/Checker.lean) accepts only `tables`
and an optional empty `rawModeVariables` list. It checks the table
environment, names and index registration before using absence. Even a
hidden table with the same name keeps the lookup open. The rule excludes
stock targets, reserved schemas, cross-database names, other ALTER kinds
and tablespace-wide commands. A qualified name can support a failure
without identifying the server's first error. Only an unqualified
target is eligible for the guarded success rule. An invalid statistics
ordinal still fails before target lookup.

## Proof and replay

The [independent Lean rules](../SQLean/ClosedAlter/Spec.lean) quantify
over richer catalogs with arbitrary search paths. If every relation in
the searched schemas has a represented name, no row can supply an
absent target. An unguarded command has no alteration or settings
certificate in any such completion. For a guarded unqualified command
on a well-formed catalog with the name registered for lookup, the
transition returns the same catalog. These results apply to both
[relation alterations](relation-alter-prerequisites.md) and
[settings](table-ddl-contract.md#relation-settings-and-persistence).

The CLI preserves the ordered action list, reports
`resolution = closed-tables` and identifies the target in `missingTable`.
A failure carries `alter.missing_table` and the refutation
`closed-alter-target`. The guarded success records `skipped` and
`catalogUnchanged`.

The pinned upstream replay checks 1,664 accepted ALTER TABLE commands.
It checks 590 other judgments, including 25 [renames](closed-object-targets.md),
and compares 1,074 action or settings judgments in both assurance tiers
on the original and printed SQL. PostgreSQL 16.15
reports 1,000 missing relations and 69 missing schemas. Five commands
skip. A separate generated replay removes the witness table from
[234 alteration pairs](../scripts/check_relation_production_pairs_cli.py)
and [98 settings pairs](../scripts/check_relation_setting_pairs_cli.py)
while retaining the original controls with the table supplied.

## Other relation targets

The two proofs of missing targets also apply to single-relation actions
and settings for indexes, sequences, views, materialized views and foreign
tables. These judgments use `resolution = closed-relations`, report the
name in `missingRelation` and identify a failed required lookup with
`alter.missing_relation`. The same inventory assumptions apply. An
`IF EXISTS` inside a column or constraint action cannot skip a missing
relation. Commands that move every object in a tablespace require a
different lookup.

The [native comparison](../scripts/check_closed_relation_alter_cli.py)
covers 222 upstream commands. PostgreSQL 16.15 reports 193 missing
relations and seven missing schemas. The other 22 skip their target.
A separate 13 generated examples include 11 guarded skips. The comparison
checks both assurance tiers on source and rendered SQL and keeps known,
protected and qualified guarded lookups open.
