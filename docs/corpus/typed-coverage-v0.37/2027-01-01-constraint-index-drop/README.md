# Direct DROP INDEX on a constraint-owned index

The [upstream sequence](../../../../fixtures/statement_families/sources/postgres/src/test/regress/sql/alter_table.sql#L293)
creates a UNIQUE constraint, tries to drop its index, renames the
constraint and tries the drop again. Both probes now produce a
static `2BP01` using the preceding ALTER result. PostgreSQL 16.15
preserves both object identities across each failed statement.
Dropping the constraint itself then succeeds.

The [Lean rule](../../../../SQLean/RelationAlterContract/OwnedIndex.lean)
resolves one ordinary index through the effective search path.
An explicit link in a consistent `relationAlterState` identifies the
owning key and its physical column. For any matching full catalog,
the [deletion proof](../../../../SQLean/RoutineDropContract/Spec.lean)
excludes the index as a single root before following dependents.
The [input requirements](../../../relation-alter-prerequisites.md#dropping-the-index-of-a-unique-constraint)
explain when the projection is sufficient.

## Comparison with the preceding parser

The [driver](../../../../scripts/check_constraint_index_drop_cli.py)
checks the typed CLI and both assurance tiers on the source and
printed SQL. It compares the serialized ALTER results with native
catalog observations, including the dropped attribute slot and
the internal dependency in `pg_depend`. The [comparison](constraint-index-drop.json)
records 31 statement and catalog pairs and 72 native checks, including
the preceding [rename suite](../2026-12-31-constraint-renames/README.md).

| Cases | Previous | Current |
| --- | --- | --- |
| Two upstream DROP probes | 2 unsupported | 2 invalid |
| IF EXISTS, CASCADE, both together, qualification and NULLS NOT DISTINCT | 5 unsupported | 5 invalid |
| ADD, RENAME and DROP of the constraint | 5 valid | 5 valid |
| Explicit DROP inventory controls | 2 invalid | 2 invalid |
| Partial facts, shadowing and other unhandled forms | 17 unsupported | 17 unsupported |

The [independent replay](nonselect.json) starts each of 572 vendored
non-SELECT inputs with the same nine-table catalog. It still decides
468 with the tables alone and 512 with an explicitly empty public
routine registry. Neither supplies the UNIQUE links. The source
filter selects statements mentioning table names, so the two drops
by index name are outside that population.

The [verification record](verification.json) identifies the parser,
Lean sources and checked drivers. All 67 local integration checks
passed. After removing the Lean intermediates, 20 checks passed
again and all seven reports they generated matched byte for byte.
