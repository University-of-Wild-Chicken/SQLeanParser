# Constraint renames through a single relation catalog

The [upstream regression](../../../../fixtures/statement_families/sources/postgres/src/test/regress/sql/alter_table.sql#L283)
adds a constraint, changes its name, then drops it. The checker can
now carry the same detailed catalog through all three commands. The
[driver](../../../../scripts/check_constraint_rename_cli.py) passes
each parser successor directly into the next command and compares it
to the projection read independently from PostgreSQL 16.15.

| Lines | Route | What the replay checks |
| --- | --- | --- |
| 283–285 | Rename the index | The UNIQUE constraint follows its internally owned index. |
| 288–290 | Rename a CHECK | Only the constraint name moves. Its expression and validation flag survive. |
| 293–297 | Rename the UNIQUE constraint | The index follows the constraint. It still covers heap attribute 2 after a dropped column. |

The two direct DROP INDEX probes on lines 294 and 296 receive
`2BP01` in PostgreSQL. They check native dependencies only. Each
successful rename preserves the PostgreSQL constraint OID and any
backing index OID. The [Lean contract](../../../../SQLean/RelationAlterContract/ConstraintRename.lean)
tracks the name, physical columns, row evidence and dependency
links. The [Lean tests](../../../../Tests/RelationAlterations.lean)
check that the two UNIQUE rename routes give the same public parser
successor and that DROP restores the starting projection.

## Decision coverage

The [comparison](constraint-rename.json) exercises both source and
canonical SQL through the typed CLI and both assurance tiers. It
compares the same statement and catalog pairs before and after this
change. The [input contract](../../../relation-alter-prerequisites.md#carrying-a-constraint-through-rename)
describes the extra heap and ownership facts.

| Group | Cases | Result |
| --- | ---: | --- |
| Upstream renames | 3 | 3 newly valid |
| Other rename cases | 18 | 9 newly valid and 9 newly invalid |
| ADD, DROP, partial inventories and precedence controls | 37 | Prior reports preserved |

A missing table or index under `IF EXISTS` leaves the catalog unchanged.
When the table exists, PostgreSQL still rejects a missing constraint.
Other controls cover colliding names, qualified targets, invalid
attribute links, `NOT VALID`, NULL treatment and the priority of
explicit OID inventories.

## Scope of the counts

[Independent statement replay](nonselect.json) still decides 468 of
572 inputs with nine tables, or 512 with an explicitly empty public
routine registry. Positions 33 and 35 lack the preceding ADD state
in those runs. The index rename on line 284 lies outside the
table-name filter. The three sequences therefore add evidence for
the six constraint cases at positions 30–35 under richer inputs
without changing either independent count.

The [empty table replay](supplied-statements.json) is a separate
population of 37,385 inputs. The [verification record](verification.json)
identifies the tested sources, binaries, checkers and comparisons.
