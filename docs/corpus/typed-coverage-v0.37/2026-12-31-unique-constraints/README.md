# Named UNIQUE constraints on PostgreSQL 16.15

The first command below adds an immediate unique key. PostgreSQL
renames the constraint when the second command renames its index.
The third command can then remove both objects.

```sql
ALTER TABLE onek ADD CONSTRAINT onek_unique1_constraint UNIQUE (unique1);
ALTER INDEX onek_unique1_constraint RENAME TO onek_unique1_constraint_foo;
ALTER TABLE onek DROP CONSTRAINT onek_unique1_constraint_foo;
```

These are lines 283–285 of the upstream `alter_table.sql`. The
[static rule](../../../../SQLean/RelationAlterContract/Spec.lean)
covers the first and third commands under the
[detailed snapshot contract](../../../relation-alter-prerequisites.md#named-integer-unique-constraints).
The middle step runs in PostgreSQL. The test verifies that both OIDs
survive the rename and reads that state back for the final DROP.
Separate round trips feed the parser's ADD output directly into DROP.

## What the evidence establishes

The [driver](../../../../scripts/check_alter_unique_cli.py) joins the
constraint, index and column catalogs and checks their dependencies.
The key's physical attribute number stays 2 after an earlier column is
dropped. Its index attribute number is 1. A referencing foreign key
prevents DROP with SQLSTATE `2BP01`. With CASCADE, PostgreSQL also
removes the foreign key on the other table. The parser defers that
case because the successor would need that table's catalog.

The [CLI report](alter-unique.json) compares 51 contexts, with 102
typed reports and 204 direct assurance calls across source and
canonical SQL. The native replay compares 48 ALTER outcomes and
checks four renames, including the neighboring CHECK sequence.

| Input group | Cases | Result |
| --- | ---: | --- |
| Previously deferred ADD on existing input formats | 11 | 5 valid, 6 invalid |
| Newly supplied constraint and index links | 8 | 6 valid, 2 invalid |
| Inconsistent links | 7 | Deferred |
| Foreign key cascade | 1 | Deferred |
| Unknown link field | 1 | Invalid catalog format |
| Compact, legacy and CHECK controls | 23 | Unchanged |

The previous parser rejected the new field at decoding time.
Only the first row counts as new decisions on previously accepted
input formats. The [Lean guards](../../../../Tests/RelationAlterations.lean)
also test error precedence, missing facts and contradictory NULL
semantics.

## Bounded column comparison

The driver separately enumerates ordered columns of zero to three
rows over the minimum integer, zero and the maximum integer. For
nullable columns it adds NULL to that domain. This yields 40
`NOT NULL` columns and 85 nullable columns. Each spelling runs on
all 125 inputs. The 375 comparisons check SQLSTATEs on failure and
the full projected catalog on success.

| Key declaration | Success | Duplicate key (23505) |
| --- | ---: | ---: |
| UNIQUE | 68 | 57 |
| UNIQUE NULLS DISTINCT | 68 | 57 |
| UNIQUE NULLS NOT DISTINCT | 57 | 68 |

## Coverage boundary

The [compact replay](nonselect.json) still lacks ownership, row
contents and dependency facts for positions 30 and 31. Across its
572 non-SELECT statements, the nine supplied tables yield 438
decisions. An explicitly empty public routine registry raises that
count to 464. The [empty catalog replay](supplied-statements.json)
retains all 37,385 prior outcomes. Multiple key columns, deferrable
keys and nondefault index options remain outside this rule.

The [verification record](verification.json) identifies the binaries,
comparison reports and local test inputs for this stage.
