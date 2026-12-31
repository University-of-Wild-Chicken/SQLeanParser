# Composite rows and temporary views on PostgreSQL 16.15

Three upstream view definitions now have positive static judgments in
both [catalog replays](nonselect.json). The comparison uses the same
572 non-SELECT statements as the [prior checkpoint](../2026-12-31-missing-routine-calls/nonselect.json).
Each SQL text mentions a name from the [nine-table snapshot](../2026-12-29-installed-targets/pending-tables.json).
Each run starts with no saved plans or cursor state. The second run
also supplies an explicitly empty public routine registry.

| Supplied facts | Prior decisions | Decisions | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: | ---: | ---: |
| Tables | 410 | 413 | 326 | 87 | 159 |
| Tables and registry | 436 | 439 | 326 | 113 | 133 |

All earlier decisions were preserved. The positions below are zero-based
indices in this filtered population. The counts describe static analysis
with those inputs. They do not measure grammar coverage.

| Index | Upstream source | New judgment |
| ---: | --- | --- |
| 76 | `create_view.sql` line 671 | `tt16v` stores two bigint attributes and one named composite |
| 77 | `create_view.sql` line 676 | `tt17v` compares a row with its correlated value and stores two bigint attributes |
| 333 | `plancache.sql` line 93 | The temporary view `v1` stores one nullable integer attribute |

## When a row stays intact

```sql
CREATE VIEW tt16v AS SELECT * FROM int8_tbl i, LATERAL (VALUES (i)) ss;
CREATE VIEW tt17v AS SELECT * FROM int8_tbl i WHERE i IN (VALUES (i));
```

[Scope analysis](../../../../SQLean/SuppliedCompositeScopes.lean) resolves
a bare column name before trying a whole-row reference. For a table alias,
the row type keeps the original schema and table name. In the first view,
`column1` has type `public.int8_tbl`. The inner range supplies a row even
when both fields are null. The [storage rule](../../../../SQLean/SuppliedCompositeView.lean)
marks every view attribute nullable. In contrast, `VALUES (i.*)` expands
the two fields before assigning `column1` and `column2`.

The second view compares the same named row type on each side of
`IN`. All four seeded rows survived, including `(NULL,NULL)`. Changing
the alias and both bare references to `q1` selects a bigint column.
Only the two rows with non-null `q1` survived. Distinct named types
remain deferred because creation can succeed even when a comparison
will later fail. The checker rejects duplicate view attributes with
`42701` and excess aliases with `42601` after deriving the query.

The [composite replay](supplied-composite-views.json) covers 19 views
and their 19 standalone queries in original and rendered SQL. It checks
76 native outcomes and 86 static contexts. Of the latter, 30 gain
valid judgments, four gain invalid judgments and 52 retain their
previous reports.

## Fresh and existing temporary views

```sql
CREATE OR REPLACE TEMP VIEW v1 AS
SELECT 2+2+4+(SELECT max(unique1) FROM tenk1) AS f1;
```

[The temporary view checker](../../../../SQLean/SuppliedTempAggregateView.lean)
derives the scalar subquery and its aggregate scope in the definition's
catalog. With just the tables, the default temporary namespace is empty
and creation is allowed. The result reports `viewReplaced = false`.
A second test supplies the live session's temporary schema, prior view
descriptor and ownership. It also checks a fully specified namespace.

The [replacement replay](supplied-temp-aggregate-views.json) runs
`plancache.sql` lines 79, 89 and 93 in sequence. The view and its
composite type retain their PostgreSQL OIDs. The final query yields 37
with a maximum of 29 and null with no input rows. The checker reports
`viewReplaced = true` with the compatible prior descriptor. A changed
column name or type, insufficient privileges and a missing replacement
clause cannot establish this successful transition. Across 34 native
checks and 32 static contexts, eight previously deferred judgments
become valid and 24 reports remain unchanged.

## Boundaries and verification

The [shared creation checks](../../../../SQLean/SuppliedView.lean)
require an available public name for a new ordinary view. These checks
assume stock catalog precedence and ordinary public tables. The
temporary checker uses separate namespace and replacement rules.
Index 75 still needs type information about `nestedcomposite`. An empty
routine registry says nothing about that type's existence.

The [Lean examples](../../../../Tests/SuppliedRelation.lean) exercise
the original SQL, grammar actions, descriptors and rejection boundaries.
The [CI workflow](../../../../.github/workflows/ci.yml) runs the
[composite driver](../../../../scripts/check_supplied_composite_views_cli.py)
and the [temporary view driver](../../../../scripts/check_supplied_temp_aggregate_views_cli.py).
Both accept `--prior-binary` for direct comparison with the previous
executable. The separate [empty table replay](supplied-statements.json)
retains all 37,385 judgments. The [verification record](verification.json)
identifies the local artifacts and checks for this stage.
