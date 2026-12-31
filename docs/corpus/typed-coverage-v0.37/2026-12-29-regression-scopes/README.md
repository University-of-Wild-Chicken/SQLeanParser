# Nested queries, joins and row types in the nine-table replay

This [PostgreSQL 16.15 comparison](regression-tables.json) reuses the
[previous 557 SELECT texts](../2026-12-29-regression-tables/README.md).
They have 555 distinct canonical spellings. A case-insensitive word search
for one of the [nine table names](../2026-12-29-installed-targets/pending-tables.json)
also matches comments and strings. Each row below uses the same SQL.

| Catalog supplied to SQLean | Earlier decisions retained | New valid | New invalid | Total valid | Total invalid | Unsupported |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Nine tables | 459 | 45 | 2 | 462 | 44 | 51 |
| Nine tables and an explicit empty user routine registry | 499 | 46 | 9 | 462 | 92 | 3 |

The first configuration decides **506 of 557** (90.8%). The second decides
**554 of 557** (99.5%). All 47 new decisions in the first are also among
the 55 new decisions in the second. Both cover all 462 successful PostgreSQL
descriptions in this particular database. The figures measure this cohort
and these catalog assumptions only.

## What changed

* A whole-row reference can retain the type of its underlying table
  through a lateral subquery. The comparison resolves the table's row
  type from the live PostgreSQL catalog and checks the qualified name
  and identity returned by SQLean. An alias on a join hides the child
  names. Null extension affects the correct side of an outer join.
* Nested scopes bind outer columns in quantified comparisons, scalar
  subqueries and common table expressions. Aggregate ownership follows
  the query level of the referenced columns. Ambiguous outer names and
  misplaced aggregates now have distinct refutations.
* The grouped SELECT INTO checker uses the certified source columns to
  construct the destination table. It verifies the namespace and resulting
  environment. Separate synthetic cases execute in rollback-only transactions
  to compare the created table, column type and nullability.
* A missing input to a stock function taking regclass can be refuted when
  the caller supplies the complete relation and routine inventories.
  A matching user function taking text can change the outcome. The tests
  install such an overload in an isolated database.

## Examples

Use the inventory's `schema` object with `--assurance contract --schema tables.json`.
For the second configuration, add
`"routineRegistry":{"searchPath":["public"],"definitions":[]}` beside
`tables`. Each example was checked separately under both configurations.

| SQL | Result |
| --- | --- |
| `SELECT t.q2, count(u.*) FROM int8_tbl t LEFT JOIN int8_tbl u ON t.q2=u.q1 GROUP BY t.q2 ORDER BY 1` | Valid, two bigint columns |
| `SELECT (WITH cte(foo) AS (VALUES(f1)) SELECT (SELECT foo FROM cte)) FROM int4_tbl` | Valid, integer |
| `SELECT * FROM (int8_tbl a JOIN int4_tbl b ON a.q1=b.f1) j(x,y,z), LATERAL (SELECT j.x) t` | Valid, renamed join columns and a lateral reference |
| `SELECT length(stringu1) INTO parallel_write FROM tenk1 GROUP BY length(stringu1)` | Valid, creates a one-column table |
| `SELECT * FROM int8_tbl x CROSS JOIN (int4_tbl x CROSS JOIN LATERAL (SELECT x.f1) ss)` | Invalid, ambiguous reference, `42P09` |
| `SELECT 1 FROM tenk1 a, LATERAL (SELECT max(a.unique1) FROM int4_tbl b) ss` | Invalid, misplaced aggregate, `42803` |
| `SELECT unique1, unique2, nextval('testseq') FROM tenk1 ORDER BY unique2 LIMIT 10` | Deferred with tables alone. The empty registry permits a missing relation refutation, `42P01` |
| `SELECT row(i.*::int8_tbl)::nestedcomposite FROM int8_tbl i` | Deferred in both configurations. The test database lacks the type, `42704` |

## Boundaries and evidence

The remaining zero-based indices with the empty registry are 72, 152 and
153. The upstream fixture creates `nestedcomposite` before query 72.
Neither inventory states which additional types are visible. Queries 152
and 153 use grouped whole rows from an aliased join. PostgreSQL 16.15
itself returns `XX000` on Parse in the test database. Both stay unsupported.
The tables-only inventory has another 48 deferrals on this database,
including 43 `42883`, three `42P01` and two `42703` observations.

The [replay driver](../../../../scripts/check_regression_tables_cli.py) checks
source and printed SQL, using 1,114 native Parse/Describe observations and
2,228 typed forms. It compares the exact static reports for all earlier
decisions. It also checks both public assurance tiers directly on the
previously added and newly decided cases, with 472 checks under tables
alone and 840 with the registry. At indices 177 and 203 the expanded
checker reports integer families. The contract checks the exact widths.

Four additional test sets check 240 contexts, including deliberately
unsupported boundaries. They are separate from the 557 regression texts.

| Controls | Valid | Invalid | Unsupported |
| --- | ---: | ---: | ---: |
| [Whole rows and aggregates](supplied-row-aggregates.json) | 86 | 4 | 18 |
| [Composite scopes](supplied-composite-scopes.json) | 16 | 0 | 18 |
| [Nested scopes](supplied-nested-scopes.json) | 22 | 3 | 13 |
| [Joins, grouped destinations and relation inputs](supplied-join-scopes.json) | 26 | 11 | 23 |

The separate [empty-table replay](supplied-statements.json) preserved all
37,385 earlier decisions. [Local verification](verification.json) identifies
the source and executable hashes, integration drivers, polymorphic SQL
checks and comparisons repeated after cleanup.
