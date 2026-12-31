# Plan inputs and FETCH WITH TIES on PostgreSQL 16.15

The [plan replay](regression-explain.json) uses the same 327 EXPLAIN
statements and [nine table descriptors](../2026-12-29-installed-targets/pending-tables.json)
as the [previous replay](../2026-12-30-plans-and-bodies/README.md).
The second configuration adds an explicit declaration that no user
routines exist on the supplied search path.

| Supplied facts | Earlier decisions retained | Newly valid | Newly rejected | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Tables | 285 | 18 | 0 | 278 | 25 | 24 |
| Tables and empty routine registry | 306 | 18 | 3 | 278 | 49 | 0 |

PostgreSQL analyzed each source and its printed form, for 654 checks.
Each SQLean configuration checks both spellings. A valid plan requires
the child query to pass analysis. The certificate describes the plan
output and makes no claim about execution or cost.

* [Nested scopes](supplied-nested-inputs.json) account for eight of
  the new plans. Join aliases retain their column names and visibility.
  Existing composite row certificates keep their original catalog conditions.
* [Lateral series](supplied-lateral-series.json) account for five.
  The checker binds the series arguments against the visible inputs.
* [Set-valued targets and grouped destinations](supplied-plan-inputs.json)
  account for two and three respectively. Planning a destination without
  ANALYZE leaves the catalog unchanged.
* [Call resolution](supplied-call-precedence.json) accounts for the
  three additional rejections with SQLSTATE `42883`. With tables alone,
  24 plans remain open. PostgreSQL reported 22 missing functions and
  two missing relations for these inputs in the reference database.

## Pagination

[The FETCH replay](fetch-ties.json) pairs 16 queries with their view
definitions. PostgreSQL accepts Parse/Describe of the CREATE VIEW utility
statement before analyzing its query. The driver therefore executes each
view definition inside a transaction and rolls it back. It also describes
the query separately. A bare NULL count with WITH TIES raises `2201W`
in both checks. This corrects ten decisions across five pairs, including
the regression at `limit.sql:194`. The other 22 decisions are unchanged.
Four syntax controls check the ordering and locking restrictions.

The [validity relations](../../../../SQLean/SelectContract/Spec.lean)
exclude a bare NULL count for queries and set operands. Parameter
translation preserves this condition. Typed NULL casts, ordinary LIMIT
NULL and FETCH ONLY retain their PostgreSQL analysis behavior.

## Other populations

The [non-SELECT inventory](nonselect.json) contains 572 source inputs
matching a table name in the SQL text, including strings and comments.
It includes the plans and the corrected view. With tables alone 168
remain deferred. With the empty routine registry 149 remain deferred.
The [empty table replay](supplied-statements.json) keeps the decisions
for all 37,385 accepted source statements. These populations overlap.

[Local verification](verification.json) records executable and report
hashes, the SQL polymorphic family checks, and the checks repeated
after cleanup. The [workflow](../../../../.github/workflows/ci.yml)
runs the public drivers against the pinned server.
