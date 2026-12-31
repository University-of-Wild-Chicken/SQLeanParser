# SQL wrappers and aggregate views on PostgreSQL 16.15

The [replay](nonselect.json) uses the same 572 upstream non-SELECT
statements as the [previous checkpoint](../2026-12-31-parameter-inference/nonselect.json).
Each mentions a name from the [nine-table catalog](../2026-12-29-installed-targets/pending-tables.json).
Each starts with a fresh snapshot and no saved plans or cursor state.

| Supplied facts | Previous decisions | New valid | New invalid | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Nine tables | 409 | 1 | 0 | 323 | 87 | 162 |
| Nine tables with an explicitly empty public routine registry | 432 | 1 | 3 | 323 | 113 | 136 |

The four changes below use zero-based positions in the filtered inputs.
All previously decided inputs retained their judgments.

| Index | Upstream source | Result |
| ---: | --- | --- |
| 23 | `aggregates.sql` line 984 | `aggordview1` stores four nullable columns in both snapshots |
| 348 | `polymorphism.sql` line 988 | The first named call to `dfunc` fails with `42883` in the empty registry |
| 406 | `rangefuncs.sql` line 773 | The SQL validator cannot resolve `extractq2(t)` with `OFFSET 0` in the empty registry |
| 408 | `rangefuncs.sql` line 784 | The same lookup fails without the offset |

## When an application has no binding

[SuppliedDefinitionCalls](../../../../SQLean/SuppliedDefinitionCalls.lean)
checks the declared input row and output type before resolving a one-argument
SQL wrapper. The function being defined is visible to its own SQL validator.
A call can also select an attribute of a composite parameter. The proof
rules out those bindings as well as catalog functions, type conversions
and user routines. It requires an explicit empty public registry and the
stock PostgreSQL search path. Supplying only table descriptions leaves
the wrappers deferred.

For an ordinary view, the proof refers to the original SELECT. It checks
the view target, range source, earlier targets and arguments before ruling
out the first unresolved function. A bad column in a later target cannot
replace that first error. A missing column in an earlier target or in the
arguments prevents this derivation.

The [call replay](missing-routine-calls.json) checks 35 contexts and
52 native CREATE attempts across source and printed SQL. The three
upstream statements fail with `42883` when their callees are missing.
After installing the corresponding functions, PostgreSQL accepts all
three and returns the expected values. A fourth variant has a bad column
after the first call. PostgreSQL reports `42883` without the callee and
`42703` with it. The [argument replay](supplied-sql-arguments.json)
also preserves the prior projections and checks six catalog boundaries.

## Resolving the source before the target list

An unqualified source can name a stock index even when a matching public
table exists. The view checker first resolves the source against the
[stock relation inventory](../../../../SQLean/InitialCatalog/Relations.lean).
An [index](../../../../SQLean/InitialCatalog/Administration.lean)
in that position justifies `42809` before any missing function error.

The `indexInventory` section of the call replay gets all 124 index names
from PostgreSQL 16.15 and creates a matching public table for each name.
All 248 source and printed forms received `42809` from both systems.
A separate set of 37 contexts checks named and positional calls, explicit
qualification, an ordinary catalog table and incomplete or unrecognized
metadata. Explicitly naming the public table lets PostgreSQL reach the
unresolved call and report `42883`. The compact checker keeps its prior
deferral for those qualified inputs.

## Storing an aggregate view

[SuppliedAggregateView](../../../../SQLean/SuppliedAggregateView.lean)
checks the public namespace, base table and target before deriving the
query output. The stored descriptor applies the view aliases, collation
rules and nullability. The proof requires stock resolution of aggregates,
operators and casts. It covers an ordinary persistent view and supplies
no replacement or temporary-view transition.

The [view replay](supplied-aggregate-views.json) checks 23 contexts and
18 native CREATE attempts. Stored types for `ten`, `p50`, `px` and
`rank` are integer, integer, integer and bigint. Rows seeded in two
groups exercise an ordered percentile, a filtered percentile with no
qualifying row in one group, and hypothetical rank. The observed rows
are `(1,100,100,2)` and `(2,300,NULL,1)`. An alias variant and an
ordinary grouped count also succeed. The driver checks conflicting
names, invalid attributes, unavailable tables and extra catalog keys.

## Reproduction

Both modules expose `parsePostgreSQL?` with the source parse equation
and successful grammar action checks. The [Lean examples](../../../../Tests/SuppliedRelation.lean)
exercise bindings and counterexamples. The [CI workflow](../../../../.github/workflows/ci.yml)
runs the [missing-call driver](../../../../scripts/check_missing_routine_calls_cli.py)
and [aggregate-view driver](../../../../scripts/check_supplied_aggregate_views_cli.py).
Both accept `--prior-binary` to compare the full prior reports with
the candidate.

The separate [empty table replay](supplied-statements.json) checks
37,385 accepted inputs. The [verification record](verification.json)
identifies the binaries and reports used for this stage.
