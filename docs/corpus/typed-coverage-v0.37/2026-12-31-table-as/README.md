# Table and materialized view creation on PostgreSQL 16.15

The [catalog replay](nonselect.json) resolves the last 15
`CreateTableAsStmt` inputs in the [previous checkpoint](../2026-12-31-composite-views/nonselect.json).
This filtered population contains 572 upstream non-SELECT statements
whose text mentions a name from the [nine-table catalog](../2026-12-29-installed-targets/pending-tables.json).
Each input starts from that catalog without plan or cursor state.
The second run explicitly supplies an empty public routine registry.

| Supplied facts | Prior decisions | Decisions | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: | ---: | ---: |
| Tables | 413 | 428 | 339 | 89 | 144 |
| Tables and registry | 439 | 454 | 339 | 115 | 118 |

All earlier judgments are unchanged. The 15 changes are the same in
each run. These are decisions about creation under the stated catalog
assumptions. The table below groups the zero-based replay positions.

| Positions | Source and target | Result |
| --- | --- | --- |
| 36, 331, 332, 423 | Temporary copies of `int8_tbl` | Two nullable bigint attributes, including ordered and limited queries |
| 47, 65, 291 | Public projections from `tenk1` and `onek` | Source types and collations retained |
| 68 | `dupindexcols` | Integer identifier and text with C collation |
| 72 | `quad_point_tbl` | The binary point constructor stores one `pg_catalog.point` attribute |
| 282 | Temporary `xx1` | Two integer attributes for a column and its negation |
| 488 | `prevstats` | Six bigint counters and a timestamp with time zone |
| 540, 544 | `onek2` and `tenk2` | Both names already exist in this snapshot, so PostgreSQL reports `42P07` |
| 567, 570 | Grouped `length(stringu1)` in a table and a materialized view | Both store a nullable integer. The materialized view retains the defining query |

## What the proof establishes

[SuppliedTableAs](../../../../SQLean/SuppliedTableAs.lean) retains the
written target, query, aliases, kind and data request. A certificate
derives the source columns before checking the target. If a query
references a missing column, an occupied target cannot by itself
justify a duplicate-relation error. The [point rule](../../../../SQLean/SuppliedPoint.lean)
checks the two column bindings and implicit conversions to double
precision. The statistics query uses the explicitly qualified
`pg_catalog` sources. The grouped queries reuse the
[grouping derivation](../../../../SQLean/SuppliedGroupExpressions.lean).

The namespace includes the supplied tables, their named indexes, row
types and implicit arrays. The [creation rule](../../../../SQLean/SelectIntoContract/Spec.lean)
checks the target and derives the new columns after applying aliases.
The output distinguishes a permanent table, a session's temporary table
and a materialized view. A logical `pg_temp` identifies the current
session's namespace without choosing a backend number. Only ordinary
tables with a physical schema have a reusable `outputCatalog`.

The contract assumes ordinary permanent public sources, stock catalog
precedence and built-ins, source read privileges and public creation
privileges. Temporary creation is allowed by default. An explicit
temporary descriptor can supply a physical namespace or deny creation.
The compact rule leaves physical placement, row evaluation, population,
refresh and concurrent changes outside the proof. The
[materialization contracts](../../../materialization-ddl.md) describe
the separate rules for richer snapshots.

## Verification

The [driver](../../../../scripts/check_supplied_table_as_cli.py) checks
source fingerprints and reconstructs the original inputs from the
pinned manifest. The [report](supplied-table-as.json) records 58 native
checks across source and canonical SQL, 184 typed checks and 368 direct
assurance checks. Of 92 static contexts, 35 gain valid and nine gain
invalid judgments. The other 48 retain their reports, including 43
that remain unsupported. The context count includes both catalog modes,
aliases, negative controls and explicit temporary schema cases.

PostgreSQL checks include descriptor order, types, collation, nullability,
kind, persistence, row multiplicity and `WITH NO DATA`. A limit without
ordering allows any matching submultiset of the requested size. The
statistics values depend on the running server, so only the descriptor
is compared for that query. The [destination source checks](../../../../scripts/check_destination_sources_cli.py)
also compare live ordinary table and materialized view attributes for an
already present source. [Lean examples](../../../../Tests/SuppliedRelation.lean)
cover the proof API, aliases, namespace collisions and invalid inputs.

The independent [empty table replay](supplied-statements.json) retains
all 37,385 decisions. The [verification record](verification.json) ties
these local results to the source files and tested executables.
