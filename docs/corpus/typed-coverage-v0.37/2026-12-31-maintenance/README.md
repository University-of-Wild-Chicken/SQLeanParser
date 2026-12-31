# VACUUM and ANALYZE with supplied tables

PostgreSQL accepts each of ten more statements for both roles in
this replay. The owner performs the requested work. The observer
receives warning `01000` and skips the table. An ordinary table
descriptor alone cannot distinguish these outcomes.

The [comparison](nonselect.json) covers 572 upstream non-SELECT
statements that mention one of nine public tables. Each input starts
from the same snapshot. All ten changes are from deferred to valid.

| Supplied catalog | Previous decisions | Valid | Invalid | Deferred | Decisions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Tables | 458 | 379 | 89 | 104 | 468 |
| Tables and empty public routine registry | 501 | 392 | 119 | 61 | 511 |

| Replay positions | Source | Operation |
| --- | --- | --- |
| 425 | `select.sql` line 65 | `ANALYZE onek2` |
| 525, 528, 531, 534, 537 | `test_setup.sql` lines 55, 65, 75, 85, 107 | `VACUUM` on the float8, int2, int4, int8 and text tables |
| 539, 541, 543, 545 | `test_setup.sql` lines 139, 142, 165, 168 | `VACUUM ANALYZE` on onek, onek2, tenk1 and tenk2 |

## What a valid report means

The [certificate](../../../../SQLean/SuppliedMaintenance.lean)
requires a top-level command on an idle primary backend, one ordinary
public heap and no column list. The supplied tables must be visible,
without competing objects, partitions or descendants. The only option
it accepts is the standalone ANALYZE flag for VACUUM.

The CLI exposes both plans in `conditionalMaintenance`. The
`ifEligible` plan selects the table. The `otherwise` plan skips it
and records the warning. In a full role inventory, a superuser or a
role with the privileges of the table owner or database owner qualifies.
The [single-table theorem](../../../../SQLean/MaintenanceContract/Targets.lean)
and `Certificate.agrees` prove that every compatible explicit privilege
inventory selects the plan for its eligibility result. The catalog
projection preserves table definitions. Statistics, sampling and page
contents can change.

An explicit session or privilege inventory keeps its existing checks.
VACUUM inside a transaction receives `25001`. An already failed
transaction gives `25P02`. An explicit column list, repeated targets
or additional options need separate evidence.

## Verification

The [PostgreSQL driver](../../../../scripts/check_regression_maintenance_cli.py)
compares the original and canonical SQL for both roles. It checks
warnings and changes in per-table vacuum and analyze counters, then
compares the two projected plans with explicit role inventories.
The [report](regression-maintenance.json) covers 80 top-level commands,
40 commands in active transactions and 12 in failed transactions.

The parser checks cover 80 original contexts, 20 prerequisite controls,
48 additional controls and 76 explicit session contexts. The 296 typed
checks and 896 direct assurance checks include both SQL spellings.
The [closed catalog](../../../../scripts/check_closed_maintenance_cli.py)
and [production pair](../../../../scripts/check_maintenance_production_pairs_cli.py)
tests cover additional namespace, privilege and option boundaries.
The [Lean guards](../../../../Tests/SuppliedMaintenance.lean) exercise
the direct APIs and the relationship to the full scheduler.

The [empty table replay](supplied-statements.json) is a separate
population of 37,385 statements. The [verification record](verification.json)
identifies the executable, checks and reports after cleanup.
