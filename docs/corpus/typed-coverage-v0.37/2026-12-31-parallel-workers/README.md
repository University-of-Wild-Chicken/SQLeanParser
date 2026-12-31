# ALTER TABLE parallel worker settings on PostgreSQL 16.15

The [catalog replay](nonselect.json) resolves seven statements from the
[prior checkpoint](../2026-12-31-utility-bodies/nonselect.json). The
572 upstream non-SELECT inputs each mention a table in the same
[nine-table catalog](../2026-12-29-installed-targets/pending-tables.json).
Each statement is checked independently, without plan or cursor state.

| Supplied facts | Prior decisions | Decisions | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: | ---: | ---: |
| Tables | 431 | 438 | 349 | 89 | 134 |
| Tables and empty public routine registry | 457 | 464 | 349 | 115 | 108 |

All seven new decisions are valid under the stated assumptions. The
indices are zero-based positions in this filtered population.

| Position | Upstream file and line | Target | Edit |
| ---: | --- | --- | --- |
| 24 | `aggregates.sql` 1244 | `tenk1` | SET 4 |
| 448 | `select_parallel.sql` 82 | `tenk1` | SET 4 |
| 454 | `select_parallel.sql` 108 | `tenk2` | SET 0 |
| 457 | `select_parallel.sql` 118 | `tenk2` | RESET |
| 458 | `select_parallel.sql` 124 | `tenk2` | SET 2 |
| 464 | `select_parallel.sql` 173 | `tenk1` | SET 0 |
| 465 | `select_parallel.sql` 174 | `tenk2` | SET 1 |

## What the proof establishes

The [rule](../../../../SQLean/SuppliedParallelWorkers.lean) checks that
the target resolves to exactly one supplied public table. It assumes
a permanent ordinary heap, stock lookup, no inheritance or partitioning
and an owner authorized to alter it. For this single action it checks
the existing [relation alteration rules](../../../../SQLean/RelationAlterContract/Spec.lean)
on an isolated heap. An explicit `relationAlterState` continues to use
the detailed transition checker.

The compact catalog omits old storage parameters. The report therefore
describes the requested key, target, reset flag and value. On success
`Request.agrees` connects the edit to the existing option update for
any old list. `Request.key` proves that SET installs exactly one value
and RESET removes the key. `Request.frame` proves the other options
remain in the same order. An invalid request has no successor. The
contract does not predict the number of workers the planner will use.

## Verification

The [driver](../../../../scripts/check_supplied_parallel_workers_cli.py)
checks 17 statements in source and canonical form against PostgreSQL
with two initial option sets. The first starts empty. The second sets
`fillfactor=79`, `autovacuum_enabled=false` and `parallel_workers=7`
on both tables. All 68 native checks inspect both tables and verify
rollback. Boundary cases include 0 and 1024, and the `22023` rejections
for −1 and 1025.

The [CLI report](supplied-parallel-workers.json) covers 63 contexts,
126 typed checks and 252 direct checks across both assurance tiers.
Eighteen receive new valid judgments and four receive new invalid
judgments. The other 41 keep their prior reports. Controls include
full alteration state, alternate lookup paths, missing targets, mixed
options, guarded actions and unsupported metadata.

[Lean examples](../../../../Tests/SuppliedRelation.lean) cover the
public proof API and its boundaries. The [empty table replay](supplied-statements.json)
preserves all 37,385 outcomes. The [verification record](verification.json)
identifies the exact inputs, executables and checks for this stage.
