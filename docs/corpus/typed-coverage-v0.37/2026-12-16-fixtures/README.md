# PostgreSQL 16.15 local fixture decisions

The [previous replay](../2026-12-16-entries/README.md) left 123 local statements undecided. The [current replay](postgresql-local-fixture-coverage.json) gives 94 positive and 29 negative decisions for those inputs. One previously rejected timestamp is valid at the UTC lower limit. Every other decided position retains its status and diagnostic. See `sinceEntries` for the previous report hash, transitions and correction.

| Population | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Local fixture statements](postgresql-local-fixture-coverage.json) | 4,371 | 4,596 | 0 |
| [Original outer statements](literal-statement-coverage.json) | 3,147 | 5,806 | 0 |
| Original body invocations | 75 | 37 | 50 |
| [Additional outer statements](additional-statement-coverage.json) | 473 | 467 | 0 |
| Additional body invocations | 1 | 0 | 3 |

The [local selection](../2026-12-16-obligations/local-fixture-statements.tsv) contains 9,390 distinct texts from 411 files. PostgreSQL's raw parser accepted 8,967 and rejected 423. SQLean built a typed AST for every accepted text, each analyzed as a fresh PostgreSQL script. Some texts came from other dialects. A missing table or parameter can explain a negative decision under these assumptions. The [replay](../../../../scripts/check_local_fixture_coverage.py) checks raw acceptance for the entire set. The focused checks below compare static results with native analysis or isolated execution.

## What changed

* The [temporal checks](../../../../scripts/check_temporal_boundaries_cli.py) cover 63 new decisions, one correction and 22 neighboring cases. A separate 1,799-pair comparison checks time input, leap seconds, zone syntax, and both representable timestamp limits. It includes 24 instants bracketing the cutoffs for six named zones. Under the pinned server settings, PostgreSQL accepts 1,168 and rejects 631. The corrected input `s3723` is local time `4714-11-23 16:00:00-08 BC`. Its UTC instant is exactly the first representable timestamp. The test checks one microsecond on either side.
* The [system catalog comparison](../../../../scripts/check_initial_catalog_vectors_cli.py) covers 28 fixture cases and 45 neighboring inputs. The [query comparison](../../../../scripts/check_initial_query_obligations_cli.py) adds nine decisions, including recursive anchors, aggregate comparisons and table function outputs. Parse and Describe inspect types without running the replication slot operation.
* The [table checks](../../../../scripts/check_fixture_table_defaults_cli.py) cover ten declarations and 14 controls. The [composite and operator checks](../../../../scripts/check_initial_composite_operator_cli.py) cover 13 declarations, including lookups that depend on earlier missing functions.
* Separate [column checks](../../../../scripts/check_column_repetitions_cli.py) retain repeated clauses in the raw AST and distinguish conflicting defaults, redundant constraints and failures that precede column validation. The [prefix operator checks](../../../../scripts/check_initial_prefix_operators_cli.py) distinguish PostgreSQL prefix operators from SQLite parameter markers even across comments.

## Routine bodies

The [SQL helper comparison](../../../../scripts/check_information_sql_bodies_cli.py) checks 11 information schema functions and four SQL bodies stored in the initial procedure catalog. It verifies 35 successful and 42 failed specializations. In the negative controls, registration succeeds before invocation encounters a missing column, parameter, function or operator. Seven concrete element types exercise each of the six failure paths.

The [definition index](definition-replay.tsv) and [conditional invocation index](open-obligations.tsv) preserve 90 polymorphic SQL bodies and 56 PL/pgSQL bodies that need additional evidence. The [SQL specializations](sql-polymorphic-families.json) and [PL/pgSQL entry conditions](plpgsql-entry-contracts.json) record their respective assumptions. These are separate from the outer statement counts. The [checkpoint](checkpoint.json) reports the fixed upstream populations, which overlap. It does not establish completeness for arbitrary catalogs, new statements, or runtime-generated commands.

## Verification

The parser SHA-256 is `e075532cb7af426b15305c18c584f7f1b488b44e3ba30e480f842b59fe682583`. Both Lean suites, the trust audit and 1,563 Python tests passed. All 360 distinct integration checks passed after the static replay and session checks were rerun with the updated time-zone inventory. The audit matched 787 inputs and 782 compiled artifacts. The 21,247 [earlier observations](postgresql-static-progress.json) and 13,253 SELECT descriptors stayed unchanged. A second generation reproduced the checkpoint and both indexes byte for byte. Cleanup removed 8,600 intermediate files. All four executables retained their hashes and passed 252 smoke checks.
