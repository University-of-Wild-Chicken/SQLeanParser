# PostgreSQL 16.15 catalog types and registration

The [checkpoint](checkpoint.json) uses 37,807 distinct SQL slices from 286 upstream files at PostgreSQL revision `f0595c3d839debdb140903621c1b44a4f4d86256`. The parser constructs typed ASTs for all 37,385 native acceptances. Source and canonical SQL have the same native root kind and acceptance result. For 34,147 pairs the native raw trees also agree.

| Initial static judgment | [Previous](../2026-12-15-records/README.md) | Current | Change |
| --- | ---: | ---: | ---: |
| Valid | 9,192 | 9,423 | +231 |
| Invalid | 27,687 | 27,740 | +53 |
| Unsupported | 506 | 222 | −284 |
| Decided | 36,879 | 37,163 | +284 |

The initial catalog decides 99.41% of the accepted source population. The [open index](open-obligations.tsv) tracks individual statements, SQL invocation types and PL/pgSQL catalog requirements separately. A source occurrence may appear in more than one population.

## New decisions

The [cumulative replay](postgresql-static-progress.json) retains 20,741 prior observations and adds 284. Each addition has independent PostgreSQL observations for the original and canonical forms. Both public modes agree on the outcome, profile and diagnostic for each spelling.

| Family | Valid | Invalid |
| --- | ---: | ---: |
| SELECT | 124 | 8 |
| EXPLAIN | 7 | 0 |
| Views | 2 | 0 |
| CREATE TABLE AS | 23 | 0 |
| Extensions and LOAD | 41 | 4 |
| Roles and schemas | 25 | 17 |
| C routines | 3 | 2 |
| Subscriptions | 1 | 8 |
| Statistics | 1 | 3 |
| Other declarations and alterations | 4 | 11 |

The [SELECT comparison](initial-relation-audit.json) tracks the 1,088 queries that were open at the [function checkpoint](../2026-12-15-functions/README.md). It now includes 792 successful analyses and 131 rejections. PostgreSQL describes 100 of the remaining 165 and rejects 65. No query runs during Parse and Describe. An independent comparison of previously decided SELECTs found no changes to outcomes, diagnostics, labels, types, nullability or collations. Forty decisions use a different profile.

- [Scalar input rules](../../../../SQLean/SelectContract/LiteralInput.lean) and [controls](../../../../scripts/check_stock_scalar_inputs_cli.py) cover vector elements, money, network and catalog types, contextual literals, and calls with typed array arguments. The comparison rules distinguish input coercion from common result types.
- [Aggregate signatures](../../../../SQLean/AggregateContract/Spec.lean) include statistical pairs, range and multirange results, JSON object variants and count comparisons. [Table calls](../../../../scripts/check_stock_table_inputs_cli.py) verify stock descriptors, including control information and logical slot changes. An output shape alone predicts neither slot availability nor a server setting.
- The [record contract](../../../../SQLean/RecordContract.lean) tracks field names through nested rows and subqueries. The [registration replay](../../../../scripts/check_postgresql_static_progress.py) compares both record-valued views with their catalog columns inside rolled-back transactions.
- The [transfer replay](../../../../scripts/check_initial_transfer_cli.py) separates destination registration from query execution and resulting row contents. The [package inventory](../../../../scripts/initial_packages.py) binds extension and library claims to the pinned installation. [Subscription checks](../../../../scripts/check_initial_replication_cli.py) avoid contacting publishers.

The [tier comparison](open-assurance.tsv) keeps the 222 unsupported statements in the denominator. PostgreSQL described 100 queries, including 73 that the expanded checker rejected. The comparison also found five expanded successes with a native descriptor. The expanded checker alone cannot establish declarative validity or invalidity.

The ordinary table DDL profile now handles four declarations using inet or money that previously used the storage profile. For all 17 ordinary table creations in this comparison, [the replay](../../../../scripts/check_postgresql_static_progress.py) also supplies the storage checker with the native namespace and physical inventory captured immediately before each command. It compares both column lists with PostgreSQL, checks the richer storage projection and rolls back. The storage results in these rows depend on that additional inventory.

## SQL

The [definition replay](definition-replay.tsv) covers 434 declarations. Of those, 431 have typed bodies. Two malformed bodies and one two-string AS clause are represented at declaration level. Under initial conditions 163 bodies are accepted, 181 rejected and 90 need invocation types.

All 90 conditional occurrences now have output type derivations. [OutputShape](../../../../SQLean/RoutineContract/OutputShape.lean) covers 62 after binding. [GuardedOutput](../../../../SQLean/RoutineContract/GuardedOutput.lean) covers 28 with generated integer indices, caller record requirements, operation predicates or procedure output rules. Its equality, ordering, minimum, homogeneous addition, integer offset and assignment predicates are checked independently against the [call replay](sql-polymorphic-families.json). All 621 successful result descriptors and 57 first failures match over 678 argument vectors. These observations overlap the [concrete](polymorphic-source-calls.json) and [additional](sql-additional-invocations.json) calls.

The conditions matter. A date can accept an integer offset but cannot be added to another date. The predicate theorem relates each executable test to its proof premise. Neither a successful binding nor a return-type derivation establishes successful execution for arbitrary values.

## PL/pgSQL

All 509 direct programs that register or compile successfully under initial conditions have a body decision. The initial profile gives 307 positive and 222 negative results. Of the 56 others, 49 failed registration and seven failed inline compilation.

The [supplied-catalog comparison](plpgsql-catalog-bodies.json) accounts for all 56 by location and source hash. Both spellings agree on 47 registrations and seven inline compilations. Of those 54 programs, 41 ran successfully and 13 produced the predicted errors. The other two failed compilation with 42601. No execution was attempted for them.

The [routine guide](../../../routine-body-contract.md) records which checks depend on caller values, type descriptors, runtime constraints and installed extensions. Examples include a local table for the foreign trigger, an integer stand-in for an identity function and exactly one argument value for the dynamic relation name. These are supplied-environment results.

The logical slot wrapper illustrates the distinction between a typed body and an executable call. With an explicit empty relation snapshot, the query has a valid result descriptor while registration still needs a creation catalog. On first invocation under the pinned fresh server settings, logical decoding requires a different WAL level and fails with SQLSTATE `55000`. The [replay](../../../../scripts/check_initial_pl_bodies_cli.py) checks both outcomes separately.

## Local verification

The parser SHA-256 is `0c25ec8881a0c53ff9920f1522077c7e83a33fb54adc95947bbbdd1cc4cb2bc1`. The Lean 4.34.0 audit checked 100,090 declarations including 35,251 theorems.

The local generated tests are separate from the upstream population. Among 5,514 row expressions, the checker matched 2,145 result descriptors and 2,292 rejection decisions, with 1,077 unsupported. Among 1,855 scalar expressions it matched 420 descriptors and 593 rejections, with 842 unsupported. These counts include generic negative diagnostics. The application replay has 268 matching descriptors, six preparation errors and two static rejections.

Local verification finished December 16. All 275 integration commands passed. After the comparison with the previous checkpoint exposed four missing storage receipts, the cumulative replay was repeated with the independent storage check. All 20,741 earlier receipts retained every field. Both Lean suites, 1,534 Python tests and 89 fixture checks passed. All 714 trust inputs and 709 audited artifacts matched their recorded digests before cleanup. Removal of 7,797 ignored Lean intermediates left the four executables unchanged. All 311 post-cleanup smoke checks passed.
