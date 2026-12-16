# PostgreSQL 16.15 query projections and SQL bodies

The [checkpoint](checkpoint.json) covers 37,807 distinct SQL slices from 286 upstream files at revision `f0595c3d839debdb140903621c1b44a4f4d86256`. SQLean constructs typed ASTs for all 37,385 statements accepted by the native parser. Canonical SQL retains the native root kind and acceptance result. For 34,147 pairs the native raw trees also agree.

| Initial static judgment | [Previous](../2026-12-15-catalog-types/README.md) | Current | Change |
| --- | ---: | ---: | ---: |
| Valid | 9,423 | 9,568 | +145 |
| Invalid | 27,740 | 27,817 | +77 |
| Unsupported | 222 | 0 | −222 |
| Decided | 37,163 | 37,385 | +222 |

This result covers a fixed population under the initial catalog. A decision may concern registration, query analysis or an earlier error. The [open index](open-obligations.tsv) keeps SQL and PL/pgSQL body occurrences separate. Other inputs including [generated grammar pairs](production-pairs.json) can still give unsupported results.

## New decisions

The [cumulative replay](postgresql-static-progress.json) adds 222 observations to the previous 21,025. Each addition has independent native observations for both spellings. Both public assurance modes agree on each outcome, profile and diagnostic.

| Family | Valid | Invalid |
| --- | ---: | ---: |
| SELECT | 100 | 65 |
| EXPLAIN | 27 | 4 |
| Views | 11 | 3 |
| PREPARE | 3 | 0 |
| CREATE TABLE AS | 4 | 0 |
| INSERT | 0 | 2 |
| DELETE | 0 | 1 |
| CREATE SUBSCRIPTION | 0 | 1 |
| CREATE TABLESPACE | 0 | 1 |

The [SELECT comparison](initial-relation-audit.json) now accounts for all 1,088 queries open at the [function checkpoint](../2026-12-15-functions/README.md). Parse and Describe returned 892 descriptors and 196 errors. A second comparison of 13,088 previously decided SELECTs found no changes to outcomes, diagnostics, labels, types, nullability or collations. Forty-four use a different profile. The [tier audit](open-assurance.tsv) has no remaining unsupported source statements.

- [Lateral sources](../../../../SQLean/LateralContract/Spec.lean) use left-to-right visibility. [Grouping](../../../../scripts/check_grouping_cli.py) and [aggregate levels](../../../../scripts/check_aggregate_levels_cli.py) test scope, ordering and output types.
- [Window expressions](../../../../SQLean/WindowContract/Spec.lean), [recursive projections](../../../../scripts/check_recursive_projections_cli.py) and [table calls](../../../../scripts/check_table_call_projections_cli.py) have separate restrictions on operands, recursion and column lists.
- [Stock relations](../../../../scripts/check_initial_system_relations_cli.py) have an independent catalog comparison. Views and prepared queries have registration checks. A destination descriptor alone cannot establish the contents of a populated table.
- [Native comparisons](../../../../scripts/check_postgresql_static_progress.py) check the malformed subscription port in an isolated environment and a tablespace failure for a missing location. Both contracts depend on the specified local conditions.

## Routine bodies

The [definition replay](definition-replay.tsv) covers 434 SQL declarations. It retains 431 typed bodies, two malformed inputs and one two-string AS clause. The initial check accepts 163 and rejects 181. The other 90 require invocation types. Each has a result derivation after binding, with additional operation or caller premises for 28.

For 19 of the 90, [SymbolicBody](../../../../SQLean/RoutineContract/SymbolicBody.lean) also proves a value-level result on entry for every admissible frame, including NULL cells. These 19 include 126 of the [678 argument vectors](sql-polymorphic-families.json). Across all 90 bodies, PostgreSQL matched 621 successful descriptors and 57 rejections. The [concrete](polymorphic-source-calls.json) and [additional](sql-additional-invocations.json) calls overlap this evidence.

The initial body checks on 585 direct PL/pgSQL inputs accept 307, reject 222 and defer 56. All 509 that register or compile successfully have a body judgment. Of the 56 deferred, 49 fail registration and seven fail inline compilation. Under [supplied catalogs](plpgsql-catalog-bodies.json), 41 ran successfully, 13 produced the predicted errors and two failed compilation with 42601. The [routine guide](../../../routine-body-contract.md) records the catalog, value and execution assumptions.

## Independent checks

The parser SHA-256 is `40231d972d051c7d80f6a24cfd6f4b3539fd1b1602d17ae7153485846b40de27`. The generated probes below are distinct from the upstream statement population. The negative counts include generic diagnostics.

| Generated queries | Matching descriptors | Matching rejections | Unsupported |
| --- | ---: | ---: | ---: |
| Row expressions | 2,145 | 2,292 | 1,077 |
| Scalar expressions and aggregates | 814 | 694 | 1,776 |

The separate application replay has 268 matching descriptors, six preparation errors and two static rejections.

All 282 local integration checks passed after updating three tests for the new named argument and recursive query profiles. Both Lean suites, 1,539 Python tests and 89 fixture checks passed. The Lean 4.34.0 trust audit covered 102,823 declarations including 35,565 theorems. All 734 trust inputs and 729 artifacts matched the saved hashes. The 21,025 previous observations retained every field. The checkpoint and indexes reproduced byte for byte. Removing 8,017 ignored intermediates preserved the four executable hashes, and all 249 post-cleanup smoke checks passed.
