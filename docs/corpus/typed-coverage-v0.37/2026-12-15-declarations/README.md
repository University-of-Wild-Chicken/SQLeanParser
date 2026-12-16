# PostgreSQL 16.15 declarations, queries and routine bodies

The [checkpoint](checkpoint.json) uses the same PostgreSQL source revision (`f0595c3d839debdb140903621c1b44a4f4d86256`) and the same 37,807 distinct slices as the [expression replay](../2026-12-15-expressions/README.md). All 37,385 native acceptances have structured ASTs. PostgreSQL assigns the original and canonical SQL the same root kind and SQLSTATE. Native raw trees agree exactly on 34,147 pairs.

| Initial static judgment | Previous | Current | Change |
| --- | ---: | ---: | ---: |
| Valid | 8,786 | 9,042 | +256 |
| Invalid | 27,608 | 27,658 | +50 |
| Unsupported | 991 | 685 | −306 |
| Decided | 36,394 | 36,700 | +306 |

These decisions cover 98.17% of the native acceptances in this population. The [cumulative comparison](postgresql-static-progress.json) preserves the previous 20,256 observations and adds 306 source and rendering pairs since the [December 11 baseline](../../../../fixtures/statement_families/postgresql-2026-12-11-routines-baseline.json). All 306 additions agree with the native comparison and both public assurance modes. The [open index](open-obligations.tsv) lists statements and body occurrences separately.

## New statement judgments

| Family | Accepted | Rejected |
| --- | ---: | ---: |
| SELECT | 211 | 2 |
| CREATE TABLE | 41 | 4 |
| Tablespace commands | 0 | 21 |
| EXPLAIN | 1 | 12 |
| PREPARE | 0 | 11 |
| CREATE TEMP VIEW | 3 | 0 |

The [relation audit](initial-relation-audit.json) follows 1,088 SELECTs that were open at the [function checkpoint](../2026-12-15-functions/README.md). It checks output names and types or native SQLSTATEs against both spellings at the typed, contract and checked interfaces. Of the 707 decided pairs, 588 succeed and 119 fail. PostgreSQL describes 304 of the 381 still open and rejects 77 during analysis. The comparison stops before query execution.

The [scalar controls](../../../../scripts/check_stock_scalar_inputs_cli.py) compare 63 stock signatures and 57 examples. They cover statistical aggregates, typed operators, text search and collation. A function-style cast can take an unknown string literal where a collated expression would require an overload. The [rendering proof](../../../../SQLean/RenderContract/ExpressionPreservation.lean) preserves that operand distinction. The [table controls](../../../../scripts/check_stock_table_inputs_cli.py) cover 16 catalog candidates and 46 examples, including record descriptors, array expansion, ordinality and search configuration lookup.

The [table creation checks](../../../../scripts/check_create_table_vendored_contract_cli.py) use a separate explicit schema. They compare physical columns and constraints for self-references, partition keys, generated expressions, CHECK predicates and defaults. The [tablespace rules](../../../../SQLean/InitialCatalog/Administration.lean) handle missing objects and preconditions on names and locations. Cases that require creating a directory remain outside the profile. The [transfer checks](../../../../scripts/check_initial_transfer_cli.py) compare PREPARE errors, EXPLAIN analysis and temporary view registration in isolated sessions.

## SQL bodies

Of 434 declarations in the [definition index](definition-replay.tsv), 431 have typed bodies. Two malformed bodies and a two-string AS clause have only declaration representations. The initial body profile accepts 163, rejects 181 and needs invocation types for 90.

[OutputShape.Witness](../../../../SQLean/RoutineContract/OutputShape.lean) now derives output types for 62 of these 90 after binding, up from 48. It assumes ordinary scalar elements, linked stock range and multirange types, stock overloads and compatible collations. The new cases use text conversion, quoting, concatenation and array operations. Sixteen direct projections also have a more general proof of type equality. The [family replay](sql-polymorphic-families.json) compares 493 calls with the symbolic derivations, up from 353. Across all 90 bodies it checks 678 generated argument vectors, with 621 successes and 57 matching failures. These comparisons overlap the [initial](polymorphic-source-calls.json) and [additional](sql-additional-invocations.json) calls.

## PL/pgSQL bodies

The initial profile accepts 307 programs and rejects 222. Every one of the 509 programs that registers or compiles successfully has a direct body decision. The 56 open cases include 49 failed registrations and seven failed inline compilations.

The [supplied catalog comparison](plpgsql-catalog-bodies.json) checks 20 of those 56 under additional hypotheses. All 20 registrations and 18 successful first uses agree. The remaining two first uses reproduce 42804 and 42702. The [fixtures](../../../../scripts/check_plpgsql_catalog_bodies_cli.py) include declarations that use %TYPE and %ROWTYPE, null and mixed rows, field access on numbered arguments and a local trigger table for the postgres_fdw example. These observations leave the initial counts unchanged. The other 36 lack such a comparison.

## Open assurance results

The [assurance comparison](open-assurance.tsv) rechecks the 44 prior literal errors and records what the expanded checker does on the 685 statements outside the initial static contracts. All 44 literal errors retain matching SQLSTATEs. Only the open SELECTs have native descriptions or preparation errors in this audit.

| Expanded result | Described SELECT | SELECT error | Other statement |
| --- | ---: | ---: | ---: |
| Checked | 5 | 0 | 3 |
| Rejected | 241 | 61 | 100 |
| Unsupported | 58 | 16 | 201 |

The 241 rejected queries that PostgreSQL can describe remain disagreements. Expanded checker acceptance alone contributes no static decisions. SHA-256 for the audit is `21e41d940be1f7130c706c166a320912db0c9db79a52d04ef5af806b2cf9c073`.

## Local verification

The parser executable SHA-256 is `8d9a89845d392022b5bf41a09d2148c03eabd37a1b9f48d88683f82be303d3f4`. Both Lean test suites and the compiled trust audit passed. The audit checked 98,171 declarations including 34,955 theorems. All 89 fixture checks passed. The application replay retains 268 matching output descriptors, six preparation errors and two static rejections across 276 inputs.

An additional local comparison of 7,806 generated queries exposed 38 false acceptances in the candidate parser. The two fixed cases involved collated literals and conflicts between explicit collations. Replaying the same queries after the fixes gave 2,227 matching result descriptors, 2,468 exact SQLSTATEs, 244 generic rejections of erroneous queries and 2,867 deferrals. The 38 corrected and 28 newly decided cases matched the SQLSTATE on both assurance modes. This exploratory set is outside the pinned source counts.

The Python discovery run passed 1,521 tests. A focused run passed all 31 static progress tests, including the added route check. All 274 distinct local integration checks passed on the same parser hash. The cumulative check initially stopped because 14 missing-relation errors moved to the aggregate profile. The rerun pins the exact tuples of source hash, previous judgment and current judgment, preserving all 14 errors. A second generation reproduced the checkpoint and both indexes byte for byte.

Cleanup removed 7,709 ignored Lean intermediates. The second scan found zero. All four executable hashes matched and 333 typed smoke checks passed after cleanup.
