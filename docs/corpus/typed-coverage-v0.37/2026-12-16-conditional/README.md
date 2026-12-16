# PostgreSQL 16.15 grammar contexts and conditional routine bodies

This [checkpoint](checkpoint.json) uses parser SHA-256 `6d00454a9b9aaf3650c832501c643d944eb134255f6c64466cb9158a250d04dd`. It preserves the [earlier replay](../2026-12-16-environments/README.md) of 37,385 upstream raw successes, including all 9,568 positive and 27,817 negative initial decisions and the [21,247 cumulative comparisons](postgresql-static-progress.json). The populations below overlap with those inputs.

## Grammar contexts

The [production pairs](production-pairs.json) have 16,453 raw successes among 18,429 probes. Each nonempty success receives a static decision in the indicated context.

| Context | Valid | Invalid | Empty |
| --- | ---: | ---: | ---: |
| Scripts in a fresh database | 949 | 5,255 | 3 |
| Type names with stock types | 106 | 356 | 0 |
| PL/pgSQL expressions without variables or parameters | 143 | 9,633 | 0 |
| Assignment targets without variables | 0 | 8 | 0 |

The 450 earlier script gaps yielded 47 positive decisions and 403 rejections. All 394 open expression judgments were resolved. The [expression replay](../../../../scripts/check_empty_raw_expressions_cli.py) compares the complete expression population to native analysis, with 9,175 direct SQLSTATE matches and 458 internal diagnostics matched to their native equivalents. An explicit empty schema still defers 4,304 scripts and 359 type fragments without the relevant inventories.

Separate checks of 3,284 scalar probes and 5,514 row probes agreed with PostgreSQL, adding 1,776 scalar and 1,077 row decisions. These exercise function arguments, operators, grouping and record comparisons. Counts refer to those finite families.

## Conditional bodies

The [definition index](definition-replay.tsv) retains all [146 fresh-catalog body deferrals](open-obligations.tsv). The initial SQL split is 163 positive, 181 negative and 90 requiring type bindings. All 90 now have [symbolic value derivations](../../../routine-body-contract.md#polymorphic-sql-row-semantics) as well as output types, up from 29 value derivations. The [family replay](sql-polymorphic-families.json) compares 621 successful bindings and 57 first failures on both spellings.

The 585 PL/pgSQL programs have 307 positive and 222 negative direct judgments in the initial environment. The [catalog replay](plpgsql-catalog-bodies.json) gives the other 56 explicit conditions. Two fail during compilation, 47 have routine entry rules and seven have inline entry rules. The native replay includes 41 successful executions and 13 expected execution errors. The conditions on type bindings, installed objects, values, visible rows and dynamic commands remain part of the conclusions.

The [raw actions](native-raw-actions.json) exercise syntax independently of static completeness. A separate inventory found 212 distinct accepted raw-action scripts deferred by this parser. The grammar counts above do not cover arbitrary combinations of clauses, environments or embedded programs.

The two Lean suites, 1,561 unit tests, 89 fixture checks and all 292 integration checks passed on the same parser, including three corrected integration reruns. The trust inventory matched all 750 inputs and 745 artifacts. Both checkpoint generations were byte-identical. Cleanup removed 8,193 ignored Lean intermediates. The second scan found zero and the four retained executables matched their recorded hashes. All 252 typed smoke checks passed after cleanup.
