# PostgreSQL 16.15 routine lookup and invocation

The [checkpoint](checkpoint.json) records the executable hashes and thirteen input reports. Reproduction commands are in the [coverage guide](../../../postgresql-16-typed-coverage.md). The public parser built typed statements for all 37,385 native successes among 37,807 distinct SQL slices from 286 pinned source files. Both spellings had the same native statement kind and SQLSTATE. The raw parser trees were identical for 34,147 pairs.

## Static decisions in the initial catalog

| Decision | [Previous](../2026-12-15-session/checkpoint.json) | Current | Change |
| --- | ---: | ---: | ---: |
| Valid | 6,851 | 7,190 | +339 |
| Invalid | 24,697 | 25,254 | +557 |
| Unsupported | 5,837 | 4,941 | −896 |

Each statement starts independently in database `postgres` as the bootstrap user `sqlean_test`, with stock objects, an empty public schema, the default search path and no prepared SQL statements. Supplying an explicit schema disables this fallback. The [native replay](postgresql-static-progress.json) includes 16,073 decisions since December 11. All 15,177 previous observations were preserved. Each input counts once across both spellings.

| Addition | Valid | Invalid | Native comparison |
| --- | ---: | ---: | --- |
| SELECT | 323 | 150 | Result column names and types or analysis SQLSTATE |
| DROP FUNCTION, PROCEDURE or ROUTINE | 13 | 341 | Guarded skips, argument types and lookup |
| CALL | 0 | 41 | Missing procedure or wrong routine kind |
| CREATE TABLE AS EXECUTE, including EXPLAIN | 0 | 13 | Destination schema or prepared statement |
| SQL routine | 3 | 4 | Registration followed by invocation |
| PL/pgSQL DO | 0 | 8 | Inline compilation followed by execution |

The [expression checks](../../../../scripts/check_initial_expressions_cli.py) compare analysis results without executing queries. The [routine lookup controls](../../../../scripts/check_initial_catalog_cli.py) cover written argument types, omitted signatures, guarded target lists and existing stock names. All 13 successful drops skipped missing targets. Among the calls, 38 referenced absent procedures and three resolved to the wrong routine kind. Of the 13 prepared materializations, five failed destination lookup with `3F000` and eight lacked a prepared statement (`26000`).

## Routine bodies

The [definition index](definition-replay.tsv) includes 434 SQL creations, 505 PL/pgSQL creations and 82 inline compilations. Both spellings matched PostgreSQL at the corresponding stage for all 1,021 occurrences in the supplied definition environments.

The [SQL invocation replay](../../../../scripts/check_initial_sql_bodies_cli.py) checks registration first. Three calls produced the expected search path, command completion or array-valued window results. Four failed with `42704` because a setting, a grant recipient or a subscription was absent. Across 434 declarations, the default checks now accept 163, reject 181 and leave 90 awaiting concrete argument types. The [separate call replay](polymorphic-source-calls.json) fixes one invocation for each of those 90 SQL and 18 PL/pgSQL definitions.

The [PL/pgSQL replay](../../../../scripts/check_initial_pl_bodies_cli.py) matched 21 first-use errors for 19 distinct programs after successful registration or compilation. Thirteen occurrences correspond to 11 named routines. Their top-level creation verdicts remain unchanged. Eight are anonymous blocks and contribute to whole-statement coverage. The checkpoint retains each observation under `initialInvocations`.

| PL/pgSQL body environment | Inputs | Valid | Invalid | Unsupported |
| --- | ---: | ---: | ---: | ---: |
| Explicit empty snapshot, including two psql expansions | 587 | 191 | 157 | 239 |
| Explicit empty snapshot, direct programs only | 585 | 191 | 156 | 238 |
| Initial catalog, direct programs only | 585 | 191 | 177 | 217 |

## Remaining work

Of 4,941 unsupported whole statements, 1,269 are queries. The largest first diagnostics concern function signatures (384), replication catalogs (273), foreign objects (268) and DDL shape (215). Further checks may be necessary after the first diagnostic is resolved. The [production pairs](production-pairs.json), [raw parser actions](native-raw-actions.json) and [explicit session settings](vendored-guc-contracts.json) cover overlapping populations.

## Local verification

All four Lean targets built with warnings treated as errors. Both test executables passed, including 4,144 exact scope comparisons. The largest compiled audit checked 94,123 declarations and 34,394 theorems. The guard rejected all five bypass witnesses. The 89 fixture and provenance checks passed, and the application replay matched 268 certified descriptors across 276 inputs.

All 1,465 Python tests and 253 local integration checks passed. The expression check initially used an interpreter without psycopg and passed when rerun in the PostgreSQL test environment against the same binary. Both direct assurance levels agreed with the typed script for all 896 additions. The cumulative comparison reproduced all 896 focused observations, and the checkpoint and definition index regenerated byte for byte.

Cleanup removed 7,456 ignored Lean intermediates. A full scan found none remaining. The four executable hashes were unchanged, and the retained parser still handled routine lookup, settings and missing prepared statements.
