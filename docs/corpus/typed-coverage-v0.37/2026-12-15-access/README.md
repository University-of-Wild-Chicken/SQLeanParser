# PostgreSQL 16.15 privileges, operators and routine bodies

The native parser accepted 37,385 of 37,807 distinct SQL slices in 286 pinned files. SQLean produced a typed AST for every accepted slice and a static decision for 34,792 (93.06%). The [checkpoint](checkpoint.json) binds the executables to fourteen reports. The [coverage guide](../../../postgresql-16-typed-coverage.md) includes reproduction commands.

## Static results in the initial catalog

| Verdict | [Previous checkpoint](../2026-12-15-definitions/checkpoint.json) | Current | Change |
| --- | ---: | ---: | ---: |
| Valid | 7,667 | 7,768 | +101 |
| Invalid | 26,464 | 27,024 | +560 |
| Unsupported | 3,254 | 2,593 | −661 |

Each statement starts independently as bootstrap user `sqlean_test` in database `postgres` with the default search path. A file run in order can create different objects, roles and settings. The source and canonical forms kept the same native root kind and SQLSTATE. Their raw trees were identical for 34,147 inputs and differed structurally for 3,238. The [production pairs](production-pairs.json), [raw action fixtures](native-raw-actions.json) and [session settings](vendored-guc-contracts.json) have their own overlapping populations.

All 34,131 prior decisions held. The [cumulative replay](postgresql-static-progress.json) checks 18,421 decisions added since December 11 and preserves the original 17,760 observations from the preceding checkpoint. Each distinct SQL text counts once. The rows below cover the 661 newly decided texts.

| Command | Valid | Invalid |
| --- | ---: | ---: |
| ALTER OWNER | 0 | 82 |
| DROP OWNED and REASSIGN OWNED | 0 | 34 |
| Row policies | 0 | 19 |
| Default privileges | 3 | 24 |
| Object privileges | 6 | 67 |
| Routine, large object and parameter privileges | 10 | 115 |
| Aggregate and operator definitions | 50 | 139 |
| Operator families and classes | 27 | 79 |
| PL/pgSQL DO blocks | 5 | 1 |

The [access replay](../../../../scripts/check_initial_access_cli.py) binds 903 source and canonical pairs to their statement kinds and observations. These include the 655 new catalog decisions above and 248 earlier missing relation or schema errors that now use the same rules. It checks the projected privileges with `aclexplode`, including column grants, PUBLIC, grantors and default templates. The [parameter check](../../../../scripts/check_initial_parameter_names.py) separates fixed, hidden and build-dependent settings. The 37 paired access controls include competing lookup errors. Six further controls check the limits of these rules.

The [callable comparison](../../../../scripts/check_initial_callable_cli.py) checks stored routine signatures, transition types, support functions and operator references. It resolves fresh object identifiers by following the catalog references created in each transaction. It includes 23 paired controls and three boundaries. The [operator comparison](../../../../scripts/check_initial_operators_cli.py) checks six access methods, 146 families and 177 classes, with 32 paired controls and eight boundaries. Successful cases include 18 new families, five storage classes and four guarded skips. Each spelling runs in a separate rolled-back transaction.

## Routine bodies and invocation context

The [definition index](definition-replay.tsv) covers 434 SQL registrations, 505 PL/pgSQL registrations and 82 inline compilations. Each of the 1,021 occurrences has independent source and canonical observations. The two psql templates require client expansion and are excluded from direct PL/pgSQL counts.

| Default body result | Valid | Invalid | Open | Total |
| --- | ---: | ---: | ---: | ---: |
| SQL | 163 | 181 | 90 | 434 |
| PL/pgSQL | 211 | 186 | 188 | 585 |

The [PL/pgSQL comparison](../../../../scripts/check_initial_pl_bodies_cli.py) preserves 36 prior first uses. Eight named routines and six DO blocks add twelve successful paths and two errors, bringing the replay to 50 occurrences of 48 distinct commands. The named routines already had creation decisions. Only the six DO blocks also reduce the statement count. The checks cover selected setting changes, exception handling, dynamic DDL and array overflow. Of the 188 unresolved PL/pgSQL bodies, 49 fail registration, seven fail inline compilation and 132 reach a successful definition.

The [first set of concrete calls](polymorphic-source-calls.json) supplies argument types for 90 SQL and 18 PL/pgSQL occurrences. The [additional calls](sql-additional-invocations.json) cover the same occurrences with distinct combinations of types. Both assurance levels and native replays of the two spellings agree for the following additions.

| Invocation | SQL | PL/pgSQL | Total |
| --- | ---: | ---: | ---: |
| Wider argument types | 90 | 18 | 108 |
| Decimal types | 90 | 17 | 107 |
| Mixed compatible types | 18 | 4 | 22 |
| Total | 198 | 39 | 237 |

Together these give 345 concrete contexts for 108 declarations. The results apply to the supplied argument types and values. They leave the default body counts unchanged.

## Remaining work

The [open index](open-obligations.tsv) identifies each outstanding statement or body by population, location, diagnostic and both SQL hashes. The statement and body populations overlap. Of 2,593 open statements, 1,104 are SELECTs, 226 are CREATE TABLE commands and 118 are other DefineStmt commands. Common diagnostics include function signatures (338), DDL shape (215), catalog snapshots (139) and table function descriptors (139). Among successfully defined PL/pgSQL bodies, 29 need more expression analysis, 20 need field assignments, 19 need dynamic SQL and 18 need polymorphic argument types.

## Local verification

The four Lean targets built with warnings treated as errors. Both test executables passed, including 4,144 scope comparisons. The largest compiled trust audit checked 95,145 declarations and 34,523 theorems. The guard rejected five bypasses. All 89 fixture checks passed. Unit discovery passed 1,482 tests. A separate 52-test run included the new invocation test and the updated catalog replay checks. The application replay matched all 268 certified descriptors among 276 inputs.

All 263 local integration checks passed on parser SHA256 `175aedc2d64e3fd396e49ff44a99038a5dcedb0160cebf0883f92410bbfcc870`. The first cumulative run caught the 248 earlier decisions omitted from the access cohort. After verifying their original SQL hashes and SQLSTATEs, the comparison included all 903 pairs and passed. The independent native replay of the 661 additions matched the cumulative observations. The two assurance levels agreed with the typed result across 1,322 checks. Regeneration reproduced the checkpoint and both indexes byte for byte.

Cleanup removed 7,544 ignored Lean intermediates (1,436,360,273 bytes). The repository scan found zero remaining matching files. All four executable hashes were unchanged, and 32 typed smoke checks passed after cleanup.
