# PostgreSQL 16.15 definitions, query analysis and routine bodies

The [checkpoint](checkpoint.json) binds the parser and grammar executables to 13 replay reports. The [coverage guide](../../../postgresql-16-typed-coverage.md) gives reproduction commands. The native raw parser accepted 37,385 of 37,807 distinct SQL slices across 286 pinned source files. Every accepted input produced a typed AST. Both spellings had the same native root kind and SQLSTATE. Native raw trees agreed exactly in 34,147 cases.

## Static decisions

| Decision | [Previous checkpoint](../2026-12-15-foreign/checkpoint.json) | Current | Change |
| --- | ---: | ---: | ---: |
| Valid | 7,337 | 7,667 | +330 |
| Invalid | 25,866 | 26,464 | +598 |
| Unsupported | 4,182 | 3,254 | −928 |

The [static comparison](postgresql-static-progress.json) checks 17,760 decisions added since December 11, preserving all 16,832 previous observations. All 33,203 previously decided inputs kept their verdicts. Each SQL text counts once even if repeated across source locations or rendered differently.

| Addition | Valid | Invalid | Native observation |
| --- | ---: | ---: | --- |
| Schema creation and children | 107 | 35 | Namespace, owner and child relations |
| Composite types and type alterations | 64 | 45 | Attributes, array type and collation |
| Domain creation and alteration | 62 | 65 | Base type, dimensions, defaults and constraints |
| Enum creation and alteration | 23 | 50 | Ordered labels and array type |
| Sequences | 55 | 15 | Parameters, owner, dependencies and initial state |
| SELECT | 0 | 165 | Parse and Describe |
| SELECT INTO, CREATE TABLE AS and materialized views | 0 | 109 | Query analysis before creation |
| EXPLAIN | 0 | 52 | Query analysis before planning |
| Language and temporary routine registrations | 18 | 61 | Stored procedure row or diagnostic |
| Anonymous blocks | 1 | 1 | Successful compilation followed by execution |

Each statement starts independently as the bootstrap user `sqlean_test` in a fresh database `postgres` with the default search path. These assumptions do not describe a database that has run the preceding statements in a regression file. Supplying an explicit schema or session disables the implicit rules.

## Objects and queries

The [definition replay](../../../../scripts/check_initial_definitions_cli.py) binds the command kinds and both spellings of 552 reviewed texts. Of these, 521 received decisions. It compares successful transformations to stored catalog fields and rejections to SQLSTATE, then rolls back. Temporary namespaces must match the current backend before normalization. The controls cover sequence self-reference, out-of-range integers, option ordering, domain assignment casts and disallowed CHECK attributes.

The [query checks](../../../../scripts/check_initial_query_children_cli.py) cover 326 additional failures during analysis, including missing relations (183), missing functions or operators (131), missing objects (8) and missing schemas (4). For example, a query in CREATE TABLE AS can fail before the server creates the destination. The observer uses Parse and Describe without executing the statements. It cannot certify successful table creation or planning. Among 1,576 previously unresolved query pairs the remaining 1,250 consist of 1,059 that reached Describe successfully, 187 SELECT statements with analysis errors and four EXPLAIN children with analysis errors.

## Routine definitions and first use

The [definition index](definition-replay.tsv) records 434 SQL registrations, 505 PL/pgSQL registrations and 82 inline compilations. Source and rendered definitions agree with PostgreSQL for all 1,021 occurrences in their supplied creation environments. Among 494 distinct PL/pgSQL declarations, the [registration replay](../../../../scripts/check_initial_creation_cli.py) now also resolves a temporary function. The [language checks](../../../../scripts/check_initial_language_creation_cli.py) cover 17 successful internal registrations, 38 missing languages, 21 missing input types, one missing support function and one invalid modifier. They check newly allocated shell return types via their catalog references. Five C declarations remain open.

Of 585 direct PL/pgSQL bodies, 199 are valid, 184 invalid and 202 unsupported in the initial catalog. The [first-use replay](../../../../scripts/check_initial_pl_bodies_cli.py) preserves 21 earlier occurrences and adds 15, including 13 named routines and two DO blocks. Eight new body decisions are valid and seven invalid. The named routines already had registration decisions. Only the two DO statements also increase the whole-statement count. The explicit empty snapshot retains 191 valid, 157 invalid and 239 unsupported across 587 inputs including two psql templates.

Of the 202 open direct bodies, 49 failed creation and seven failed inline compilation. Of the remaining 146, 135 are named routines and 11 are inline blocks. The largest outstanding groups involve expressions (29), dynamic SQL (25), field assignments (20) and polymorphic invocation (18).

Default SQL body results remain 163 valid, 181 invalid and 90 unsupported. The [polymorphic replay](polymorphic-source-calls.json) checks a concrete invocation for each of those 90 and for 18 PL/pgSQL declarations. The [trigger replay](../../../../scripts/check_plpgsql_trigger_bodies_cli.py) checks 36 INSERT and nine UPDATE cases. The [FOREACH replay](../../../../scripts/check_plpgsql_foreach_rows_cli.py) supplies argument types for three integer-array bodies and one composite-array body. These separate checks depend on their inputs.

## Remaining work

The [open obligations](open-obligations.tsv) list each distinct unresolved statement once at its first sorted source location and count its occurrences. The two body populations list each source occurrence, including the outcome of its definition. The three populations overlap. The largest statement groups by diagnostic concern function signatures (338), DDL shape (215) and callable definitions (189). Resolving one diagnostic can expose another. The [production pairs](production-pairs.json), [raw action checks](native-raw-actions.json) and [session settings](vendored-guc-contracts.json) have separate comparison populations.

## Local verification

Four Lean targets built with warnings treated as errors. Both test executables passed, including 4,144 scope comparisons. The largest trust audit checked 94,774 declarations and 34,484 theorems. The trust guard rejected five bypasses. All 89 fixture checks passed. Unit discovery ran 1,477 tests, and a separate run checked the additional open-index test. The application replay matched 268 certified descriptors among 276 inputs.

All 259 local integration commands passed on the same parser binary. The two assurance levels agreed with the typed script for all 928 additions, using the creation result for the temporary PL/pgSQL routine. The focused and cumulative native comparisons produced identical observations for these additions. Regeneration reproduced the checkpoint and both indexes byte for byte.

Cleanup removed 7,500 ignored Lean intermediates. A second scan found none and all four executable hashes were unchanged. After cleanup the retained parser passed 29 typed checks covering each new statement kind and verdict combination, sequence lookup order, domain defaults and constraint attributes.
