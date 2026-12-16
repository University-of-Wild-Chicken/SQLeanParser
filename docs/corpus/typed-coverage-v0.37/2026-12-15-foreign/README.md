# PostgreSQL 16.15 foreign objects, replication and routine registration

The [checkpoint](checkpoint.json) records the executable hashes and thirteen report hashes. The [coverage guide](../../../postgresql-16-typed-coverage.md) lists the reproduction commands. Of 37,807 distinct SQL slices in 286 pinned PostgreSQL source files, 37,385 passed the native parser. Every accepted input produced a typed statement. The native root statement kind and SQLSTATE agreed on both spellings. The raw trees were identical for 34,147 pairs.

## Static decisions in the initial catalog

| Decision | [Previous](../2026-12-15-invocation/checkpoint.json) | Current | Change |
| --- | ---: | ---: | ---: |
| Valid | 7,190 | 7,337 | +147 |
| Invalid | 25,254 | 25,866 | +612 |
| Unsupported | 4,941 | 4,182 | −759 |

The [native replay](postgresql-static-progress.json) checks 16,832 decisions added since December 11, preserving all 16,073 previous observations. Each SQL text counts once across both spellings. All 32,444 previously decided inputs kept their verdicts.

| Addition | Valid | Invalid | Native comparison |
| --- | ---: | ---: | --- |
| Foreign wrappers, servers and user mappings | 30 | 238 | Stored wrapper, guarded skip or SQLSTATE |
| Foreign table creation and schema import | 0 | 135 | First declaration, namespace, parent or server failure |
| Publications | 17 | 181 | Local catalog, warning or SQLSTATE |
| Subscriptions | 14 | 51 | Disconnected creation, guarded skip or SQLSTATE |
| Polymorphic SQL registration | 86 | 0 | Stored routine and deferred body |
| PL/pgSQL inline compilation | 0 | 7 | Missing type before execution |

Each command starts independently as the bootstrap user `sqlean_test` in database `postgres` on a stock cluster. The public schema and foreign and replication catalogs are empty. The default search path applies. Explicit schema or session input disables these initial-state rules.

## Foreign objects and replication

The [foreign object replay](../../../../scripts/check_initial_foreign_cli.py) verifies 17 stored wrappers and 13 guarded user-mapping removals. Every command runs in a separate rolled-back transaction with no foreign servers. The table checks include 32 missing parents, three disallowed constraints and two absent target schemas. The remaining 84 table definitions and 14 imports fail with `42704`. A type can be missing before server lookup. Controls with unresolved default, check or generated expressions keep those cases open.

The [replication replay](../../../../scripts/check_initial_replication_cli.py) verifies 17 publication creations, 13 disconnected subscription creations and one guarded subscription removal. It checks notices, catalog successors, origins, worker and slot state, and restoration after rollback. All 22 reviewed subscription creations specify `connect=false`. No publisher is contacted. Ten other creations remain outside this comparison.

## Routine definitions and calls

The [definition index](definition-replay.tsv) contains 434 SQL routine creations, 505 PL/pgSQL creations and 82 inline compilations. The definition replay matches PostgreSQL on both spellings for all 1,021 occurrences in the supplied creation environments.

The [initial registration checks](../../../../scripts/check_initial_creation_cli.py) cover 90 polymorphic SQL declarations at 86 distinct command texts. Their successful registrations retain a separate deferred body result. The default SQL checks across 434 declarations remain 163 valid, 181 invalid and 90 requiring concrete types. The [concrete call comparison](polymorphic-source-calls.json) uses one reviewed invocation for each of those 90 declarations and 18 PL/pgSQL declarations.

The [inline compiler checks](../../../../scripts/check_initial_pl_inline_cli.py) identify seven anonymous blocks that fail with `42704` before execution. Each retains its unresolved body result. Among 585 direct PL/pgSQL inputs, 191 bodies are valid, 177 invalid and 217 unsupported in the initial catalog. The explicit snapshot still gives 191 valid, 157 invalid and 239 unsupported across 587 inputs including two psql templates.

The checkpoint cross-tabulates the 217 unresolved direct bodies against the independent native creation and compilation outcomes under `plpgsql.pendingInitialBodies`. Of these, 49 failed creation and seven failed inline compilation. For the remaining 148 routines and 13 anonymous blocks, the report lists the pending diagnostic after successful definition. A supplied trigger site or concrete invocation can discharge an obligation for a particular context.

## Remaining work

The 4,182 unsupported statements include 1,269 queries. The largest first diagnostics concern function signatures (384), DDL shape (215), type definitions (196), callable definitions (189) and table function descriptors (175). Resolving the first diagnostic may expose another one. The [production pairs](production-pairs.json), [raw action checks](native-raw-actions.json) and [session settings](vendored-guc-contracts.json) use separate populations that overlap the whole-source replay.

## Local verification

The four Lean targets built with warnings treated as errors. Both test executables passed, including 4,144 exact scope comparisons. The largest compiled audit checked 94,407 declarations and 34,452 theorems. The trust guard rejected five bypasses. All 89 fixture and provenance checks, 1,471 unit tests and 256 local integration checks passed. The application replay matched all 268 certified descriptors among 276 inputs.

Both assurance levels agreed with the typed script for all 759 additions, using the nested creation result for deferred SQL calls. Independent focused and cumulative native checks produced identical observations for those additions. Regenerating the checkpoint and definition index produced byte-identical files.

Cleanup removed 7,478 ignored Lean intermediates. A second scan found none, and all four executable hashes stayed unchanged. The retained parser reproduced a stored wrapper, missing parent and publication errors, and a valid polymorphic registration with a deferred body.
