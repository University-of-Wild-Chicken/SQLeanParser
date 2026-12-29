# PostgreSQL 16.15 role defaults, DROP and routine inputs

This [checkpoint](checkpoint.json) follows the [system type replay](../2026-12-22-system-types/README.md). The checker decided **1,880 of 1,989 previously deferred cases** across four local comparisons. The remaining 109 have different PL/pgSQL outcomes for different admitted inputs.

## Paired comparisons

The [comparison](focused-comparison.json) counts a statement or invocation once per test context. Each comparison includes the source and canonical SQL. The same statement can appear with several catalogs or argument constraints.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Boolean role defaults | 985 | 683 | 302 | 0 | 0 |
| Shared DROP graphs | 460 | 139 | 321 | 0 | 0 |
| Polymorphic SQL calls | 97 | 41 | 56 | 0 | 0 |
| PL/pgSQL domains | 447 | 192 | 146 | 0 | 109 |
| Total | 1,989 | 1,055 | 825 | 0 | 109 |

* [Boolean defaults](../../../role-boolean-settings.md) cover 43 settings, including 22 additional keys. In 551 cases the stored configuration changed.
* [DROP graph reuse](../../../drop-graph-reuse.md) covers 146 distinct production pairs supplied with explicit dependency graphs. The 31 separate controls lack required evidence and stay deferred.
* [SQL calls](../../../polymorphic-input-calls.md) include the last 14 open callers from the earlier 188-case search path comparison and 83 additional cases. The registry closes the relevant routine lookup.
* [PL/pgSQL domain checks](../../../plpgsql-domain-planning.md) concern nine upstream declarations. The checker can decide body validity without knowing the arguments when every admitted input produces the same SQLSTATE. The outer declaration can still need catalog facts.

## Body coverage

The [open index](open-obligations.tsv) retains 90 SQL declarations that need polymorphic argument bindings and 48 PL/pgSQL occurrences. Of the latter, 41 named declarations fail before the body can be checked and seven inline blocks fail before execution. The [supplied-catalog comparison](plpgsql-catalog-bodies.json) retains the original 56 PL/pgSQL programs, including eight whose delayed compilation failures were resolved in the [compiler replay](../2026-12-21-compilation/README.md).

| Body population and context | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 434 SQL declarations, initial catalog | 163 | 181 | 90 |
| 585 direct PL/pgSQL declarations and blocks, initial catalog | 311 | 226 | 48 |
| 434 SQL declarations, [empty table list](../2026-12-19-settings/explicit-sql-replay.json) | 160 | 83 | 191 |
| 585 direct PL/pgSQL declarations and blocks, empty table list | 203 | 157 | 225 |

Two additional psql templates give one rejection and one conditional result in the explicit replay.

## Generated inputs with an empty table list

The [input comparison](input-comparison.json) uses `{"tables":[]}` and repeats the checks with an empty `rawModeVariables` list. Both forms preserve all earlier decisions, deferrals and diagnostics. Every deferred case carries a structured contract. None of the additional caller descriptors, command values or object inventories are present in this comparison.

| PostgreSQL-accepted generated inputs | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 6,204 nonempty default-mode scripts | 597 | 3,171 | 2,436 |
| 462 type names | 103 | 10 | 349 |

## Replay

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceSystemTypes` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

| Population | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Upstream slices in the initial database](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Local fixtures](postgresql-local-fixture-coverage.json) | 4,371 | 4,596 | 0 |
| [Original statements](literal-statement-coverage.json) | 3,147 | 5,806 | 0 |
| Original invocations | 75 | 37 | 50 |
| [Additional statements](additional-statement-coverage.json) | 473 | 467 | 0 |
| Additional invocations | 1 | 0 | 3 |

The fixture reports keep conditional body contracts and observations with supplied values under `conditionalBodies`. In the original population 36 still require command text, 12 require polymorphic arguments and two require signature types. Three further invocations in the additional population require command strings.

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `8bd3427520d039411903a5fdbcfafaa63fb53e4bf6b3b490899d73e2762c482d`. The warning-as-error build completed all 2,343 jobs. Both Lean test suites, 1,569 Python tests and 89 fixture and review checks passed. The trust audit covered 52,430 theorems and matched 1,176 inputs and 1,171 compiled artifacts.

All 24 focused and 573 integration checks passed. The four new comparisons used the same test scripts and observations with the previous and current binaries. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 12,879 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Ten additional public checks passed across the four new comparisons.
