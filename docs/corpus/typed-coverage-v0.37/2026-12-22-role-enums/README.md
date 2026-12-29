# PostgreSQL 16.15 role defaults, identity columns and routine calls

This [checkpoint](checkpoint.json) follows the [fixed settings replay](../2026-12-22-fixed-settings/README.md). The parser decides **2,631 of 2,646 previously deferred cases** in four comparisons. The remaining 15 need further catalog facts or checks.

## Paired comparisons

The [comparison](focused-comparison.json) counts each statement or invocation once per context. Original and canonical spellings count together. A single statement can appear with more than one catalog.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Role defaults and session enums | 1,804 | 1,678 | 126 | 0 | 0 |
| Identity column checks | 163 | 24 | 124 | 0 | 15 |
| SQL calls with helpers | 199 | 83 | 116 | 0 | 0 |
| PL/pgSQL aggregate bodies | 480 | 338 | 142 | 0 | 0 |
| Total | 2,646 | 2,123 | 508 | 0 | 15 |

* [Role defaults](../../../role-enum-settings.md) cover 16 enum parameters, including aliases, and 95 more keys that can be reset. The replay checks the catalog after each edit. It counts a command separately for each supplied role and database context. The first row also includes 13 session commands for backslash_quote.
* [Identity columns](../../../relation-identity-lookup.md) use sequence dependencies to establish whether an identity operation can proceed. A successful conditional drop on a non-identity column leaves the catalog unchanged.
* [SQL helpers](../../../polymorphic-helper-calls.md) cover 9 declarations including the 2 original queries that use `bleat` and `dblink_get_connections`. The invocation context supplies the available routines and search path.
* [PL/pgSQL numeric aggregates](../../../plpgsql-aggregate-numeric.md) cover 240 ordered groups submitted from both the transition and final declarations. Of the 142 rejected submissions, 96 fail during a transition and 46 in the finalizer. The 23 additional guard cases are outside this table.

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

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceFixedSettings` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `a17d90d081d84376550c695f5ec191b09f1877d92ded8e9d80bdc4c383587ba9`. The warning-as-error build completed all 2,387 jobs. Both Lean test suites, 1,569 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 53,272 and 53,283 theorems each. The verifier matched 1,198 inputs and 1,193 compiled artifacts.

All 24 focused and 585 integration checks passed. The four new comparisons used the same test scripts and observations with the previous and current binaries. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 13,121 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Ten additional public checks passed across the four new comparisons.
