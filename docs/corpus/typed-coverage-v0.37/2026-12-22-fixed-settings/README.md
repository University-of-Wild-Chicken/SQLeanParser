# PostgreSQL 16.15 session settings and routine validation

This [checkpoint](checkpoint.json) follows the [cursor cardinality replay](../2026-12-22-cursor-cardinality/README.md). The parser decides **1,230 of 1,323 previously deferred cases** in four comparisons. The remaining 93 include controls with missing or inconsistent facts.

## Paired comparisons

The [comparison](focused-comparison.json) counts each statement or invocation once per context. Original and canonical spellings count together. A single statement can appear with more than one catalog.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fixed session settings | 880 | 0 | 862 | 0 | 18 |
| Routine planner attributes | 168 | 40 | 74 | 0 | 54 |
| SQL calls with table inputs | 180 | 99 | 81 | 0 | 0 |
| PL/pgSQL scalar inputs | 95 | 74 | 0 | 0 | 21 |
| Total | 1,323 | 213 | 1,017 | 0 | 93 |

* [Session settings](../../../guc-contract.md#settings-fixed-during-a-session) cover five commands for each of 176 settings under two roles. List errors precede the session context check. Eighteen FROM CURRENT cases require read permissions.
* [Routine planner attributes](../../../routine-planner-facts.md) cover ROWS and SUPPORT with catalog projections. The unchanged owner inventories now decide 21 of the previous 61 deferrals. Adding one return flag for the target settles 24 more cases in a separate context.
* [SQL table calls](../../../polymorphic-table-calls.md) cover 14 declarations and include 16 original calls. Fourteen original calls succeed and two fail. Calls requiring `bleat` or `dblink_get_connections` remain outside this comparison.
* [PL/pgSQL scalar planning](../../../plpgsql-scalar-planning.md) gives one possible result in 35 cases and a set of possible results in 39. The caller supplies the scalar type and may specify the null pattern.

The separate [659-command settings replay](vendored-guc-contracts.json) preserves all 387 previous decisions without session metadata. Seven newly resolved statements fail with `55P02`. The compact results now total 380 valid, 14 invalid and 265 unsupported. Supplying a complete session gives 476 valid and 183 invalid. These counts are separate from the four comparisons above.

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

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceCursorCardinality` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `896b2d998830bcbe5a9f5d6f274e446fe6ea75de5d8101a228b8815b629fe141`. The warning-as-error build completed all 2,373 jobs. Both Lean test suites, 1,569 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 53,021 and 53,032 theorems each. The verifier matched 1,191 inputs and 1,186 compiled artifacts.

All 24 focused checks passed. Of 581 integration checks, 580 passed on the first run. The setting domain check still expected SET server_version to defer. After updating it to require SQLSTATE 55P02 on both assurance levels, it passed with the same executable and the unchanged native digest. The four new comparisons used the same test scripts and observations with the previous and current binaries. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 13,044 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Ten additional public checks passed across the four new comparisons.
