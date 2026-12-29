# PostgreSQL 16.15 settings, role changes and pagination

This [checkpoint](checkpoint.json) follows the [stock settings replay](../2026-12-21-stock-settings/README.md). Four paired comparisons resolve **3,692 previously deferred test cases**. The separate upstream setting comparison resolves 187 of 469 remaining commands with an empty table list. The two populations overlap.

## Paired comparisons

The [comparison](focused-comparison.json) counts each invocation or statement once per test context. Source and canonical spellings count together. A repeated SQL string in a different context can have a different outcome. Rejections in the invocation tests include failures during binding, row transfer and execution under the supplied inputs. A rejected call does not establish that PostgreSQL would reject its declaration.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Stock values | 789 | 492 | 297 | 0 | 0 |
| Role changes | 857 | 839 | 18 | 0 | 0 |
| LIMIT, OFFSET and FETCH | 1,866 | 634 | 1,232 | 0 | 0 |
| PL/pgSQL comparison helper | 180 | 180 | 0 | 0 | 0 |
| Total | 3,692 | 2,145 | 1,547 | 0 | 0 |

* [Stock settings](../../../guc-contract.md#stock-setting-actions) cover numeric normalization, enum aliases, search paths, partial DateStyle changes and two more planner switches. A successful write can depend on the prior session display or reset value.
* [Role changes](../../../session-actions.md#password-presence-and-planner-defaults) cover 568 password actions and 289 planner defaults. The tests exercise 501 changes to the projected state. PostgreSQL rejected 18 Boolean inputs.
* [Pagination](../../../polymorphic-pagination.md) covers callers of 105 installed functions. A count of zero can suppress evaluation of the callee. A positive offset still demands rows when the count permits execution.
* [PL/pgSQL scalar calls](../../../plpgsql-scalar-inputs.md) derive the result of a comparison from the supplied helper definition. The gate includes 108 calls across three upstream definitions, 72 calls using variants, and 28 separate controls that still require a consistent binding.

## Upstream settings

The [compact comparison](compact-upstream.json) uses all 659 commands in the [pinned cohort](vendored-guc-contracts.json). With only `{"tables":[]}`, all 190 previous decisions and their actions were preserved. The additional 183 acceptances and four refusals bring the compact totals to 370 accepted, seven rejected and 282 deferred. PostgreSQL rejected two compression choices, a NaN cost and an excessive delay. A complete session snapshot still gives 476 acceptances and 183 refusals. Source and rendered spellings agree with fresh backend observations.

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

The [input comparison](input-comparison.json) uses `{"tables":[]}` and repeats the checks with an empty `rawModeVariables` list. Both forms resolve the same two previously deferred role changes. They preserve all earlier decisions and their diagnostics. The two generated password statements are syntax probes. The role comparison uses synthetic NOLOGIN roles for execution. Every deferred case carries a structured contract. None of the additional caller descriptors, command values or object inventories are present in this comparison.

| PostgreSQL-accepted generated inputs | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 6,204 nonempty default-mode scripts | 589 | 3,171 | 2,444 |
| 462 type names | 103 | 10 | 349 |

## Replay

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceStockSettings` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `9181115c9b438e43bf3206249db2e26ac40e177fa582f5dee25e70cadfca40e1`. The warning-as-error build completed all 2,249 jobs. Both Lean test suites, 1,569 Python tests and 89 fixture and review checks passed. The trust audit covered 50,624 theorems and matched 1,129 inputs and 1,124 compiled artifacts.

All 24 focused and 549 integration checks passed. The first integration run passed 545 checks. Four passed on rerun after updating earlier deferral expectations for numeric settings, paginated PL/pgSQL calls and self password changes. All reruns used the same parser binary. The four new comparisons used the same test scripts and observations with the previous and current binaries. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 12,362 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Ten additional public checks passed across the four new comparisons.
