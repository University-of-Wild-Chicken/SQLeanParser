# PostgreSQL 16.15 session identity, extension addresses and aggregate calls

This [checkpoint](checkpoint.json) follows the [transaction mode replay](../2026-12-22-transaction-modes/README.md). Four paired comparisons resolve **4,849 previously deferred test cases**. The separate upstream setting comparison resolves three of 275 remaining commands with an empty table list. The two populations overlap.

## Paired comparisons

The [comparison](focused-comparison.json) counts each invocation or statement once per test context. Source and canonical spellings count together. A repeated SQL string in a different context can have a different outcome. Rejections in the invocation tests include failures during binding, row transfer and execution under the supplied inputs. A rejected call does not establish that PostgreSQL would reject its declaration.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Session identity | 300 | 183 | 117 | 0 | 0 |
| Extension addresses | 998 | 135 | 863 | 0 | 0 |
| Aggregates over polymorphic functions | 2,871 | 1,123 | 1,748 | 0 | 0 |
| PL/pgSQL aggregate bodies | 680 | 466 | 214 | 0 | 0 |
| Total | 4,849 | 1,907 | 2,942 | 0 | 0 |

* [Session identity actions](../../../guc-contract.md#session-identity-actions) distinguish a saved role from an explicit selection of NONE. A further 132 cases lack sufficient evidence. The complete-session check includes 45 cached reset operations. The prior parser predicted 22 wrong role images and seven erroneous permission refusals. PostgreSQL and the current checker agree on all 45.
* [Extension addresses](../../../extension-addresses.md) use the supplied extension inventory to check object registration and comments. A further 100 cases need membership facts. Eight additional probes test metadata guards.
* [Aggregate targets](../../../polymorphic-aggregates.md) check binding, filters and grouping in calls to 105 installed functions. Fifteen controls are outside the count.
* [PL/pgSQL aggregates](../../../plpgsql-aggregate-calls.md) cover 340 ordered input groups. Each group is checked twice, once for the transition function with a supplied final function and once for the final function with a supplied transition. Twenty-seven controls still require more information.

## Upstream settings

The [compact comparison](compact-upstream.json) covers all 659 commands in the [pinned cohort](vendored-guc-contracts.json). With only `{"tables":[]}`, the parser preserved all 384 earlier decisions and their actions. Three additional resets now succeed. The totals are 380 valid, seven invalid and 272 deferred. A complete session snapshot gives 476 valid and 183 invalid results.

The [role comparison](identity-comparison.json) supplies a complete name inventory and the current user's SET permissions. Of 162 previously deferred role commands, eight are valid, 153 name missing roles and one needs the original login. Adding the missing roles changes the available facts. In a separate comparison of the 153 commands under that inventory, 73 are valid and 80 still need the login. These two comparisons overlap each other and the compact population.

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

The [input comparison](input-comparison.json) uses `{"tables":[]}` and repeats the checks with an empty `rawModeVariables` list. Both forms resolve the same two previously deferred session authorization resets. They preserve all earlier decisions and their diagnostics. Both SET SESSION AUTHORIZATION DEFAULT and RESET SESSION AUTHORIZATION restore the two cached settings. Every deferred case carries a structured contract. None of the additional caller descriptors, command values or object inventories are present in this comparison.

| PostgreSQL-accepted generated inputs | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 6,204 nonempty default-mode scripts | 596 | 3,171 | 2,437 |
| 462 type names | 103 | 10 | 349 |

## Replay

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceTransactionModes` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `f3a8809cf9ce3ff5fce48adb83e1c54dcc597dc862078dcfbd644efbf055cedd`. The warning-as-error build completed all 2,279 jobs. Both Lean test suites, 1,569 Python tests and 89 fixture and review checks passed. The trust audit covered 51,353 theorems and matched 1,144 inputs and 1,139 compiled artifacts.

All 24 focused and 557 integration checks passed. The four new comparisons used the same test scripts and observations with the previous and current binaries. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 12,527 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Ten additional public checks passed across the four new comparisons.
