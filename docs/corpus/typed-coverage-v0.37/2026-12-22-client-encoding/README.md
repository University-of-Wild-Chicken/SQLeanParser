# PostgreSQL 16.15 client encoding, table sources and routine calls

This [checkpoint](checkpoint.json) follows the [role defaults replay](../2026-12-22-role-enums/README.md). The parser decides **2,792 of 2,808 previously deferred cases** in four comparisons. The remaining 16 need further catalog facts or checks.

## Paired comparisons

The [comparison](focused-comparison.json) counts each statement or invocation once per context. Original and canonical spellings count together. A single statement can appear with more than one catalog.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Client encoding | 1,459 | 1,371 | 88 | 0 | 0 |
| CREATE TABLE OF and LIKE | 428 | 307 | 105 | 0 | 16 |
| SQL calls using installed ranges | 589 | 334 | 255 | 0 | 0 |
| PL/pgSQL dynamic commands | 332 | 272 | 60 | 0 | 0 |
| Total | 2,808 | 2,284 | 508 | 0 | 16 |

* [Client encoding](../../../client-encoding.md) covers all 42 PostgreSQL names in a UTF8 database. The comparison checks 352 session assignments and 1,107 persistent settings. The stored spelling and the active display can differ. In the separate [659-command replay](vendored-guc-contracts.json), the compact contract preserves 394 decisions and accepts both spellings of SET client_encoding TO UTF8. The totals are now 382 valid, 14 invalid and 263 deferred.
* [Table sources](../../../table-sources.md) establish the column list and effective access for a visible composite type or table. PostgreSQL created 305 tables and skipped two existing targets. The 16 outstanding comparisons still need source facts or rules for optional copies. Five separate regressions cover skipped permanent destinations and long field names.
* [SQL range calls](../../../polymorphic-named-ranges.md) use one installed range definition and a routine registry. The 25 declarations include 18 from the upstream corpus. The original call to `dup(textrange('aaa', 'bbb'))` succeeds under the setup in `test_setup.sql`. Thirteen guard cases stay outside the count.
* [Dynamic PL/pgSQL](../../../plpgsql-dynamic-analysis.md) covers 21 distinct upstream helpers and four additional exception blocks. A caught SQL error can produce a valid return value. Sixty errors escape. Fifteen guards outside the count retain their deferrals.

These results depend on the additional catalog and invocation inputs. A resolved call can refer to a declaration that is still open without a caller.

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

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceRoleEnums` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `f56533ce757e192bced76c832cbc151ded77c28fdadb833d5e379d46fd94e506`. The warning-as-error build completed all 2,403 jobs. Both Lean test suites, 1,571 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 53,605 and 53,616 theorems each. The verifier matched 1,206 inputs and 1,201 compiled artifacts.

All 24 focused checks passed. All 589 distinct integration checks passed on the final binary. The preliminary run flagged two outdated expectations for settings totals and the initial role profile. The final checks verify both new UTF8 actions, all 394 prior settings decisions and 93 utility pairs. The three initial SET NAMES cases now require both the general role profile and its explicit UTF8 conversion assumptions. The four new comparisons used the same test scripts and observations with the previous and current binaries. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 13,209 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Ten additional public checks passed across the four new comparisons.
