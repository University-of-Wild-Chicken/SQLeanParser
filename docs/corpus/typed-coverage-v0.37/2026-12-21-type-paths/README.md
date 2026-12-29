# PostgreSQL 16.15 type lookup, grants and polymorphic functions

This [checkpoint](checkpoint.json) follows the [prepared command and routine replay](../2026-12-21-execution/README.md). It checks PostgreSQL catalog lookups using partial ownership records, grants by non-owners and output types of polymorphic SQL and PL/pgSQL calls.

## Changes under supplied inputs

The [comparison](focused-comparison.json) records parser hashes, scripts, native outcomes and the decision counts. Each observation pairs a statement, type reference or invocation with a test context. Original and canonical spellings count once. The same text may appear in more than one context.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Type names, ownership and comments | 1,034 | 432 | 596 | 0 | 6 |
| Non-owner privileges | 816 | 501 | 315 | 0 | 0 |
| Earlier ownership comparisons | 370 | 0 | 24 | 0 | 346 |
| SQL SELECT targets | 1,175 | 778 | 397 | 0 | 0 |
| PL/pgSQL functions in FROM | 269 | 121 | 148 | 0 | 0 |
| Total | 3,664 | 1,832 | 1,480 | 0 | 352 |

The five comparisons resolve **3,312 previously deferred cases**. These gains need the inputs described below. The empty table list and initial-database results use separate contexts.

* [Type lookup](../../../type-paths.md) resolves 698 type references, 234 owner changes and 96 comments. Six transfers can affect unregistered relations or multiranges. The checker needs those dependencies to report the successor.
* [Non-owner privileges](../../../privilege-authority.md) cover 816 commands. Of 501 successes, 78 changed the ACL. The [earlier ownership replay](../../../partial-privileges.md) resolves 24 more denials. It still needs more facts for 346 cases.
* [Positional SQL calls](../../../polymorphic-targets.md) cover 1,175 inputs across 74 functions. A single SELECT expression has one output column even when that column contains a composite value.
* [PL/pgSQL calls in FROM](../../../plpgsql-range.md) cover 269 inputs across 18 definitions. An error in the function can occur before PostgreSQL checks the result row against the requested descriptor.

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

The [input comparison](input-comparison.json) uses `{"tables":[]}` and repeats the checks with an empty `rawModeVariables` list. It reproduces all earlier decisions and diagnostics. Every deferred case carries a structured contract. None of the additional caller descriptors, command values or object inventories are present in this comparison.

| PostgreSQL-accepted generated inputs | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 6,204 nonempty default-mode scripts | 566 | 3,171 | 2,467 |
| 462 type names | 103 | 10 | 349 |

## Replay

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceExecution` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `0426e27793da1070fec88f39965dfac3bf02d1bb63542537417833752888b41c`. The warning-as-error build, both Lean test suites, 1,566 Python tests and 89 fixture and review checks passed. The trust audit covered 48,480 theorems and matched 1,073 inputs and 1,068 compiled artifacts.

All 516 integration checks passed in the complete run. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 11,746 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
