# PostgreSQL 16.15 cursor cardinality, routine ownership and calls

This [checkpoint](checkpoint.json) follows the [role defaults replay](../2026-12-22-role-booleans/README.md). The checker decided **1,495 of 1,556 previously deferred cases** across four local comparisons. Sixty-one routine changes still require additional catalog facts.

## Paired comparisons

The [comparison](focused-comparison.json) counts each command or invocation in one context, including original and canonical spellings together. The same command may appear in multiple catalogs. Separate cursor and decimal controls are excluded.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Cursor bounds and declarations | 418 | 381 | 37 | 0 | 0 |
| Routine properties with owner facts | 832 | 303 | 468 | 0 | 61 |
| Polymorphic SQL target lists | 168 | 82 | 86 | 0 | 0 |
| PL/pgSQL composite decimals | 138 | 112 | 26 | 0 | 0 |
| Total | 1,556 | 878 | 617 | 0 | 61 |

* [Cursor cardinality](../../../cursor-cardinality.md) covers 36 declarations and 382 movements. Six separate controls each exhibit success and failure on different data.
* [Routine properties](../../../routine-property-owners.md) cover 48 generated pairs in five catalogs and three owner projections, plus 112 additional cases. The checker decided 678 of the 720 generated cases.
* [SQL target lists](../../../polymorphic-target-list.md) include ten original upstream calls and other callers over 74 declarations. The supplied registry closes routine lookup.
* [PL/pgSQL composite inputs](../../../plpgsql-composite-numeric.md) cover four unchanged upstream functions. Decimal arithmetic uses the supplied field types and evaluated argument values. Declaration validity remains separate.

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

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceRoleBooleans` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `fbf5d50b94c11aa35460b5ed1941aa77a1dd607abc220bf2ff425f90f0d47f89`. The warning-as-error build completed all 2,357 jobs. Both Lean test suites, 1,569 Python tests and 89 fixture and review checks passed. The trust audit covered 52,749 theorems and matched 1,183 inputs and 1,178 compiled artifacts.

All 24 focused and 577 integration checks passed. The four new comparisons used the same test scripts and observations with the previous and current binaries. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 12,956 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Ten additional public checks passed across the four new comparisons.
