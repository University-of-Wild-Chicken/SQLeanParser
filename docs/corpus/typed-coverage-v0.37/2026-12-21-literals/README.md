# PostgreSQL 16.15 named calls, domain checks and schema moves

This [checkpoint](checkpoint.json) follows the [deferred compilation replay](../2026-12-21-compilation/README.md). It uses the same [definition index](definition-replay.tsv). The new checks supply call arguments or parts of the catalog. Each comparison counts a source and canonical pair once. The populations below overlap.

## Calls and supplied catalogs

The [paired comparison](focused-comparison.json) records both executable hashes, test script hashes and the outcomes for each group. Of 2,354 test cases, 2,017 previously deferred cases now have decisions. Another 199 were already rejected and 138 schema moves still require more facts. These counts describe test cases and include commands repeated under different assumptions.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Still deferred |
| --- | ---: | ---: | ---: | ---: |
| Named polymorphic calls | 81 | 71 | 10 | 0 |
| Calls in SQL bodies | 248 | 96 | 152 | 0 |
| PL/pgSQL domain checks | 555 | 342 | 213 | 0 |
| Schema moves | 1,271 | 42 | 1,091 | 138 |
| Total | 2,155 | 551 | 1,466 | 138 |

* [Named polymorphic calls](../../../polymorphic-nulls.md#typed-literals-in-named-calls) use signed integers, casts, strings and one-dimensional array constructors. The earlier binary deferred 59 focused calls and 22 calls to vendored declarations. Across these 81 cases, 71 succeed and ten fail. A NULL array skips a strict body. A non-null array of NULLs enters it.
* [SQL body projections](../../../sql-supplied-signatures.md#named-and-mixed-calls-inside-sql-bodies) compare overloads, argument order, omitted defaults and return assignments. With an explicit routine registry 96 of 208 previously deferred registrations succeed and 112 fail. Another 40 pairs fail before registry lookup.
* [PL/pgSQL domain checks](../../../plpgsql-domain-inputs.md#conditional-expressions-and-installed-helpers) resolve 555 contexts across nine routines and four inline blocks. There are 342 successes, 211 CHECK violations and two integer overflows. Twelve controls retain their dependencies.
* [Schema moves](../../../partial-moves.md) use supplied ownership, rename or address inventories. The 1,470 contexts give 42 successful moves to the existing schema, 1,290 refusals and 138 cases still requiring facts. This resolves 1,133 prior deferrals. In five projections of one aggregate command the previous checker reported a missing schema. PostgreSQL rejects the missing argument type first with `42704`. The same correction applies to the full schema-move inventory.

## Body coverage

The [open index](open-obligations.tsv) retains 90 SQL declarations that need polymorphic argument bindings and 48 PL/pgSQL occurrences. Of the latter, 41 named declarations fail before the body can be checked and seven inline blocks fail before execution. The [supplied-catalog comparison](plpgsql-catalog-bodies.json) retains the original 56 PL/pgSQL programs, including eight whose delayed compilation failures were resolved in the preceding checkpoint.

| Body population and context | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 434 SQL declarations, initial catalog | 163 | 181 | 90 |
| 585 direct PL/pgSQL declarations and blocks, initial catalog | 311 | 226 | 48 |
| 434 SQL declarations, [empty table list](../2026-12-19-settings/explicit-sql-replay.json) | 160 | 83 | 191 |
| 585 direct PL/pgSQL declarations and blocks, empty table list | 203 | 157 | 225 |

Two additional psql templates give one rejection and one conditional result in the explicit replay.

## Generated inputs with an empty table list

The [input comparison](input-comparison.json) uses `{"tables":[]}` and repeats the checks with an empty `rawModeVariables` list. It reproduces all earlier decisions and diagnostics. Every deferred case carries a structured contract. None of the additional call arguments, domain definitions or object inventories are present in this comparison.

| PostgreSQL-accepted generated inputs | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 6,204 nonempty default-mode scripts | 566 | 3,171 | 2,467 |
| 462 type names | 103 | 10 | 349 |

## Replay

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceCompilation` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `9630a853f71fe3924fdc8bd918e70efd9f2b0226dcac2317415dd6fb6350872b`. The warning-as-error build, both Lean test suites, 1,566 Python tests and 89 fixture and review checks passed. The trust audit covered 47,152 theorems and matched 1,043 inputs and 1,038 compiled artifacts.

All 500 integration checks passed in the complete run. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 11,416 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
