# PostgreSQL 16.15 routine lookup, privileges and row assignment

This [checkpoint](checkpoint.json) follows the [schema move and routine replay](../2026-12-21-relocations/README.md). The new comparisons resolve **4,081 previously deferred cases** with supplied catalogs, arguments and result descriptors.

## Changes with supplied inputs

The [comparison](focused-comparison.json) counts each invocation or statement once per test context. Source and canonical spellings count together. A repeated SQL string in a different context can have a different outcome. Rejections in the invocation tests include failures during binding, row transfer and execution under the supplied inputs. A rejected call does not establish that PostgreSQL would reject its declaration.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Procedure and routine references | 432 | 93 | 339 | 0 | 0 |
| Extension destinations | 100 | 3 | 97 | 0 | 0 |
| Column privileges | 879 | 450 | 429 | 0 | 0 |
| Filters on polymorphic functions | 1,938 | 782 | 1,156 | 0 | 0 |
| Composite SELECT INTO | 732 | 205 | 527 | 0 | 0 |
| Total | 4,081 | 1,533 | 2,548 | 0 | 0 |

* [Procedure and routine lookup](../../../routine-lookup.md) uses input types to resolve comments, schema moves and extension members when omitted output arguments cannot change the decision. The [earlier schema move replay](../../../partial-moves.md) goes from 40 to 36 deferred cases. Those four changes are reported separately.
* [Extension placement](../../../routine-lookup.md#extension-destinations) reaches the same result for every compatible CREATE privilege and destination membership. Eight additional controls in the 108-case matrix remain open.
* [Column privileges](../../../column-authority.md) model grant options and issuer selection for non-owners. The 293 test contexts appear under three registration formats. Of the 450 acceptances, 147 changed stored ACLs.
* [Function filters](../../../polymorphic-filters.md) compare callers of SQL and PL/pgSQL functions. Some constant filters allow PostgreSQL to skip a body. The rule checks whether planning can still raise an error.
* [Composite assignment](../../../plpgsql-composite-into.md) uses physical descriptors or table and composite registries. The tests include 96 executions of the original two upstream DO blocks and 636 derived cases. The model checks conversion order, dropped attributes and strict assignment behavior.

The five comparisons measure outcomes with supplied facts. The initial-catalog body counts are unchanged.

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

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceRelocations` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `1da6a2eb4bb50535e7f4514faee105237fbbb58a101dbe90fccf8a977f6d9c1e`. After an interruption and a correction to the earlier WHERE test, the warning-as-error build completed all 2,201 jobs. Both Lean test suites, 1,566 Python tests and 89 fixture and review checks passed. The trust audit covered 49,648 theorems and matched 1,105 inputs and 1,100 compiled artifacts.

All 22 focused checks passed on a fresh run after an interruption. The full suite resumed after interruptions at 41 and 150 checks. Each restart verified the saved parser hash and command arguments. The saved logs and results were checked for changes after the run. All 535 integration checks passed. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 12,099 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
