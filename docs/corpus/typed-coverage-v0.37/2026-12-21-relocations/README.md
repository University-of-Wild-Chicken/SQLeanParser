# PostgreSQL 16.15 schema moves, access privileges and routine bodies

This [checkpoint](checkpoint.json) follows the [dependency and projection replay](../2026-12-21-dependencies/README.md). The new comparisons resolve **3,522 previously deferred cases** with supplied catalogs, arguments and result descriptors.

## Changes with supplied inputs

The [comparison](focused-comparison.json) counts each invocation or statement once per test context. Source and canonical spellings count together. A repeated SQL string in a different context can have a different outcome. Rejections in the invocation tests include failures during binding, row transfer and execution under the supplied inputs. A rejected call does not establish that PostgreSQL would reject its declaration.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Namespace changes | 287 | 148 | 139 | 0 | 0 |
| Privilege scope | 807 | 438 | 369 | 0 | 0 |
| Predicates on polymorphic functions in FROM | 1,672 | 541 | 1,131 | 0 | 0 |
| PL/pgSQL result streams | 756 | 204 | 552 | 0 | 0 |
| Total | 3,522 | 1,331 | 2,191 | 0 | 0 |

* [Namespace changes](../../../schema-relocation.md) preserve procedure argument modes, check destination keys and retarget the affected namespace dependencies. These comparisons include 98 of the 138 open cases from the earlier [partial move replay](../../../partial-moves.md). The [address replay](../../../address-lookup.md) also contains ten of these decisions. The two earlier comparisons are listed separately in the JSON and do not add to the total.
* [Privilege scope](../../../privilege-scope.md) covers schema membership, language trust and physically null ACLs. In 384 of the 438 accepted cases the stored privileges changed. The replay uses 269 test contexts in three registration formats.
* [Function predicates](../../../polymorphic-predicates.md) cover 80 SQL and 18 PL/pgSQL functions with declared results and seven SQL functions with anonymous records. The checker follows nested Boolean tests and distinguishes operand lookup errors from type errors.
* [PL/pgSQL result streams](../../../plpgsql-stream-transfer.md) cover 300 sequence calls and 456 mapped series calls across two upstream functions. A failed RETURN NEXT can consume a sequence value. A descriptor error in RETURN QUERY can occur before a mapper is called.

The partial move replay still defers 40 cases involving extensions, temporary namespaces or missing signatures. The address replay still defers 194 cases without further object or dependency facts. The initial-catalog body counts are unchanged.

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

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceDependencies` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `bee3e460cd47e855396e9cd9b43bcfff6bc2bcf7ae68e67259f48596d1f59177`. The warning-as-error build resumed after an interruption and completed all 2,183 jobs. Both Lean test suites, 1,566 Python tests and 89 fixture and review checks passed. The trust audit covered 49,375 theorems and matched 1,096 inputs and 1,091 compiled artifacts.

All 530 distinct integration checks passed across the parallel run and a serial replay. The parallel run had 2 subprocess timeouts at 30 seconds. The affected checks (`check_plpgsql_row_coercion_cli`, `check_polymorphic_mixed_cli`) passed individually with the same executable, arguments and time limits. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 11,999 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
