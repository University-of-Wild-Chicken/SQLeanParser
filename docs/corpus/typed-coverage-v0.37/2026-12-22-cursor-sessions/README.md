# PostgreSQL 16.15 cursor sessions, role changes and routine inputs

This [checkpoint](checkpoint.json) follows the [transaction control replay](../2026-12-22-transaction-control/README.md). The checker decides **1,868 of 1,952 previously deferred cases** across four comparisons. In five separate cases it now reports the failed transaction before an error in a cursor declaration.

## Paired comparisons

The [comparison](focused-comparison.json) counts each statement or invocation once per test context, including the original and canonical spellings together. The same SQL can have different outcomes under different inputs. Routine checks assume successful installation. A rejection at binding, planning or first use can follow a valid declaration.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Cursor sessions | 388 | 77 | 251 | 0 | 60 |
| Role changes | 887 | 435 | 452 | 0 | 0 |
| SQL calls with mixed NULL inputs | 193 | 174 | 19 | 0 | 0 |
| PL/pgSQL series bounds | 484 | 148 | 312 | 0 | 24 |
| Total | 1,952 | 834 | 1,034 | 0 | 84 |

* [Cursor sessions](../../../cursor-contract.md) cover 310 phase checks, 42 query descriptors and 36 movements with bounded results. Sixty cases still need portal information. The five corrected diagnostics are excluded from the table. PostgreSQL reports `25P02` in an aborted transaction even when the declaration has conflicting options or SELECT INTO.
* [Role changes](../../../role-ddl.md) cover 444 commands in failed transactions and 443 with a supplied live session and role inventory. Twelve additional controls check when information is insufficient.
* [SQL callers](../../../polymorphic-mixed-values.md) supply mixed NULL and non-NULL VALUES rows to 82 distinct polymorphic declarations. Each column gets a common type and each row retains its own NULL flags for strict calls.
* [PL/pgSQL series](../../../plpgsql-series-bounds.md) cover two upstream definitions with partial limits or helper observations. Twenty-four cases have a nonempty range and still need helper results. Both declarations require a named result type for installation.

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

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceTransactionControl` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `4433c7605e9895d7fa172cdc98840c07944e31728f926c9effc11020b6c33f62`. The warning-as-error build completed all 2,311 jobs. Both Lean test suites, 1,569 Python tests and 89 fixture and review checks passed. The trust audit covered 51,854 theorems and matched 1,160 inputs and 1,155 compiled artifacts.

All 24 focused and 565 integration checks passed. The four new comparisons used the same test scripts and observations with the previous and current binaries. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 12,703 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Ten additional public checks passed across the four new comparisons.
