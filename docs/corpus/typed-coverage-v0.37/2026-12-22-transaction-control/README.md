# PostgreSQL 16.15 transaction control, renames and routine inputs

This [checkpoint](checkpoint.json) follows the [session identity replay](../2026-12-22-identity-actions/README.md). The expanded checker decides **689 of 748 previously deferred cases** across four comparisons. The separate empty-table replay resolves one generated script. These populations overlap.

## Paired comparisons

The [comparison](focused-comparison.json) counts each statement or invocation once per test context, including the original and canonical spellings together. The same SQL can have different outcomes under different inputs. Routine checks assume successful installation. A rejection at binding, planning or first use can follow a valid declaration.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Transaction control | 236 | 8 | 201 | 0 | 27 |
| RENAME | 107 | 23 | 76 | 0 | 8 |
| SQL callers over VALUES | 217 | 181 | 36 | 0 | 0 |
| PL/pgSQL series planning | 188 | 24 | 140 | 0 | 24 |
| Total | 748 | 236 | 453 | 0 | 59 |

* [Transaction control](../../../transaction-prerequisites.md) covers 22 generated commands, 47 upstream statements and five qualified references across three phases, with further checks for partial inputs and pending rows. A failed session rejects the command before lookup. An idle session rejects LOCK and warns on SET CONSTRAINTS.
* [RENAME](../../../rename-prerequisites.md) uses complete relation names to prove 23 unchanged skips, 10 missing parents and 66 impossible writes. A collision rules out success even when the first native error depends on privileges or object kind. Eight cases need more evidence. Eleven extra precedence and input checks are excluded from this table.
* [SQL callers](../../../polymorphic-values.md) supply VALUES columns to 82 distinct polymorphic declarations. The checker resolves columns before binding arguments. It distinguishes a skipped strict call from a SQL function whose body still fails during planning.
* [PL/pgSQL series planning](../../../plpgsql-series-planning.md) resolves 24 empty results and 140 failures before a helper or sequence is called. The remaining 24 cases need input values or helper behavior. Both upstream declarations still fail registration in the initial database.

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

The [input comparison](input-comparison.json) uses `{"tables":[]}` and repeats the checks with an empty `rawModeVariables` list. Both forms resolve the previously deferred `SET CONSTRAINTS ALL DEFERRED` command. They preserve all earlier decisions and their diagnostics. A live session can defer all deferrable constraints without examining pending rows. Immediate checking may still fail. Every deferred case carries a structured contract. None of the additional caller descriptors, command values or object inventories are present in this comparison.

| PostgreSQL-accepted generated inputs | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 6,204 nonempty default-mode scripts | 597 | 3,171 | 2,436 |
| 462 type names | 103 | 10 | 349 |

## Replay

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceIdentityActions` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `988b306a7c70740dd49af88aeefb741323b9bad265653787bd568dceabb57ced`. The warning-as-error build completed all 2,295 jobs. Both Lean test suites, 1,569 Python tests and 89 fixture and review checks passed. The trust audit covered 51,592 theorems and matched 1,152 inputs and 1,147 compiled artifacts.

All 24 focused and 561 integration checks passed. The four new comparisons used the same test scripts and observations with the previous and current binaries. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 12,615 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Ten additional public checks passed across the four new comparisons.
