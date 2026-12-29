# PostgreSQL 16.15 stock settings and function calls

This [checkpoint](checkpoint.json) follows the [session actions replay](../2026-12-21-session-actions/README.md). Four comparisons resolve **4,305 previously deferred test cases**. Of these, 290 require only an empty table list under the stock setting profile. The remaining 4,015 use database, role or invocation details.

## Paired comparisons

The [comparison](focused-comparison.json) counts each invocation or statement once per test context. Source and canonical spellings count together. A repeated SQL string in a different context can have a different outcome. Rejections in the invocation tests include failures during binding, row transfer and execution under the supplied inputs. A rejected call does not establish that PostgreSQL would reject its declaration.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Stock settings | 290 | 201 | 89 | 0 | 0 |
| Database-specific role settings | 1,186 | 414 | 772 | 0 | 0 |
| DISTINCT ON | 2,086 | 709 | 1,377 | 0 | 0 |
| PL/pgSQL composite arithmetic | 743 | 546 | 197 | 0 | 0 |
| Total | 4,305 | 1,870 | 2,435 | 0 | 0 |

* [Stock settings](../../../guc-contract.md#stock-setting-actions) describe a symbolic write, a reset or an error. A valid command can restore an unknown session value or quote an identifier according to the backend settings.
* [Database-specific role settings](../../../database-role-actions.md) check the connected database and owner authority. PostgreSQL changed a setting in 302 successful cases. Four generated cases now have decisions with session facts and the connected database name.
* [DISTINCT ON](../../../polymorphic-distinct-on.md) checks key resolution and ordering across 105 installed functions, including 100 upstream functions. An invocation can fail after binding succeeds.
* [Composite arithmetic](../../../plpgsql-composite-inputs.md) checks four upstream PL/pgSQL functions with different integer field widths. PostgreSQL reported 165 overflows and 32 divisions by zero. An additional 15 malformed or inconsistent input contexts remain open.

## Upstream settings

A separate [comparison](compact-upstream.json) uses all 659 statements in the [pinned setting cohort](vendored-guc-contracts.json). With only `{"tables":[]}`, the previous parser deferred all of them. The new checker accepts 187 and rejects three, leaving 469 conditional. The rejected commands set `default_with_oids` to true or supplied invalid values for `password_encryption`. Both spellings of each newly decided case match a fresh PostgreSQL 16.15 backend. With the full session snapshot the same cohort still has 476 successes and 183 rejections. The 190 new compact decisions are reported separately from the four comparisons above.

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

The [input comparison](input-comparison.json) uses `{"tables":[]}` and repeats the checks with an empty `rawModeVariables` list. Both forms resolve the same 16 previously deferred SET and RESET commands. They preserve all earlier decisions and their diagnostics. These 16 also appear in the stock settings comparison above. Every deferred case carries a structured contract. None of the additional caller descriptors, command values or object inventories are present in this comparison.

| PostgreSQL-accepted generated inputs | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 6,204 nonempty default-mode scripts | 587 | 3,171 | 2,446 |
| 462 type names | 103 | 10 | 349 |

## Replay

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceSessionActions` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `a60e13f7828e67f90bdfbd2aa053b72e9f68fff75f6802159e2b71228ddce219`. The warning-as-error build completed all 2,237 jobs. Both Lean test suites, 1,568 Python tests and 89 fixture and review checks passed. The trust audit covered 50,414 theorems and matched 1,123 inputs and 1,118 compiled artifacts.

All 24 focused and 545 integration checks passed. The four new comparisons used the same test scripts and observations with the previous and current binaries. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 12,296 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Ten additional public checks passed across the four new comparisons.
