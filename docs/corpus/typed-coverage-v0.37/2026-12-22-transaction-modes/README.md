# PostgreSQL 16.15 transaction modes, table creation and function calls

This [checkpoint](checkpoint.json) follows the [stock values replay](../2026-12-22-stock-values/README.md). Four paired comparisons resolve **3,289 previously deferred test cases**. The separate upstream setting comparison resolves seven of 282 remaining commands with an empty table list. The two populations overlap.

## Paired comparisons

The [comparison](focused-comparison.json) counts each invocation or statement once per test context. Source and canonical spellings count together. A repeated SQL string in a different context can have a different outcome. Rejections in the invocation tests include failures during binding, row transfer and execution under the supplied inputs. A rejected call does not establish that PostgreSQL would reject its declaration.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Transaction modes | 327 | 309 | 18 | 0 | 0 |
| Table registration | 61 | 3 | 51 | 0 | 7 |
| GROUP BY and HAVING | 2,389 | 517 | 1,872 | 0 | 0 |
| PL/pgSQL inherited domains | 519 | 257 | 262 | 0 | 0 |
| Total | 3,296 | 1,086 | 2,203 | 0 | 7 |

* [Transaction mode checks](../../../guc-contract.md#transaction-modes) compare the ordered actions with PostgreSQL while idle, during a transaction and after a snapshot. Each command counts once across the three phases.
* [Table registration](../../../table-creation-prerequisites.md) uses partial object and namespace information. Seven cases lack enough facts to settle the declaration. In a separate overlapping replay of 116 statements across 11 partial catalogs, 129 of 465 deferrals become registration failures. All 811 earlier decisions were preserved. These proofs identify obstructions without claiming which error PostgreSQL will raise first.
* [Grouping](../../../polymorphic-grouping.md) checks queries over 105 installed functions. The comparison includes binding errors and execution outcomes, including queries with hidden grouping keys.
* [PL/pgSQL local assignments](../../../plpgsql-domain-inputs.md) use supplied domain chains. PostgreSQL accepted 257 cases and rejected 262 for nullability, CHECK violations or integer overflow. A further 98 controls are outside the count.

## Successive transaction settings

The [sequence replay](transaction-sequences.json) runs four five-command sequences while idle, inside a transaction and after a snapshot. Each step takes the preceding parser output as its session. PostgreSQL executes the same prefix in fresh connections for the source and canonical SQL. All 60 steps agree on the six current settings and their values after commit and rollback. For example, a session default of SERIALIZABLE and a local override of READ UNCOMMITTED can give different immediate and committed values. These checks are additional controls outside the paired totals.

## Upstream settings

The [compact comparison](compact-upstream.json) uses all 659 commands in the [pinned cohort](vendored-guc-contracts.json). With only `{"tables":[]}`, all 377 previous decisions and actions were preserved. Seven new acceptances bring compact totals to 377 accepted, seven rejected and 275 deferred. A complete session snapshot still gives 476 acceptances and 183 refusals. Source and rendered spellings agree with fresh backend observations.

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

The [input comparison](input-comparison.json) uses `{"tables":[]}` and repeats the checks with an empty `rawModeVariables` list. Both forms resolve the same five previously deferred changes to transaction defaults. They preserve all earlier decisions and their diagnostics. The five probes include repeated DEFERRABLE clauses and session and local scopes. Every deferred case carries a structured contract. None of the additional caller descriptors, command values or object inventories are present in this comparison.

| PostgreSQL-accepted generated inputs | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 6,204 nonempty default-mode scripts | 594 | 3,171 | 2,439 |
| 462 type names | 103 | 10 | 349 |

## Replay

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceStockValues` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `62c9b29413603cd0b008b53cad4fee80cfbcaad77d6c800d9b0c9c91dfa3b87e`. The warning-as-error build completed all 2,263 jobs. Both Lean test suites, 1,569 Python tests and 89 fixture and review checks passed. The trust audit covered 50,899 theorems and matched 1,136 inputs and 1,131 compiled artifacts.

All 24 focused and 553 integration checks passed. The first integration run passed 552 checks. The table production check passed on rerun with the same parser after its namespace comparison was extended to check new table registrations and logical failures. It still pins the earlier decisions. The four new comparisons used the same test scripts and observations with the previous and current binaries. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 12,439 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Ten additional public checks passed across the four new comparisons.
