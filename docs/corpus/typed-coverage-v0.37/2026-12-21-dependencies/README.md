# PostgreSQL 16.15 dependency facts, role changes and routine projections

This [checkpoint](checkpoint.json) follows the [object and routine replay](../2026-12-21-object-paths/README.md). Five new comparisons resolve **3,431 previously deferred cases** with supplied dependencies, ownership inventories, routine arguments or row descriptors.

## Changes with supplied inputs

The [comparison](focused-comparison.json) counts each invocation or statement once per test context. Source and canonical spellings count together. A repeated SQL string in a different context can have a different outcome. Rejections in the invocation tests include failures during binding, row transfer and execution under the supplied inputs. A rejected call does not establish that PostgreSQL would reject its declaration.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Object dependencies | 332 | 173 | 159 | 0 | 0 |
| Role actions | 429 | 360 | 69 | 0 | 0 |
| Declared function results in FROM | 1,784 | 982 | 802 | 0 | 0 |
| Anonymous records in FROM | 185 | 90 | 95 | 0 | 0 |
| PL/pgSQL scans and SELECT INTO | 701 | 316 | 385 | 0 | 0 |
| Total | 3,431 | 1,921 | 1,510 | 0 | 0 |

* [Dependency facts](../../../object-dependencies.md) resolve the 120 extension changes and 73 comments previously missing membership links, type pairs or attached objects. The replay also covers opposite membership changes, absent members and ACL changes. The original inventories still defer those 193 cases and 11 schema moves when the extra facts are absent.
* [Role actions](../../../owner-role-actions.md) cover 143 command and inventory combinations across three registration formats. Of the 360 accepted cases, 207 change catalog entries. The remaining operations can be checked without assuming a change to the stored value.
* [Function results in FROM](../../../polymorphic-projection.md) cover 80 SQL and 18 PL/pgSQL functions with declared results. Anonymous record projections use two upstream SQL declarations and five additional SQL declarations. The tests include aliases, qualified stars, ordinality, explicit record descriptors and the target list width limit.
* [PL/pgSQL row transfer](../../../plpgsql-scan-transfer.md) compares eight upstream functions in 453 variable conflict contexts, 156 scan contexts and 92 SELECT INTO contexts. Another 18 malformed inputs stay unsupported.

The earlier role comparisons now resolve 22 of 26 outstanding cases per ownership format, 20 approvals and two rejections. These 66 decisions also appear in the 429 role cases above. The four remaining commands in each format refer to a database whose name is open in that inventory. The new replay checks the commands again with database facts. The separate 2,801-case partial privilege comparison now has 844 valid, 1,703 invalid and 254 unsupported outcomes.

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

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceObjectPaths` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `24473c417ee01d808e03744d44ed8809f58e35ff39cba37161e2b6b851e43e6e`. The warning-as-error build, both Lean test suites, 1,566 Python tests and 89 fixture and review checks passed. The trust audit covered 49,092 theorems and matched 1,088 inputs and 1,083 compiled artifacts.

All 526 integration checks passed in the complete run. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 11,911 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
