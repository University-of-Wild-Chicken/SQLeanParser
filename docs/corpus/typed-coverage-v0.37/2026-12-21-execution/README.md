# PostgreSQL 16.15 prepared commands, privilege changes and routine calls

This [checkpoint](checkpoint.json) follows the [registration replay](../2026-12-21-registrations/README.md). It covers decisions that depend on the prepared plans in a session, grant records, typed SQL arguments or PL/pgSQL command values.

## Changes under supplied inputs

The [paired comparison](focused-comparison.json) records the two parser hashes, the test scripts and the native observations. One case is one command or function invocation in one test context. A command can occur in several contexts. Repeating the same check on canonical SQL or in a second assurance mode adds no cases.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Namespace lookups | 218 | 0 | 5 | 3 | 216 |
| Ownership lookups | 472 | 102 | 0 | 0 | 370 |
| Prepared destinations | 308 | 58 | 204 | 0 | 46 |
| Owner revocations | 318 | 186 | 132 | 0 | 0 |
| SQL functions in FROM | 489 | 243 | 246 | 0 | 0 |
| PL/pgSQL dynamic SQL | 388 | 305 | 83 | 0 | 0 |
| Total | 2,193 | 894 | 670 | 3 | 632 |

The checker decided **1,564 previously deferred cases**. Three earlier rejections now require tablespace information, bringing the net reduction to **1,561 cases**. The six comparisons include only the contexts above. Additional uncertainty controls and the initial-database body counts are separate.

* [Namespace lookup](../../../destination-prerequisites.md#decisions-from-a-namespace-inventory) resolves five REFRESH commands on a sequence without a row type. The checker reopens three missing-method errors. Under the same namespace, the effective tablespace can change the first error from `42704` to `22023` or `42501`.
* [Prepared commands](../../../destination-prerequisites.md#prepared-statements-before-placement) resolve 229 of 275 commands across five plan and namespace snapshots. The 46 remaining creations need placement facts. The other 33 cases supply placement and compare stored values after integer and Boolean input conversion.
* [Owner revocations](../../../owner-acl-transitions.md#revocation-without-column-acls) preserve column effects even with the column grants omitted. The previous ownership replay gains 102 accepted commands. The new replay observes 318 commands across three inventory formats, including 186 successes and 132 errors.
* [SQL functions in FROM](../../../polymorphic-from.md) cover 489 calls to 80 polymorphic functions. Descriptor checks and execution can fail at different stages. The native replay compares both the field descriptions and the execution status.
* [Dynamic SQL](../../../plpgsql-dynamic-sql.md#protected-for-in-execute) covers 215 cursor loops and 173 other calls with supplied command strings. Nine appeared as unsupported controls in earlier INTO and RETURN QUERY tests. A caught SQLSTATE can contribute to a successful return.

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

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceDestinationRegistrations` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `abbee819ebc52b22b1348feddeaf263086df965abf96b05438140ab622715485`. The warning-as-error build, both Lean test suites, 1,566 Python tests and 89 fixture and review checks passed. The trust audit covered 48,281 theorems and matched 1,066 inputs and 1,061 compiled artifacts.

All 512 integration checks passed in the complete run. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 11,669 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
