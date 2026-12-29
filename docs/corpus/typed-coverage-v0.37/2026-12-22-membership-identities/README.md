# PostgreSQL 16.15 session identity, relation lookup and routine calls

This [checkpoint](checkpoint.json) follows the [numeric defaults replay](../2026-12-22-role-numbers/README.md). The parser decides **1,778 of 1,778 previously deferred cases** in four comparisons. These counts apply to the selected contexts. Separate controls check that missing evidence still leads to a deferral.

## Paired comparisons

The [comparison](focused-comparison.json) counts each statement or invocation once per context. Original and canonical spellings count together. A single statement can appear with more than one catalog.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Role selection and authorization | 395 | 241 | 154 | 0 | 0 |
| ALTER with relation catalogs | 888 | 104 | 784 | 0 | 0 |
| EXPLAIN on SQL table functions | 211 | 97 | 114 | 0 | 0 |
| PL/pgSQL temporary views | 284 | 284 | 0 | 0 | 0 |
| Total | 1,778 | 726 | 1,052 | 0 | 0 |

* [Role selection](../../../membership-identities.md) includes 159 upstream commands with test grants. A superuser login has switched session authorization to the database owner and selected a different effective role. PostgreSQL accepts 100 and denies 59. With only an empty table list, all 159 still defer. The other 236 cases exercise 59 commands under four identity configurations.
* [Relation lookup](../../../relation-rule-lookup.md) covers 190 generated commands across selected catalogs and additional qualified commands. PostgreSQL recorded 42 catalog changes. The comparison checks the resulting rule modes and preserves unrelated rules. An additional 28 controls lack sufficient evidence.
* [SQL function plans](../../../polymorphic-explain.md) cover seven upstream definitions and include both original EXPLAIN occurrences. PostgreSQL plans 97 calls. It rejects 61 during child analysis, 32 while processing EXPLAIN options and 21 when checking the function result during planning. The comparison excludes execution with ANALYZE.
* [PL/pgSQL inspections](../../../plpgsql-view-inspections.md) use five helper bodies in fresh sessions. The comparison includes 53 existing expression cases, 21 SQL/XML constructors, one XMLTABLE query and 209 additional inputs. It checks the view attributes and their removal, including 42 invocations with a prepared statement. Another 21 controls stay open.

These results depend on the additional catalog and invocation inputs. A resolved call can refer to a declaration that is still open without a caller.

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

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceRoleNumbers` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `0e435db9e1eb64c7399d1e813f60d6b9c7ba8956d679a6473d117e014b466f16`. The warning-as-error build completed all 2,437 jobs. Both Lean test suites, 1,572 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 54,191 and 54,202 theorems each. The verifier matched 1,223 inputs and 1,218 compiled artifacts.

All 24 focused checks passed. All 597 distinct integration checks passed on the final binary. The identity replay distinguishes the login, session user and effective role, including the database owner’s implicit membership. The relation checks compare catalog changes. The routine checks cover EXPLAIN failure order and view metadata, including temporary object cleanup. The four new comparisons used the same test scripts and observations with the previous and current binaries. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 13,396 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Ten additional public checks passed across the four new comparisons.
