# PostgreSQL 16.15 system types, ALTER TABLE and routine calls

This [checkpoint](checkpoint.json) follows the [cursor session replay](../2026-12-22-cursor-sessions/README.md). The checker decides **4,957 of 4,971 previously deferred cases** in four comparisons. The type-name replay also corrected 88 earlier decisions, SQLSTATEs or type modifiers. Those corrections are outside the totals.

## Paired comparisons

The [comparison](focused-comparison.json) counts one type reference, statement or invocation occurrence per test context, including the original and canonical spellings together. The same SQL can have different outcomes under different inputs. Routine checks assume successful installation. A rejection at binding, planning or first use can follow a valid declaration.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| System type names | 3,293 | 2,370 | 923 | 0 | 0 |
| ALTER with owner facts | 1,031 | 186 | 845 | 0 | 0 |
| SQL routine lookup | 188 | 144 | 30 | 0 | 14 |
| PL/pgSQL scan planning | 459 | 372 | 87 | 0 | 0 |
| Total | 4,971 | 3,072 | 1,885 | 0 | 14 |

* [System type names](../../../raw-type-requirements.md#system-types-and-array-modifiers) cover all 613 system names and array requests in the initial database, including 77 previously decided controls. Other contexts use qualified names, a closed catalog or namespace information. An explicit `pg_catalog` name can resolve even when the effective path is unknown.
* [Relation ownership](../../../relation-owner-lookup.md) supplies evidence for 205 generated ALTER statements and further controls. A successful lookup can prove a skip or describe a change without claiming the entire successor catalog. The 186 successes include 51 observed changes. A further 27 controls need more information.
* [SQL lookup](../../../polymorphic-search-path.md) covers 159 upstream caller occurrences and 29 supplemental VALUES callers across 84 distinct SQL declarations. The 174 decided occurrences comprise 172 distinct declaration and caller pairs. Fourteen upstream calls remain conditional.
* [PL/pgSQL scans](../../../plpgsql-scan-planning.md) cover eight upstream declarations with omitted arguments, unordered rows or only emptiness information. There are 355 exact row or error outcomes and 104 successes with undetermined values. Sixteen malformed inputs remain deferred outside the comparison.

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

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceCursorSessions` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `bd544973770f2228ba19a7ac61091d753cf43329a892c5ac2767dbddb91a2b2b`. The warning-as-error build completed all 2,327 jobs. Both Lean test suites, 1,569 Python tests and 89 fixture and review checks passed. The trust audit covered 52,073 theorems and matched 1,168 inputs and 1,163 compiled artifacts.

All 24 focused and 569 integration checks passed. The four new comparisons used the same test scripts and observations with the previous and current binaries. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 12,791 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Ten additional public checks passed across the four new comparisons.
