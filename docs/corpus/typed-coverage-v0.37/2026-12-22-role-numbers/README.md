# PostgreSQL 16.15 numeric role defaults, table copies and routine calls

This [checkpoint](checkpoint.json) follows the [client encoding replay](../2026-12-22-client-encoding/README.md). The parser decides **3,026 of 3,026 previously deferred cases** in four comparisons. These counts apply to the selected contexts. Separate controls check that missing evidence still leads to a deferral.

## Paired comparisons

The [comparison](focused-comparison.json) counts each statement or invocation once per context. Original and canonical spellings count together. A single statement can appear with more than one catalog.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Numeric role defaults | 1,992 | 1,047 | 945 | 0 | 0 |
| CREATE TABLE LIKE | 171 | 109 | 62 | 0 | 0 |
| SQL calls with numeric ranges | 475 | 229 | 246 | 0 | 0 |
| PL/pgSQL session commands | 388 | 388 | 0 | 0 | 0 |
| Total | 3,026 | 1,773 | 1,253 | 0 | 0 |

* [Role defaults](../../../role-numeric-settings.md) cover all 64 visible numeric USERSET names on the pinned server. The replay checks 331 edits per role context and six database-owner commands. There were 1,041 catalog changes and six successful repetitions. None changed the active session.
* [Table copies](../../../table-copy-effects.md) cover 29 generated LIKE commands in three catalogs, four earlier physical controls with additional evidence, 48 option cases and 32 cases with two sources. The previous comparison had 16 deferrals with less information. Its original inputs remain unchanged. Seventeen separate controls still need better source evidence. Three successive clones and an unchanged skip test catalog reuse.
* [SQL range calls](../../../polymorphic-numeric-ranges.md) cover 19 upstream declarations. Five unchanged callers in `polymorphism.sql` use the installed `float8range` from `test_setup.sql`. PostgreSQL confirmed parameter types and output descriptors for all 229 successful calls. Sixteen guard cases stay outside the totals.
* [PL/pgSQL handlers](../../../plpgsql-session-failures.md) use 364 invocations of 15 original helpers and 24 of one supplementary helper. The first failure occurs in PREPARE for 292 calls and CREATE TEMP VIEW for 96. The exception arms catch 17 null command errors, 65 syntax errors and 306 analysis errors. All 388 invocations return successfully. Twenty-one controls stay deferred.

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

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceClientEncoding` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `51cb39eeebc4a446a38c4ba68a58ce9c201d9a619b33e9bd75fa503f184b46c7`. The warning-as-error build completed all 2,421 jobs. Both Lean test suites, 1,572 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 53,925 and 53,936 theorems each. The verifier matched 1,215 inputs and 1,210 compiled artifacts.

All 24 focused checks passed. All 593 distinct integration checks passed on the final binary. The role regression requires the exact work_mem action and the unobserved FROM CURRENT control still defers. The PL/pgSQL regression verifies the caught error, command and return value for two helpers and checks that the same inputs defer without the initial catalog premise. The four new comparisons used the same test scripts and observations with the previous and current binaries. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 13,308 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Ten additional public checks passed across the four new comparisons.
