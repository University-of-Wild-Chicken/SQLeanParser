# PostgreSQL 16.15 setting checks, default privileges and routine bodies

This [checkpoint](checkpoint.json) follows the [transaction mode replay](../2026-12-22-running-modes/README.md). With an explicit empty table list, the parser decides **52 of 712 previously deferred cases** across four fixed populations. It preserves all prior decisions. This comparison measures static validity on the indicated inputs.

## Paired comparisons

The [comparison](focused-comparison.json) counts one judgment per input in each population. Original and canonical spellings count together. Additional catalog and invocation tests are excluded from these totals.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| 659 upstream settings | 258 | 8 | 2 | 0 | 248 |
| 45 generated default privilege statements | 38 | 36 | 0 | 0 | 2 |
| 434 SQL declarations | 191 | 0 | 2 | 0 | 189 |
| 585 PL/pgSQL bodies | 225 | 0 | 4 | 0 | 221 |
| Total | 712 | 44 | 8 | 0 | 660 |

* The [settings replay](vendored-guc-contracts.json) now has 395 valid, 16 invalid and 248 conditional statements. Eight of the ten newly decided commands set a supported keyword list, access method, tablespace or locale. The other two supply an empty method name or an index method. The [native comparison](../../../setting-hooks.md) checks 96 commands and distinguishes an incomplete snapshot from a stock assumption.
* For [default privileges](../../../default-privilege-actions.md), 36 statements describe a global change for the current role. Two need a schema lookup. The independent PostgreSQL comparison checks 153 cases under different role, schema and prior privilege inventories. It observes 81 changes to the stored privileges.
* [SQL declarations](../../../sql-declaration-exclusions.md) with conflicting bodies or WINDOW on a procedure fail with 42P13. Positions 95 and 150 in the [explicit replay](explicit-sql-replay.json) change. All other judgments are unchanged.
* Four upstream [trigger bodies](../../../plpgsql-trigger-fallthrough.md) reach the end without RETURN on every entry. The 2F005 judgment applies when the trigger fires. Across 13 definitions and both spellings, 442 actual firings failed as predicted and all 26 skipped firings succeeded.

## Syntax coverage

All 125 outer statement families have typed examples. Of 3,284 PostgreSQL
grammar rules, 3,273 have a PostgreSQL-accepted typed example, ten lead
to parser errors and one requires a lookahead token the lexer cannot
produce in that position. The [incidence check](../../../../scripts/check_typed_production_incidence_cli.py)
accounts for individual rules. It leaves open which combinations are possible.

The [production-pair replay](production-pairs.json) observed 20,892 of
24,266 candidate parent–child combinations across six parser modes.
This covers 86.1% of the candidate pairs. Some of the 3,374 unseen combinations may be unreachable. Of the observed pairs, 19,531 occur on inputs PostgreSQL accepted. All 16,453
generated inputs that PostgreSQL accepted produced typed parses.

In the [upstream replay](checkpoint.json), all 37,385 accepted SQL slices
produced typed parses. Rendering preserved PostgreSQL's root statement
kind and SQLSTATE for all of them. Exact native raw trees matched for
34,147. The other 3,238 include changes in sort directions made explicit
by rendering, routine body text and join representation. These checks
leave general parser equivalence open.

Of 422 slices rejected by PostgreSQL, 393 failed at the grammar stage. The remaining 29 produced typed trees and matching rejection contracts.

## Body coverage

The [open index](open-obligations.tsv) retains 90 SQL declarations that need polymorphic argument bindings and 48 PL/pgSQL occurrences. Of the latter, 41 named declarations fail before the body can be checked and seven inline blocks fail before execution. The [supplied-catalog comparison](plpgsql-catalog-bodies.json) retains the original 56 PL/pgSQL programs, including eight whose delayed compilation failures were resolved in the [compiler replay](../2026-12-21-compilation/README.md).

| Body population and context | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 434 SQL declarations, initial catalog | 163 | 181 | 90 |
| 585 direct PL/pgSQL declarations and blocks, initial catalog | 311 | 226 | 48 |
| 434 SQL declarations, [empty table list](explicit-sql-replay.json) | 160 | 85 | 189 |
| 585 direct PL/pgSQL declarations and blocks, empty table list | 203 | 161 | 221 |

Two additional psql templates give one rejection and one conditional result in the explicit replay.

## Generated inputs with an empty table list

The [input comparison](input-comparison.json) uses `{"tables":[]}` and repeats the checks with an empty `rawModeVariables` list. Both forms preserve all earlier decisions and their diagnostics. The same 36 default privilege statements become valid in each form. Every deferred case carries a structured contract. None of the additional caller descriptors, command values or object inventories are present in this comparison.

| PostgreSQL-accepted generated inputs | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 6,204 nonempty default-mode scripts | 633 | 3,171 | 2,400 |
| 462 type names | 103 | 10 | 349 |

## Replay

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceRunningModes` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `8b43ec85b709f48561a407d29114f94f519b683e5c072c1cc577bf954f4ce7a7`. The warning-as-error build completed all 2,483 jobs. Both Lean test suites, 1,572 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 54,868 and 54,879 theorems each. The verifier matched 1,246 inputs and 1,241 compiled artifacts.

All 24 focused checks passed. All 609 distinct integration checks passed on the final binary. The first run passed 608. One registration test still expected a deferral for a duplicate LANGUAGE clause. It passed on rerun after the test required the matching PostgreSQL 42601 rejection. The new checks cover stock setting actions, default privilege changes, conflicting SQL declarations and trigger execution without a return. The four new comparisons used the same test scripts and observations with the previous and current binaries. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 13,649 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Ten additional public checks passed across the four new comparisons.
