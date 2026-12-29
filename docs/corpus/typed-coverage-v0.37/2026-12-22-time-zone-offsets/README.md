# PostgreSQL 16.15 time zones, sequences and routine calls

This [checkpoint](checkpoint.json) follows the [session identity replay](../2026-12-22-membership-identities/README.md). The parser decides **2,321 of 2,321 previously deferred cases** in four comparisons. These counts apply to the selected contexts. Separate controls check that missing evidence still leads to a deferral.

## Paired comparisons

The [comparison](focused-comparison.json) counts each statement or invocation once per context. Original and canonical spellings count together. A single statement can appear with more than one catalog.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Decimal time zone offsets | 1,160 | 1,062 | 98 | 0 | 0 |
| CREATE and ALTER SEQUENCE | 427 | 203 | 224 | 0 | 0 |
| SQL functions in views | 321 | 213 | 108 | 0 | 0 |
| PL/pgSQL prepared parameters | 413 | 413 | 0 | 0 | 0 |
| Total | 2,321 | 1,891 | 430 | 0 | 0 |

* [Decimal time zone offsets](../../../time-zone-offsets.md) cover 582 compact settings, 212 commands with session images and 61 saved edits under six role projections. Five of the compact commands occur in the [659-statement upstream replay](vendored-guc-contracts.json). With just an empty table list the result is 387 valid, 14 invalid and 258 deferred, preserving all 396 earlier decisions.
* [Sequence lookups](../../../sequence-lookup.md) cover 288 cases from 42 generated commands, 87 additional cases and 52 original commands from `sequence.sql`. The last group passes each successful catalog to the following statement. PostgreSQL confirms 129 state changes and 60 skips. Nineteen separate controls stay deferred.
* [Polymorphic views](../../../polymorphic-view-calls.md) include the original `dfview` and 320 probes using 23 upstream SQL definitions. Direct view checks and declaration-based checks count together. PostgreSQL confirms 496 output fields and 284 stored calls across the 213 created views. Fourteen controls remain open.
* [PL/pgSQL prepared parameters](../../../plpgsql-prepared-parameters.md) cover 413 invocations across 11 helpers. All return normally. Of those, 239 prepare and release the statement without executing it. The remaining calls catch 40 parameter gaps and 134 missing-argument failures. For 82 of the latter the standalone EXPLAIN also rejects the unbound parameters. Twenty-three controls stay open.

These results depend on the additional catalog and invocation inputs. A resolved call can refer to a declaration that is still open without a caller.

## Syntax coverage

All 125 outer statement families have typed examples. Of 3,284 PostgreSQL
grammar rules, 3,273 have a PostgreSQL-accepted typed example, ten lead
to parser errors and one requires a lookahead token the lexer cannot
produce in that position. The [incidence check](../../../../scripts/check_typed_production_incidence_cli.py)
accounts for individual rules. It leaves open which combinations are possible.

The [production-pair replay](production-pairs.json) observed 20,892 of
24,266 candidate parent–child combinations across six parser modes.
Some of the 3,374 unseen combinations may be unreachable. All 16,453
generated inputs that PostgreSQL accepted produced typed parses.

In the [upstream replay](checkpoint.json), all 37,385 accepted SQL slices
produced typed parses. Rendering preserved PostgreSQL's root statement
kind and SQLSTATE for all of them. Exact native raw trees matched for
34,147. The other 3,238 include changes in sort directions made explicit
by rendering, routine body text and join representation. These checks
leave general parser equivalence open.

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

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceMembershipIdentities` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `383521c8cda68e730dfb048ba490ec9a96bc9c616ab2c78d603f64a57617d07b`. The warning-as-error build completed all 2,453 jobs. Both Lean test suites, 1,572 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 54,499 and 54,510 theorems each. The verifier matched 1,231 inputs and 1,226 compiled artifacts.

All 24 focused checks passed. All 601 distinct integration checks passed on the final binary. The first run had one failure. The utility test expected the old initial-catalog profile for two saved time zone resets. After the test was updated to require the role contract, the utility check and four related checks passed on the same executable. The comparisons still require the original PostgreSQL results and unchanged catalog for both resets. The offset checks distinguish session displays from stored role values. The sequence comparison reuses the resulting catalog for the next command. The routine checks cover view attributes and argument positions, inferred parameter types, caught errors and prepared statement cleanup. The four new comparisons used the same test scripts and observations with the previous and current binaries. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 13,484 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Ten additional public checks passed across the four new comparisons.
