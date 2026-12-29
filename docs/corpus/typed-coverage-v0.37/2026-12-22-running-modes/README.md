# PostgreSQL 16.15 transaction modes, role identities and routine calls

This [checkpoint](checkpoint.json) follows the [time zone replay](../2026-12-22-time-zone-offsets/README.md). The parser decides **5,125 of 5,125 previously deferred cases** in four comparisons. These counts apply to the selected contexts. Separate controls check that missing evidence still leads to a deferral.

## Paired comparisons

The [comparison](focused-comparison.json) counts each statement or invocation once per context. Original and canonical spellings count together. A single statement can appear with more than one catalog.

| Comparison | Previously deferred | Newly accepted | Newly rejected | Reopened | Deferred now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Running transaction settings | 3,322 | 1,110 | 2,212 | 0 | 0 |
| Role DDL | 1,260 | 573 | 687 | 0 | 0 |
| Polymorphic aggregates | 111 | 74 | 37 | 0 | 0 |
| PL/pgSQL sequence cache | 432 | 159 | 273 | 0 | 0 |
| Total | 5,125 | 1,916 | 3,209 | 0 | 0 |

* [Running transaction settings](../../../running-transaction-modes.md) cover 302 commands under eleven supplied states. Five commands come from the generated grammar probes and six from upstream files. Replaying command prefixes checks the first prohibited mode in all 1,610 refusals with SQLSTATE `25001`. A separate ten-command test reuses the reported state across two same-named savepoints, rollback, release and chaining.
* [Role statements](../../../role-catalog-identities.md) use the identities from a foreign, ownership or relation alteration catalog. The 430 generated and 441 unchanged upstream statements run at bootstrap. The replay repeats 389 generated statements after installing their target roles. It observes 150 role changes. An additional 39 comparisons and 56 controls are counted separately.
* [SQL aggregate support functions](../../../polymorphic-aggregate-calls.md) cover 61 original aggregate definitions, 24 original SELECT queries and 26 calls to six polymorphic SQL functions in `polymorphism.sql`. All 111 declarative judgments were previously deferred. On the executable tier, the 24 direct queries previously reported a generic rejection. The checks now require matching output types, installed function identities and typed support bodies. Eighteen controls remain open.
* [PL/pgSQL cached sequence access](../../../plpgsql-sequence-cache.md) covers 432 invocations of the original `rngfunc_mat` from `rangefuncs.sql` line 237. The comparisons check returned rows, physical sequence position and remaining backend cache, including changes that survive a failed row transfer. Twenty controls remain open.

These cases require the indicated facts. With just an empty table list, the [659-statement settings replay](vendored-guc-contracts.json) still gives 387 valid, 14 invalid and 258 deferred. The [input comparison](input-comparison.json) also preserves the generated results under the same limited context.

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

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceTimeZoneOffsets` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `cf0047455af24326d3eb750a374f108237443e0ac6edf98386d23c41bde07a8a`. The warning-as-error build completed all 2,469 jobs. Both Lean test suites, 1,572 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 54,750 and 54,761 theorems each. The verifier matched 1,239 inputs and 1,234 compiled artifacts.

All 24 focused checks passed. All 605 distinct integration checks passed on the final binary. The new checks cover order-dependent transaction errors and state handoffs, role actions under three existing catalogs, SQL aggregate registration and invocation, and persistent sequence effects in a PL/pgSQL loop. The four new comparisons used the same test scripts and observations with the previous and current binaries. A separate local check generated 1,536 lists of three to twelve modes across 64 starting states. The parser matched PostgreSQL on 392 successes and 1,144 rejections, including the first failing position. This supplementary check is excluded from the coverage table. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 13,572 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Ten additional public checks passed across the four new comparisons.
