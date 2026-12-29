# PostgreSQL 16.15 deferred compilation, call resolution and DROP authority

This [checkpoint](checkpoint.json) follows the [cursor and DDL replay](../2026-12-21-portals/README.md). It keeps the same [definition index](definition-replay.tsv) population. Counts refer to occurrences or command and environment pairs. Each spelling is checked separately and the pair counts once. The comparisons overlap.

## Compiler failures in the initial catalog

The [PL/pgSQL compiler comparison](../../../plpgsql-delayed-compilation.md) resolves eight of 56 previously deferred bodies. Each CREATE fails with validation enabled. For the same SQL with validation disabled, PostgreSQL stores the definition and rejects the block on first compilation. The proof checks the stored AS literal and the resolved header at both stages. Five routines lack a local type, one lacks a %ROWTYPE relation, one has an unresolved %TYPE anchor and one uses an unbound cursor.

These are compiler failures. They do not establish that a body instruction ran. The [separate catalog comparison](plpgsql-catalog-bodies.json) still tests all 56 earlier locations with supplied dependencies. The [open index](open-obligations.tsv) retains 41 named PL/pgSQL definitions and seven inline blocks, along with 90 polymorphic SQL bodies. No earlier decision became conditional.

| Body population and context | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 434 SQL declarations, initial catalog | 163 | 181 | 90 |
| 585 direct PL/pgSQL declarations and blocks, initial catalog | 311 | 226 | 48 |
| 434 SQL declarations, [empty table list](../2026-12-19-settings/explicit-sql-replay.json) | 160 | 83 | 191 |
| 585 direct PL/pgSQL declarations and blocks, empty table list | 203 | 157 | 225 |

Two additional psql templates give one rejection and one conditional result in the explicit replay.

## Supplied calls and return descriptors

The [named and mixed call comparison](../../../polymorphic-nulls.md#named-and-mixed-calls) supplies 452 calls across 90 SQL declarations and 142 calls across 18 PL/pgSQL declarations. All 594 previously deferred. There are 586 distinct declaration and call pairs. With a sole installed candidate, 275 calls succeed, 173 fail lookup, 110 have duplicate names or late positional arguments, 34 fail polymorphic type resolution, one lacks an array type and one exceeds the argument limit. Competing overloads remain outside this rule.

The [row result comparison](../../../plpgsql-row-results.md) checks six upstream routines with 148 descriptors each. PostgreSQL accepts 103 conversions and rejects 785. Of those 888 cases, the previous checker deferred 226, accepted 12 incorrectly, gave a generic refusal for 142 and correctly decided the other 508. The [sequence loop comparison](../../../plpgsql-row-results.md#integer-loops-using-nextval) decides 196 previously deferred calls from the sequence state. There are 109 successes, 67 null bounds and 20 exhausted sequences. The rule assumes a visible sequence with CACHE 1 and no competing activity.

## DROP authority

The [DROP comparison](../../../object-drop-prerequisites.md) checks 1,800 previously deferred cases across role and object inventories. There are 333 successful guarded misses, 1,323 rejections including 377 permission failures, and 144 remaining obligations. A separate comparison of explicit signatures resolves 66 of 72 cases. These name and ownership checks cannot certify deletion effects without dependency information. A writable active transaction also excludes eight concurrent index drops. Four were previously deferred and four now give the precise SQLSTATE.

## Generated inputs with an empty table list

The [input comparison](input-comparison.json) uses `{"tables":[]}` and repeats the checks with an empty `rawModeVariables` list. It reproduces all earlier decisions and diagnostics. Every deferred case carries a structured contract. None of the added call, ownership or transaction inputs are present in this comparison.

| PostgreSQL-accepted generated inputs | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 6,204 nonempty default-mode scripts | 566 | 3,171 | 2,467 |
| 462 type names | 103 | 10 | 349 |

## Replay

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sincePortals` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `1bc6ca22c0af9a54fad13ab01713e7379582b7e69df2b5260d3502e379254c7a`. The warning-as-error build, both Lean test suites, 1,566 Python tests and 89 fixture and review checks passed. The trust audit covered 46,867 theorems and matched 1,037 inputs and 1,032 compiled artifacts.

All 496 integration checks passed in the complete run. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 11,350 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
