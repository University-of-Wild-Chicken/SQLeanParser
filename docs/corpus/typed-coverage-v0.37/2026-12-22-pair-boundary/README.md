# PostgreSQL 16.15 adjacent grammar rules and quantified operators

The parser now produces typed ASTs for **all 93 supplemental fragments**
and **all 774 SELECT statements** in the operator comparison. The
[preceding parser](prior-boundary.json) left 14 fragments and 108 statements
without typed trees. The [new replay](pair-boundary.json) uses the same
inputs, server, grammar and checkers. These two populations are separate.

| Population | Previously typed | Typed now | Newly typed |
| --- | ---: | ---: | ---: |
| PL/pgSQL expression fragments | 79 | 93 | 14 |
| SELECT statements in 258 grouping comparisons | 666 | 774 | 108 |

For example, PostgreSQL groups `1 + 2 * ANY (SELECT 3)` as
`1 + (2 * ANY (SELECT 3))`. The typed parser now uses the binding strength
of the operator immediately before the quantifier. The 258 comparisons
check the natural expression and both explicit groupings. PostgreSQL
selected the left grouping 168 times and the right grouping 90 times.
The typed AST selected the same side every time. Rendering reproduced
the native raw tree on all 774 inputs.

## Syntax coverage

All 125 outer statement families have typed examples. PostgreSQL accepted
typed witnesses for 3,273 of its 3,284 productions. Ten productions lead
to native rejection and one requires an unavailable source lookahead.

The [original probes](production-pairs.json) covered 20,892 of 24,266
candidate parent–child pairs, including the position of the child.
The [pair audit](../../../production-pair-boundary.md) excludes 3,258
candidates using PostgreSQL's resolved LR tables and 23 through the lexer.
The extra 93 examples complete the **20,985 remaining pairs** across the
six raw parser modes. All 93 passed PostgreSQL raw parsing. With an empty
table list and no PL/pgSQL variables, all 93 receive negative static
judgments. These are generated syntax examples.

[Rendering and reparsing the 93 fragments](supplemental-rendering.json)
preserved every typed AST and static result. PostgreSQL reproduced the
exact raw tree for 85 fragments. The same eight `NOT LIKE` and `NOT ILIKE`
expressions differed on the preceding parser. The renderer writes these
as a separate `NOT` around a positive comparison.

Across the original and supplemental probes, 19,624 pairs occur on inputs
accepted by PostgreSQL. The remaining 1,361 appear only on inputs rejected
by PostgreSQL in this replay. More examples may exercise some of them
successfully. Pair coverage leaves open longer paths, interactions between
clauses, literal values and unrestricted nesting.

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

The [input comparison](input-comparison.json) uses `{"tables":[]}` and repeats the checks with an empty `rawModeVariables` list. Both forms preserve all earlier decisions and their diagnostics. No earlier decision or deferral changed in either form. Every deferred case carries a structured contract. None of the additional caller descriptors, command values or object inventories are present in this comparison.

| PostgreSQL-accepted generated inputs | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 6,204 nonempty default-mode scripts | 633 | 3,171 | 2,400 |
| 462 type names | 103 | 10 | 349 |

## Replay

The upstream row counts statement-level decisions for 37,385 distinct SQL slices accepted by the PostgreSQL raw parser. A rejected CREATE can have an unresolved body. The populations overlap. Earlier statement decisions appear under `sinceSettingHooks` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `228b8c0d3cb13e8250d22610c00aa4d3470710ffa2cc8791a45f34ca4cee5afe`. The warning-as-error build completed all 2,485 jobs. Both Lean test suites, 1,574 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 54,868 and 54,879 theorems each. The verifier matched 1,247 inputs and 1,242 compiled artifacts.

All 24 focused checks passed. All 610 distinct integration checks passed on the final binary. The new checks cover the quantified-operator precedence change and positional grammar coverage. The previous and current parsers were checked with identical commands and matched inputs. All 20 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 13,660 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Ten additional public checks passed across the operator and grammar comparisons.
