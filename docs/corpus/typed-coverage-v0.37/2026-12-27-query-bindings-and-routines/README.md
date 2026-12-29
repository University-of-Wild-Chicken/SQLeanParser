# PostgreSQL 16.15 query bindings and PL/pgSQL registration

The parser decides **31,979 of 37,385** accepted upstream statements
(85.5%) with an explicit empty table list. The [previous
parser](../2026-12-27-foreign-enum-and-privileges/README.md) deferred
2,307 of those decisions. The new contracts specify what must be true
of the catalog for 1,882 queries to have the reported output and for
425 routines to be installed.

## Static decisions with an empty table list

The [statement replay](supplied-statements.json) checks distinct SQL
strings independently with `--postgres-typed` and `{"tables":[]}`.
A positive answer can depend on the conditions in the report. The
checker does not carry over objects created by earlier statements.

| Result | Previous parser `e0700151` | Current parser `b9521ceb` | Change |
| --- | ---: | ---: | ---: |
| Valid, including conditional results | 9,789 | 12,096 | +2,307 |
| Invalid | 19,883 | 19,883 | 0 |
| Deferred | 7,713 | 5,406 | −2,307 |
| Decided | 29,672 | 31,979 | +2,307 |

Every change started as a deferral. The other 35,078 statements
retain their status, first diagnostic code, output columns and
collations. The [remaining deferrals](remaining-by-node.tsv) include
2,355 SELECTs, 335 CREATE TABLE statements and 248 function or
procedure definitions. Among SELECTs, the most common missing facts
are function signatures (836), type catalog entries (449) and cast
types (431).

## Required bindings and checked results

| First diagnostic | Previously deferred | Newly conditional | Still deferred |
| --- | ---: | ---: | ---: |
| [Table function descriptor](range-projection.json) | 1,199 | 977 | 222 |
| [Cast type](extension-projection.json) | 991 | 560 | 431 |
| [Function signature](function-projection.json) | 1,181 | 345 | 836 |
| [PL/pgSQL creation catalog](plpgsql-creation-actions.json) | 494 | 425 | 69 |

These four groups are disjoint. Each check compares the original
and canonical spellings. The linked reports contain the new judgments.
The range and registration reports also include their deferred cases.

* [Functions in FROM](../../../range-projection.md) contribute 888
  queries using three upstream declarations and 89 queries using
  seven extensions. Replaying against a supplied catalog constructed
  from PostgreSQL gives the same columns and collations.
* [Extension expressions](../../../extension-projection.md) account
  for 156 citext, 137 cube, 129 ltree, 77 seg and 61 hstore queries.
  The native comparison checks the selected function or operator
  even when two signatures have the same result type.
* [Scalar calls](../../../function-projection.md) account for 389
  output columns and 698 function or operator applications. The
  contracts record how the actual inputs convert to the selected
  parameter types.
* [PL/pgSQL registration](../../../plpgsql-creation-actions.md)
  covers the fresh insertion of 419 public functions, five public
  procedures and one temporary function. It requires a vacant name,
  sufficient privileges and a successful validator check. The
  separate compact first-use reports for these 425 routines give
  179 valid, 115 invalid and 131 deferred results.

## Fresh database and routine bodies

The fresh catalog decides all 37,385 statements, with 9,570 valid
and 27,815 invalid results. On the 2,307 changed inputs it accepts the
425 registrations. It rejects 1,322 queries for missing functions
(`42883`) and 560 for missing types (`42704`). For example, a conditional
query can describe a `test_regex` result under the specified binding
while the actual function is absent in a new database.

The SQL and PL/pgSQL source checks count occurrences, including repeated
definitions. In the PL/pgSQL replay, 436 occurrences of the 425
distinct statements gained conditional creation results. Every
first-use report was preserved.

| Initial body check | Occurrences | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: | ---: |
| SQL definitions | 434 | 163 | 181 | 90 |
| PL/pgSQL definitions and DO blocks | 585 | 311 | 226 | 48 |

See the [earlier body index](../2026-12-27-search-and-privileges/definition-replay.tsv)
for the first-use comparisons. Successful registration does not imply
that an invocation can resolve all objects used in a body.

## Generated grammar probes

The [production pair replay](production-pairs.json) covers 18,429
generated inputs across six modes. With empty table and raw variable
lists, the 6,204 accepted nonempty scripts give 952 valid, 3,624 invalid
and 1,628 deferred results. These inputs are separate from upstream SQL.

Generated witnesses exercised 3,283 source-reachable productions.
Accepted typed witnesses covered 3,200. Adding upstream SQL and
targeted controls brought the total to 3,273, with ten exclusions
tracked separately. This counts individual productions. Combinations
of constructs and embedded bodies can still expose gaps.

## Verification

The upstream replay used PostgreSQL 16.15 at commit
`f0595c3d839debdb140903621c1b44a4f4d86256`. Across 286 files it
compared 37,807 distinct statements. All 37,385 accepted inputs have
typed trees and canonical SQL accepted by PostgreSQL. The raw-tree
comparison found 34,147 equal native trees. The other 422 statements
comprise 393 grammar rejections and 29 typed rejections.

The [local verification record](verification.json) identifies the
executables, sources, fixture files and report hashes for this pass.
The warning-as-error build, both Lean suites, the compiled trust audit,
1,577 Python tests, 89 fixture and review checks and 108 integration
checks passed. The PL/pgSQL catalog test first found an older report at
its default path. Its rerun used the source report generated by this
parser and verified the matching hashes. An independent replay with
both executables reproduced the statement comparison byte for byte.

After cleanup, the executable hashes matched, the workspace contained
no Lean intermediates and all 252 initial smoke tests passed. The
retained parser also reproduced both spellings of 2,598 query and
routine examples, including the 2,307 new conditional decisions and
291 deferred controls. This records local verification only.
