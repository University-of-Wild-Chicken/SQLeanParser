# PostgreSQL 16.15 calls, casts and routines

With an explicit empty table list, the parser decides **33,823 of
37,385** accepted upstream statements (90.5%). It resolves 1,027 of the
[previous parser's](../2026-12-27-extensions-and-definitions/README.md)
4,589 deferrals. The new reports identify the routine, type, relation
and dependency assumptions that each decision requires.

## Static decisions with an empty table list

The [statement comparison](supplied-statements.json) runs each distinct
SQL string with `--postgres-typed` and `{"tables":[]}`. Every statement
starts with the same input. An earlier CREATE in a source file has no
effect on a later statement. Both valid and invalid decisions can depend
on external catalog conditions.

| Result | Previous parser `8d5d98b9` | Current parser `2ca1b158` | Change |
| --- | ---: | ---: | ---: |
| Valid | 12,752 | 13,641 | +889 |
| Invalid | 20,044 | 20,182 | +138 |
| Deferred | 4,589 | 3,562 | −1,027 |
| Decided | 32,796 | 33,823 | +1,027 |

Every changed statement was previously deferred. The other 36,358 kept
their status, first diagnostic code, output columns and collations.
The [remaining cases](remaining-by-node.tsv) include 972 SELECTs, 335
table definitions, 146 other definitions (`DefineStmt`), 141 DROP statements and 112
routine definitions. The largest groups of deferred SELECTs still need
function signatures (343) or table function descriptors (222).

## Newly decided cases

Each row groups statements by their PostgreSQL node and previous first
diagnostic. The valid and invalid columns count new decisions only.
The SQL signature report also checks 56 earlier decisions.

| Node and diagnostic | Previously deferred | Valid | Invalid | Still deferred |
| --- | ---: | ---: | ---: | ---: |
| [SelectStmt, function_signature](call-actions.json) | 836 | 383 | 110 | 343 |
| [SelectStmt, cast_type](cast-actions.json) | 431 | 371 | 0 | 60 |
| [DropStmt, routine_drop.catalog](routine-drop-actions.json) | 83 | 83 | 0 | 0 |
| [CreateFunctionStmt, plpgsql.creation_catalog](plpgsql-signature-actions.json) | 69 | 46 | 23 | 0 |
| [CreateFunctionStmt, routine_signature](sql-signature-actions.json) | 11 | 6 | 5 | 0 |
| Total | 1,430 | 889 | 138 | 403 |

- [Function calls](../../../call-actions.md) record each binding and
  omitted default. A text input can be analyzed before an index exists.
  A string bound to `regclass` requires a visible relation at analysis
  time. A closed lookup refutes 110 such inputs.
- [Casts](../../../cast-actions.md) report the required type identities,
  operators and output collations. Each successful result was checked
  against a PostgreSQL installation with the stated bindings.
- [Routine removal](../../../routine-drop-actions.md) resolves the
  overloads and proves exactly which addresses disappear. The test
  checks the same command with and without the named routines.
- [PL/pgSQL registration](../../../plpgsql-signature-actions.md) checks
  the declaration with body validation enabled. It records 46 insertions
  and 23 refusals. The independent body reports are unchanged.
- [SQL validation](../../../sql-signature-actions.md) checks row layouts
  and UNION projections. Four calls lack a callee and one sequence name
  fails to resolve. The controls add the missing objects and repeat CREATE.

## Other catalog assumptions

The initial PostgreSQL catalog still yields 9,570 valid and 27,815
invalid results for the same 37,385 statements. Of the 1,027 changed
inputs, 23 succeed there and 1,004 fail. The most frequent initial
failures are `42883` (546), `42704` (390) and `42P01` (47). For example,
a function call whose output is determined under a supplied signature
can still fail in an initial database where the function is absent.

The body counts below cover definition occurrences, including repeated
definitions. Eleven SQL judgments changed. For PL/pgSQL the 69 changes
are confined to the nested registration reports. Registration alone
cannot establish that a later invocation will succeed.

| Body and environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| SQL, explicit empty table list | 288 | 115 | 31 |
| SQL, fresh catalog | 163 | 181 | 90 |
| PL/pgSQL, explicit empty table list | 219 | 162 | 204 |
| PL/pgSQL, fresh catalog | 311 | 226 | 48 |

## Generated grammar probes

The [production pair replay](production-pairs.json) contains 18,429
generated inputs across six modes. With explicit empty table and raw
variable lists, the 6,204 accepted nonempty scripts yield 1,000 valid,
3,624 invalid and 1,580 deferred results. The 48 new decisions concern
routine removal. These inputs are separate from the upstream statements.

Generated witnesses exercise 3,283 source-reachable productions. Accepted
typed witnesses cover 3,200. Combined with upstream SQL and targeted
controls, coverage reaches 3,273, with ten exclusions tracked separately.
This measures individual productions. Combinations of constructs and
embedded bodies require separate checks.

## Verification

The comparison uses PostgreSQL 16.15 at commit
`f0595c3d839debdb140903621c1b44a4f4d86256`. It covers 37,807 distinct
inputs across 286 files. All 37,385 accepted statements have typed
trees and canonical SQL that PostgreSQL accepts. The comparison found
34,147 equal native raw trees. Of the 422 rejected statements, 393
failed the grammar and 29 had typed rejections.

The [local verification record](verification.json) identifies the
executables, Lean inputs, fixtures and report hashes. The warning-as-error
build, both Lean suites, compiled trust audit, 1,577 Python tests,
89 fixture and review checks and 60 integration checks passed.
An independent replay of both executables reproduced the statement
comparison byte for byte. After cleanup, 252 typed probes and 1,083
source and canonical pairs passed against the retained executable.
