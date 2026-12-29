# PostgreSQL 16.15 static checks with supplied tables

The parser now decides **93 more upstream statements** under
`{"tables":[]}`. It derives output columns for 31 SELECT and 15 EXPLAIN
statements and rules out 47 CREATE TABLE declarations.

## Same SQL under two catalog assumptions

Both rows use the 37,385 distinct SQL slices accepted by PostgreSQL's raw
parser from 286 regression, module and contrib files. A database created
by initdb comes with system objects and known inventories. An explicit
empty list of tables leaves most other inventories unspecified. Each
statement sees the original snapshot.

| Snapshot | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Initial database](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Empty table list](supplied-statements.json) | 5,781 | 13,687 | 17,917 |

The [comparison](supplied-statements.json) lists every changed SQL hash,
source location, result and output descriptor. The preceding parser gave
5,735 valid, 13,640 invalid and 18,010 deferred judgments with the empty
table list. The other 37,292 statements retained their status, diagnostic
code, output columns and collations. The checker can reject a top-level
declaration even when its body still needs types or invocation values.

* The [query scope rules](../../../supplied-query-scopes.md) carry a
  supplied table descriptor through correlated subqueries and LATERAL.
  Anonymous record projections derive their fields from the originating
  row. The [native replay](../../../../scripts/check_supplied_scopes_cli.py)
  compares both SQL spellings and checks long aliases, including a collision
  after PostgreSQL clips two nested range names.
* The [table checks](../../../table-creation-prerequisites.md) identify
  19 heap setting errors, 17 column conflicts and 11 partition violations.
  The first native error can vary with the creation namespace. A guarded
  CREATE can skip the bad definition when its name is occupied. The
  [native controls](../../../../scripts/check_table_declaration_defects_cli.py)
  exercise both situations.

## SQL and PL/pgSQL

These counts concern individual bodies. The populations overlap the
statement replay above.

| Body and environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 434 SQL declarations, initial database | 163 | 181 | 90 |
| 585 PL/pgSQL declarations and blocks, initial database | 311 | 226 | 48 |
| 434 SQL declarations, [empty table list](explicit-sql-replay.json) | 160 | 85 | 189 |
| 585 PL/pgSQL declarations and blocks, empty table list | 203 | 162 | 220 |

The [open index](open-obligations.tsv) retains 90 polymorphic SQL bodies
and 48 PL/pgSQL occurrences in the initial catalog. The two additional
psql templates contribute one invalid and one conditional result with
an empty table list.

The [SQL row constructor comparison](../../../sql-row-constructor.md)
supplies row descriptors for 204 previously deferred cases. PostgreSQL
accepts 117 and rejects 87 with `42846`. This includes 24 applications of
three upstream declarations to different row descriptions. The original
domain over a composite in `makedcomp` remains open. The empty table list
leaves these descriptors unspecified.

The [FOREACH rule](../../../plpgsql-foreach-rejection.md) decides
[one more PL/pgSQL body](plpgsql-array-entry.json) in the empty-table
replay. PostgreSQL accepts the function at registration. Every array
argument reaching this loop fails before
the first iteration. The actual SQLSTATE depends on nullness, rank and
target shape. A separate test corrects two type-only inputs for which
the old checker accepted a slice exceeding PostgreSQL's rank limit.

## Grammar and generated inputs

The [statement family replay](postgresql-typed-families.json) has typed
examples for 124 of 125 families. PostgreSQL always rejects the remaining
family, `CREATE ASSERTION`. The [production replay](typed-production-incidence.json)
accounts for all 3,284 rules. Of these, 3,273 occur in accepted typed
examples, ten lead to native parser errors and one cannot be reached
from source text. That rule requires `WITH_LA` in a position where neither
`TIME` nor `ORDINALITY` can follow.

The [grammar audit](../../../production-pair-boundary.md) covers all
[20,985 reachable positional parent–child pairs](pair-boundary.json).
Of those, 1,361 appear only on rejected inputs in the generated suite.
All 37,385 accepted upstream slices give typed parses. Rendering preserves
PostgreSQL acceptance and the top-level node type throughout that set.
PostgreSQL produces identical raw trees for 34,147 of them.

The [remaining 3,238 renderings](rendering-differences.json) fall into
18 groups by the kinds of changes recorded by the
[classifier](../../../../scripts/postgresql_raw_tree_differences.py).
In 1,523 cases the only difference is an explicit ascending sort order.
For example, `SELECT 1 AS x ORDER BY x` renders as
`SELECT 1 AS "x" ORDER BY "x" ASC`. Another 454 differ only in the
representation of a comma list and a CROSS JOIN. Tree differences alone
cannot establish whether the two statements behave identically. General
equivalence for longer grammar paths and arbitrary nesting remains open.

The [separate generated-input replay](input-comparison.json) with an
empty table list retains 633 valid, 3,171 invalid and 2,400 deferred
judgments on 6,204 scripts. The 462 type names retain 103 valid, 10
invalid and 349 deferred judgments. The same inputs with an explicit
empty raw-mode variable list have the same outcomes.

## Reproduction

Use the [preceding checkpoint](../2026-12-22-pair-boundary/README.md)
binary as `$PRIOR`. The [comparison script](../../../../scripts/audit_supplied_statements.py)
checks the pinned SHA-256 of the accepted input set. The vendored report
is the output of `scripts/check_vendored_postgresql_cli.py`.

```sh
python3 scripts/audit_supplied_statements.py --baseline "$PRIOR" \
  --vendored-report .lake/postgresql-vendored-statements.json \
  --report-json .lake/supplied-statements.json
```

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `011803db0ea877f1469dfeab01e0f53b77ad15c839eb7adb8a45085a6f4e6031`. The warning-as-error build completed all 2,495 jobs. Both Lean test suites, 1,574 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 54,966 and 54,977 theorems each. The verifier matched 1,252 inputs and 1,247 compiled artifacts.

The first integration run passed 612 of 614 checks. Two tests still expected deferrals. The [set operation check](../../../../scripts/check_set_operations_cli.py) now requires the exact integer column x for LATERAL queries with UNION, INTERSECT and EXCEPT. The [table check](../../../../scripts/check_create_table_initial_cli.py) now requires nine declaration errors and keeps the other 28 deferrals. Both passed on the same binary, as did the related initial catalog SELECT check. All 614 checks now have passing results.

For each binary, replaying the SQL in source order and in hash order gave identical statuses, diagnostic codes, output columns and collations. The native checks cover all 93 changed statements. All 20 fresh report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 13,715 ignored Lean intermediates plus four files from the temporary static library build. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Ten more checks passed for supplied query scopes, table declarations, SQL row returns and PL/pgSQL loop entry.
