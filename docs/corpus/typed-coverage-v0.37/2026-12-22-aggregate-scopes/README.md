# PostgreSQL 16.15 grouping, table declarations and routine bodies

The checker decides **396 more statements** when the caller supplies
`{"tables":[]}`. Of the 17,917 previous deferrals, PostgreSQL accepted
302 and rejected 94 in the corresponding native checks.

## What the catalog supplies

Both replays use the same 37,385 distinct SQL slices accepted by the
PostgreSQL raw parser from 286 upstream files. Each statement starts
from the same snapshot. The initial database includes the inventories
installed by initdb. An empty list of tables leaves other inventories
unspecified. The rules below state which additional facts they need.

| Catalog | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Initial database](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Empty table list, previous parser](../2026-12-22-supplied-scopes/supplied-statements.json) | 5,781 | 13,687 | 17,917 |
| [Empty table list, current parser](supplied-statements.json) | 6,083 | 13,781 | 17,521 |

The [statement comparison](supplied-statements.json) lists all changed
inputs by source location and SQL hash. The other 36,989 retained their
status, diagnostic code, output columns and collations.

| Newly decided statement | Valid | Invalid |
| --- | ---: | ---: |
| SELECT | 296 | 4 |
| EXPLAIN | 5 | 0 |
| CREATE FUNCTION | 1 | 0 |
| ALTER TABLE | 0 | 55 |
| CREATE TABLE | 0 | 35 |

The [query checks](../../../../scripts/check_supplied_analysis_cli.py)
use PostgreSQL Parse and Describe without executing the upstream queries.
Of the 301 accepted queries, 264 refer to 94 built-in procedure OIDs.
The [lookup rules](../../../supplied-aggregate-analysis.md) require stock
signatures and casts with no competing visible overloads. The other
37 use grouping or aggregate projections. PostgreSQL returned `42803`
twice and `42809` twice. The controls include ambiguous output aliases
and a system column hiding a grouped key.

The [table checks](../../../../scripts/check_table_shape_failures_cli.py)
confirm 55 missing targets under a [closed inventory](../../../table-ddl-contract.md)
of base tables and key indexes. For CREATE TABLE, 19 declarations fail
field binding, nine have impossible partition bounds and seven have
incompatible storage declarations. The [declaration rules](../../../table-creation-prerequisites.md)
can exclude successful creation even if another error would appear first.
An occupied target can still permit a guarded skip.

## What remains with an empty table list

Five of the 104 reported reasons account for 7,342 of the remaining
17,521 deferrals. Each row counts the first reason the checker reports
for a statement. Resolving that reason can expose another requirement.

| Diagnostic | Previous | Current |
| --- | ---: | ---: |
| `ddl_shape` | 2,648 | 2,558 |
| `function_signature` | 1,588 | 1,346 |
| `table_function_descriptor` | 1,279 | 1,259 |
| `relation_alter.catalog` | 1,125 | 1,125 |
| `cast_type` | 1,060 | 1,054 |

## SQL and PL/pgSQL bodies

The [SQL syntax replay](../../../../scripts/check_sql_source_bodies.py)
produces 431 typed bodies from 434 declarations. The remaining three
produce declaration trees. With body validation enabled, PostgreSQL
rejects two malformed SQL strings with `42601` and a two-string
definition with `42P13`. The [PL/pgSQL syntax replay](../../../../scripts/check_plpgsql_source_bodies.py)
gives 583 ordinary typed bodies and two typed compiler rejections
for the 585 direct definitions and blocks.

The [body comparison](supplied-bodies.json) records each new body result.
The body populations overlap the statement replay. A declaration can
fail registration while its body requires further analysis.

| Body and environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 434 SQL declarations, initial database | 163 | 181 | 90 |
| 585 PL/pgSQL declarations and blocks, initial database | 311 | 226 | 48 |
| 434 SQL declarations, [empty table list](explicit-sql-replay.json) | 161 | 85 | 188 |
| 585 PL/pgSQL declarations and blocks, empty table list | 207 | 162 | 216 |

Under stock session conditions, the [SQL session plan](../../../sql-session-projection.md)
for `public.setter()` records `SET search_path = s` before the Boolean
return. Its separate installation contract is unchanged. This accounts
for the CREATE FUNCTION decision above. The [native comparison](../../../../scripts/check_sql_session_projection_cli.py)
covers this definition and 35 generated bodies in two sessions.

Four [PL/pgSQL bodies](../../../plpgsql-polymorphic-return.md) now have a
valid return for every successfully resolved and compiled argument frame.
The [native comparison](../../../../scripts/check_plpgsql_polymorphic_return_cli.py)
covers 178 typed results and two rejections before body entry. The
open questions about registration remain separate. The two additional
psql templates excluded from the table give one invalid and one deferred
judgment with an empty table list.

The [open index](open-obligations.tsv) tracks the 90 SQL and 48 PL/pgSQL
body occurrences that still need evidence in the initial database.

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
Of the 422 rejected upstream slices, 393 fail at the grammar stage.
The other 29 yield typed trees with matching rejection contracts.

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

Use the [preceding checkpoint](../2026-12-22-supplied-scopes/README.md)
binary as `$PRIOR`. The [comparison script](../../../../scripts/audit_supplied_statements.py)
checks the pinned SHA-256 of the accepted input set. The vendored report
is the output of `scripts/check_vendored_postgresql_cli.py`.

```sh
python3 scripts/audit_supplied_statements.py --baseline "$PRIOR" \
  --vendored-report .lake/postgresql-vendored-statements.json \
  --report-json .lake/supplied-statements.json
```

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `e70326e2151d89e75c6e922af81667f4b5a63ab3fa89f97db0072ffc559fd955`. The warning-as-error build completed all 2,511 jobs. Both Lean test suites, 1,575 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 55,132 and 55,143 theorems each. The verifier matched 1,260 inputs and 1,255 compiled artifacts.

The integration runner stopped after saving 375 of 618 results. The remaining 243 checks ran on the same binary, including all 17 interrupted checks. Across these two batches, 615 checks passed on their first completed attempt. Three tests had old expectations for supplied built-in signatures. Their updated checks compare PostgreSQL procedure OIDs and output types for [lo_create](../../../../scripts/check_initial_expressions_cli.py), [regexp_split_to_table](../../../../scripts/check_exact_builtins_cli.py) and [amvalidate](../../../../scripts/check_initial_call_contexts_cli.py). All three passed on the same binary, bringing the total to 618.

The first trust audit flagged an unregistered import in the table storage specification. The [trust guard](../../../../scripts/check_lean_trust.py) now checks the declaration rules separately. A [negative test](../../../../scripts/test_lean_trust.py) rejects imports of storage settings, the executable checker or the parser from those rules. The repeated trust audit, unit tests and fixture checks passed.

For each binary, replaying the SQL in source order and in hash order gave identical statuses, diagnostic codes, output columns and collations. The native checks cover all 396 changed statements. All 20 fresh report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 13,803 ignored Lean intermediates plus four files from the temporary static library build. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Twenty additional public checks passed for query scopes, built-in signatures, table declarations, SQL row returns and session settings, PL/pgSQL loop entry and polymorphic returns.
