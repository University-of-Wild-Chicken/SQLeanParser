# System columns in correlated EXISTS predicates

PostgreSQL 16.15 agrees with **3,168 new static decisions** and 24
previous decisions. A context pairs one SQL source with a supplied
catalog. The 1,596 distinct sources run with two search paths. The
public path exposes the application function `sys_score`. Under
`pg_catalog` alone the query must qualify it as `public.sys_score`.

| Replay | Contexts | New valid | New invalid | Retained |
| --- | ---: | ---: | ---: | ---: |
| [Outer references without an inner FROM](visible-system-correlated.json) | 408 | 138 | 246 | 24 |
| [Local and outer relations](visible-system-correlated-scopes.json) | 1,056 | 456 | 600 | 0 |
| [SQL and PL/pgSQL bodies](visible-system-correlated-bodies.json) | 1,728 | 594 | 1,134 | 0 |
| **Total** | **3,192** | **1,188** | **1,980** | **24** |

The 1,980 new rejections include 954 unresolved routines (`42883`),
492 missing columns (`42703`), 330 missing relations (`42P01`) and
204 ambiguous columns (`42702`). The 24 earlier decisions include
12 ambiguous and 12 missing columns. Source and printed SQL agree
in all 3,192 contexts.

## Which query owns the column?

The test table is `public.measurements(i integer, flag boolean, label text,
n smallint)`. The catalog includes the function
`public.sys_score(anyelement) RETURNS boolean`. Consider these queries
with that function visible.

```sql
SELECT EXISTS (
  SELECT 1 FROM public.measurements AS local_row
  WHERE sys_score(ctid)
) FROM public.measurements AS src;

SELECT EXISTS (
  SELECT 1 FROM (SELECT 1 AS i) AS src
  WHERE sys_score(ctid)
) FROM public.measurements AS src;
```

In the first query, `local_row` supplies `ctid` at depth zero. In the
second, the derived row has no physical system columns. The unqualified
name reaches the outer `src` at depth one. In this query, changing
`ctid` to `src.ctid` makes the local alias decisive. PostgreSQL reports
`42703` because that row has no such field and this catalog contains
no applicable function named `ctid`.

The [Lean lookup rules](../../../../SQLean/VisibleScalar/Correlated.lean)
prove that each successful lookup has one owner and that its depth is
within the available query levels. For calls inside `EXISTS`, the parser
records `relationAlias` and `correlationDepth` on a resolved or missing
routine. Depth zero means the argument is local. The native tests
inspect the relation index, attribute number, type and query depth in
stored views. They distinguish two aliases even when both refer to the
same physical table. A name error stops the trace before routine lookup.

## What the replay checks

- The queries use `tableoid`, `ctid`, `xmin`, `xmax`, `cmin` and `cmax`
  in scalar calls. The cases include nested `EXISTS` and `NOT EXISTS`,
  join predicates, target lists, filters and sort expressions. Each
  inner query selects an integer literal. Its optional source is a
  physical table or an independent literal subquery.
- The body replay puts 16 patterns per attribute in nine wrappers.
  It checks quoted SQL functions and procedures, SQL atomic blocks,
  SQL returns, PL/pgSQL returns and `PERFORM`, and anonymous blocks.
  It records SQL creation, PL/pgSQL installation and first use, and
  immediate `DO` execution separately.
- Every main context runs through the typed parser and both assurance
  levels on the original and canonical spellings. The
  [inventory](population.json) checks that the new inputs are disjoint
  from the [earlier inventory](../2026-12-29-join-lists/population.json).
  These counts describe supplied catalogs. They do not establish
  completeness for arbitrary subqueries or routine bodies.

Two sets of controls are outside the table. All 24 label and type
controls pass, including `42804` for nonboolean predicates. In 48
field-notation controls PostgreSQL accepts every input. The parser
accepts six physical columns and defers 42 ordinary fields and record
calls. For example, with a suitable visible function, PostgreSQL can
resolve `d.ctid` as `ctid(d)`. The checker leaves that binding open.
Additional regression tests cover aliases that share a column name
and duplicate output labels that can change a missing-column diagnostic.

## Broader diagnostic sample

The [supplemental audit](system-correlated.json) varies the argument,
callee, and both query scopes across 2,688 sources under two search
paths. The parser decides 4,810 of 5,376 contexts. PostgreSQL agrees
with 376 acceptances and 4,434 rejections. For 50 nonboolean predicates
the basic checker reports `predicate_type`, which the audit compares to
PostgreSQL's `42804`. The other rejections carry explicit SQLSTATEs.

Of the **566 unsupported contexts**, PostgreSQL accepts 86 and rejects
480. The rejections include 106 grouping errors (`42803`), 265 type
errors (`42804`) and 109 unresolved routines (`42883`). Calls to
`pg_catalog.count` account for 242 deferrals. The report groups the
remaining work by diagnostic, SQLSTATE and callee and includes example
queries and replay indices. This sample is excluded from the cumulative
inventory.

The [empty-catalog comparison](supplied-statements.json) checks the
same 37,385 accepted upstream statements before and after this change.
The [local verification record](verification.json) identifies the
binaries, source files, trust checks and post-cleanup replays. It also
records the SQL polymorphic regression for `SELECT coalesce($1,$2)`.

## Reproduction

Use the checkout's Lean toolchain and psycopg. Set `PG_BIN` to the
directory containing the PostgreSQL 16.15 server executables. Each
driver accepts `--prior-binary` for a direct check of the previous
parser when available.

```bash
lake -KwarningAsError=true build sqlean
reports=$(mktemp -d)
for name in correlated correlated_scopes correlated_bodies
do
  python3 "scripts/check_visible_system_${name}_cli.py" --local-bin "$PG_BIN" \
    --report-json "$reports/visible-system-${name//_/-}.json"
done
python3 scripts/check_visible_system_correlated_population.py --reports "$reports" \
  --binary .lake/build/bin/sqlean --report-json "$reports/population.json"
python3 scripts/audit_visible_system_correlated.py --local-bin "$PG_BIN" \
  --report-json "$reports/system-correlated.json"
```
