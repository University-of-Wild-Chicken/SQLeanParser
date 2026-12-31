# System columns in comma-separated FROM lists

PostgreSQL 16.15 agrees with **1,512 new decisions** across direct
queries, SQL routines, PL/pgSQL routines and anonymous blocks. The
checker also preserves 48 earlier decisions. Each context pairs a SQL
source with a supplied table and routine catalog. The 780 distinct SQL
sources run under two search paths, `public` and `pg_catalog`.

| Replay | Contexts | New valid | New invalid | Retained |
| --- | ---: | ---: | ---: | ---: |
| [Original survey](visible-system-join-lists.json) | 168 | 24 | 120 | 24 |
| [Mixed lists and explicit joins](visible-system-join-lists.json) | 96 | 18 | 54 | 24 |
| [SQL and PL/pgSQL bodies](visible-system-join-list-bodies.json) | 1,296 | 324 | 972 | 0 |
| **Total** | **1,560** | **366** | **1,146** | **48** |

The new rejections include 408 ambiguous column references (`42702`),
372 missing columns (`42703`) and 366 unresolved calls (`42883`).
The 48 controls retain 12 successes and 12 rejections each for
`42702`, `42883` and `42P01`.

## Which table supplies a system column?

In these queries, `measurements` is a physical table with an integer
column `i`. The supplied catalog includes the routine
`public.sys_score(anyelement) RETURNS boolean`.

```sql
SELECT sys_score(ctid) AS v
FROM public.measurements AS src, public.measurements AS ref;

SELECT sys_score(ctid) AS v
FROM public.measurements AS src CROSS JOIN public.measurements AS ref;
```

The first query has two possible sources for the unqualified `ctid`
and PostgreSQL reports `42702`. In the second, the joined row exposes
only ordinary columns, so PostgreSQL reports `42703`. In either case,
`src.ctid` identifies a physical column. Qualifying the argument still
leaves the routine lookup subject to the search path.

The [typed parser](../../../../SQLean/AdvancedParser.lean) uses
`JoinCondition.comma` to preserve the list boundary. The
[scope checker](../../../../SQLean/VisibleScalar/JoinPlan.lean) resolves
each `ON` clause inside the relevant join. In the next query, `src` is
outside the join. Only `src` exposes a system column to the target list,
so the call binds to `src.ctid` when the routine is visible.

```sql
SELECT sys_score(ctid) AS v
FROM public.measurements AS src,
     public.measurements AS ref JOIN public.measurements AS sample
       ON ref.i = sample.i;
```

The direct tests check six system columns, literal derived tables,
ordinary fields with the same spelling, projections, predicates, ordering,
and correlated `EXISTS` with a literal target and no local source. The
body tests cover 12 list and join patterns per column in nine wrappers.
They distinguish validation at SQL routine creation, PL/pgSQL first use
and execution of a `DO` block. The native checks compare both spellings
and inspect stored view bindings and result descriptors where applicable.

## Scope and evidence

The [earlier survey](../2026-12-29-system-joins/system-join-lists.json)
found 144 unsupported cases. The [repeat survey](system-join-lists.json)
now decides all 168 cases. It repeats the first row of the table above.
The [explicit join replay](system-joins.json) retains the 1,920 earlier
decisions. Its six supplementary comma cases appear in the first row
and count once. The `separateScopeControls` section inherited in the
[inventory](population.json) describes the historical controls.
The new `scopeControlIds` identify the six cases now resolved.

The previous printer changed the native SQLSTATE in 120 survey cases,
48 mixed cases and 972 body cases. The current printer preserves the
native SQLSTATE in all 1,560 contexts. The population checker verifies
disjointness from the preceding 186,735 contexts. These totals describe
the tested inputs and catalog assumptions. They do not establish
completeness for arbitrary joins, correlated queries or routine bodies.

## Impact on existing statements

| Corpus | Statements compared | New printed SQL | Additional native raw tree matches |
| --- | ---: | ---: | ---: |
| Upstream regression, module and contrib files | 37,385 accepted | 623 | 454 |
| Bootstrap | 753 | 44 | 40 |
| Isolation | 2,339 | 8 | 8 |
| Extensions | 3,121 | 7 | 0 |

Each row compares the same sources before and after this change.
These are regression checks and are excluded from the 1,512 new decisions.
Across the upstream files, 34,601 of 37,385 source and printed pairs now
have identical PostgreSQL raw trees. The remaining 2,784 pairs still
agree on acceptance and root statement kind.

The [empty-catalog replay](supplied-statements.json) preserves all 37,385
earlier outcomes. The [verification record](verification.json) identifies
the binaries, syntax changes, integration checks, trust audit and replays
after cleanup. The SQL family regression exercises
`SELECT coalesce($1,$2)` with seven same-type stock bindings and a supplied
JSONB pair in the source and canonical spellings. Among 90 SQL family
definitions, only `unnest2` in `arrays.sql` changed its printed text.
All calls and native outcomes are unchanged.

## Reproduction

Use the checkout's Lean toolchain and psycopg. Set `PG_BIN` to the
directory containing PostgreSQL 16.15 server executables. The first
two drivers also accept `--prior-binary` for a direct comparison with
the previous parser.

```bash
lake -KwarningAsError=true build sqlean
reports=$(mktemp -d)
for name in join_lists join_list_bodies
do
  python3 "scripts/check_visible_system_${name}_cli.py" --local-bin "$PG_BIN" \
    --report-json "$reports/visible-system-${name//_/-}.json"
done
python3 scripts/check_visible_system_join_list_population.py --reports "$reports" \
  --binary .lake/build/bin/sqlean --report-json "$reports/population.json"
python3 scripts/audit_visible_system_joins.py --local-bin "$PG_BIN" \
  --report-json "$reports/system-joins.json"
python3 scripts/audit_visible_system_join_lists.py --local-bin "$PG_BIN" \
  --report-json "$reports/system-join-lists.json"
```
