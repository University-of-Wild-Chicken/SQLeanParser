# Correlated calls, aggregate placement and field notation

The checker resolves **1,040 previously unsupported contexts**.
PostgreSQL 16.15 confirms 398 valid statements and 642 rejections.
Each context pairs a SQL source with its supplied catalog, including
the routine search path. The 5,856 contexts use 3,150 distinct sources.

| Replay | Contexts | New valid | New invalid | Retained |
| --- | ---: | ---: | ---: | ---: |
| [Correlated calls](visible-system-correlated-calls.json) | 5,376 | 86 | 480 | 4,810 |
| [Field notation](visible-system-correlated-notation.json) | 48 | 42 | 0 | 6 |
| [SQL and PL/pgSQL bodies](visible-system-correlated-call-bodies.json) | 432 | 270 | 162 | 0 |
| **Total** | **5,856** | **398** | **642** | **4,816** |

The new rejections include 187 grouping errors (`42803`), 328 type
errors (`42804`) and 127 unresolved routines (`42883`). Source and
canonical SQL give the same PostgreSQL outcomes throughout.

## Which query owns an aggregate?

Assume the table `public.measurements(i integer, flag boolean, label text,
n smallint)`. Both queries place `count` in an inner predicate and
refer to a column in the outer query.

```sql
SELECT EXISTS (SELECT 1 WHERE pg_catalog.count(src.ctid)) AS v
FROM public.measurements AS src;

SELECT src.flag AS v FROM public.measurements AS src
WHERE NOT EXISTS (SELECT 1 WHERE pg_catalog.count(src.ctid));
```

The argument belongs to `src`, so the outer query determines where
the aggregate is evaluated. In the first example, the outer target
allows an aggregate. The inner `WHERE` then rejects its `bigint` result
because a predicate must be boolean (`42804`). In the second example,
the outer `WHERE` forbids the aggregate itself (`42803`). A local
argument in the inner `WHERE` also produces `42803`.

The [Lean lookup rules](../../../../SQLean/VisibleScalar/Correlated.lean)
prove uniqueness and a depth bound for a successful lookup. They also
prove that the scope and clause used for the aggregate check come from
the namespace at the reported depth. Tests cover an intermediate query
in nested `EXISTS`, as well as the innermost and outermost queries.

## Which value reaches the routine?

With `public.sys_score(anyelement)` and `public.ctid(anyelement)`
visible and both returning boolean, these queries use different input
types for the same written argument.

```sql
SELECT EXISTS (
  SELECT 1 FROM (SELECT 1 AS ctid) AS d WHERE sys_score(d.ctid)
) AS v FROM public.measurements AS src;

SELECT EXISTS (
  SELECT 1 FROM (SELECT 1 AS i) AS d WHERE sys_score(d.ctid)
) AS v FROM public.measurements AS src;
```

The first `d.ctid` denotes an ordinary integer field. The second
selects a function named `ctid` on the entire anonymous record, then
passes its boolean result to `sys_score`. A real field takes precedence.
Even when the row contains a column called `d`, field notation can
pass the whole row. Rewriting the expression as `ctid(d)` can instead
select the column named `d`. Bare column names are searched at every
visible level before the checker considers a whole-row alias.

The [argument rules](../../../../SQLean/VisibleScalar/DerivedArgument.lean)
select supported stock and application declarations by argument type
and search path. The public report identifies the relation alias,
correlation depth, argument kind, input and result types, and stock
routine OID when applicable. The tests inspect PostgreSQL's stored
views for the actual bindings. Five additional cases check collation
propagation. Thirty explicit function calls and eight precedence
checks provide separate native controls.

## Counting and verification

- The [previous survey](../2026-12-29-correlated-system/system-correlated.json)
  deferred 566 calls. The [repeat survey](system-correlated.json)
  decides all 5,376. Of the 4,810 retained outcomes, 54 errors gain
  binding evidence. Those 54 remain in the retained count.
- The field replay includes all 48 controls from the previous scope test.
  Six physical columns retain their earlier decisions. The 42 new cases
  use ordinary fields and functions on records.
- The body replay uses 48 query and catalog combinations in nine forms.
  It checks quoted SQL functions and procedures, SQL atomic bodies,
  SQL returns, PL/pgSQL functions and procedures, and anonymous blocks.
  The report separates SQL creation, PL/pgSQL installation and first
  execution, and immediate `DO` execution.
- The [inventory](population.json) checks identities against the
  [earlier inventory](../2026-12-29-correlated-system/population.json).
  The [empty-catalog comparison](supplied-statements.json) checks all
  37,385 native-accepted upstream statements. The
  [verification record](verification.json) identifies the local binaries,
  test drivers, trust checks and replays after cleanup. It also records
  the regression for `SELECT coalesce($1,$2)` with seven equal-type
  substitutions and a separately supplied JSONB call.

## Supplemental probes and limits

The following probes are outside the inventory. Their counts can
overlap the main replay.

- The [aggregate probe](system-aggregate-levels.json) covers 4,708
  contexts, including outer targets, filters, sort keys and join
  conditions. It also varies literal field types, including `NULL`
  and decimal values. PostgreSQL confirms 3,710 new decisions and
  998 earlier outcomes.
- The [field probe](system-field-notation.json) decides 1,260 of
  1,536 contexts. PostgreSQL confirms 322 acceptances and 938
  rejections. Eleven duplicate-column rejections have a generic
  column-binding diagnostic. The report groups all 276 deferred
  cases by SQLSTATE and records their replay indices.

| Deferred field references | PostgreSQL accepts | PostgreSQL rejects |
| --- | ---: | ---: |
| Duplicate labels inside `EXISTS` queries | 0 | 168 (`42702`) |
| Duplicate labels in direct projections | 0 | 13 (`42702`) |
| Ordinary fields in direct projections | 81 | 12 (`42883`) |
| `count` of a computed field in a direct projection | 2 | 0 |

Duplicate labels can also affect diagnostics for an apparently
unrelated field. When a field is missing, PostgreSQL may find an
ambiguous name while searching other relations for a hint. A
successful computed field can avoid that search. The checker keeps
duplicate output labels outside this rule.

These checks cover the listed search paths, relations and routines.
They leave other overload sets, query shapes and routine bodies open.

## Reproduction

Use the checkout's Lean toolchain, psycopg and PostgreSQL 16.15.
Set `PG_BIN` to the directory containing the server executables.
The three main drivers and the aggregate probe also accept
`--prior-binary` for a direct replay with the earlier executable.

```bash
lake -KwarningAsError=true build sqlean
reports=$(mktemp -d)
for name in correlated_calls correlated_notation correlated_call_bodies
do
  python3 "scripts/check_visible_system_${name}_cli.py" --local-bin "$PG_BIN" \
    --report-json "$reports/visible-system-${name//_/-}.json"
done
python3 scripts/check_visible_system_correlated_call_population.py --reports "$reports" \
  --binary .lake/build/bin/sqlean --report-json "$reports/population.json"
for name in correlated aggregate_levels field_notation
do
  python3 "scripts/audit_visible_system_${name}.py" --local-bin "$PG_BIN" \
    --report-json "$reports/system-${name//_/-}.json"
done
```
