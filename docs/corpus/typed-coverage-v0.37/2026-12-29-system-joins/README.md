# System columns in joined scopes

The checker decides **5,616 previously unsupported contexts** across
1,236 distinct SQL sources. A context pairs a source with its supplied
table and routine catalog. PostgreSQL 16.15 accepts 2,814 and rejects
2,802 with the same first SQLSTATE as the checker.

| Replay | Contexts | Valid | Invalid |
| --- | ---: | ---: | ---: |
| [Direct joins](visible-system-joins.json) | 1,920 | 528 | 1,392 |
| [SQL and PL/pgSQL bodies](visible-system-join-bodies.json) | 2,592 | 1,350 | 1,242 |
| [Nested scopes, aliases and error order](visible-system-join-edges.json) | 720 | 552 | 168 |
| [Physical fields and scalar results](visible-system-join-fields.json) | 384 | 384 | 0 |
| **Total** | **5,616** | **2,814** | **2,802** |

The [independent replay](system-joins.json) revisits the 1,920 contexts
from the [earlier survey](../2026-12-29-system-windows/system-joins.json).
It repeats the first row of the table. The [inventory](population.json)
checks that the four rows are disjoint and that none of these contexts
appeared in the preceding eight replays.

## Which table supplies the column?

Suppose the two tables below have an integer key `i`, and the search path
makes `sys_score(anyelement) RETURNS boolean` visible.

```sql
SELECT a.ctid AS x, b.ctid AS y, sys_score(b.ctid) AS v
FROM public.measurements AS a
LEFT JOIN archive.measurements AS b USING (i)
```

Both physical fields have type `tid`. The right side can be absent, so
`y` is nullable. The [field checker](../../../../SQLean/VisibleScalar/JoinFields.lean)
keeps the input table, native type, output position and nullability for
each system column. Tests read all six physical attributes, including
`cmin` and `cmax` of type `cid`. They check stored view definitions
and returned rows, including unmatched rows on each side of an outer join.

The [join plan](../../../../SQLean/VisibleScalar/JoinPlan.lean) resolves
each `ON` condition against its two inputs before that join can make
either input nullable. For example, this outer predicate binds `ctid`
to `c`. Its left input is already a joined row, which exposes only
ordinary columns to unqualified lookup.

```sql
SELECT sys_score(b.ctid) AS v
FROM public.measurements AS a
JOIN archive.measurements AS b ON a.i = b.i
JOIN public.measurements AS c ON sys_score(ctid)
```

In the first `ON`, the same unqualified argument would be ambiguous
(`42702`). In the final target list, it would be missing (`42703`).
A join alias hides the child aliases. A `USING` alias exposes the merged
keys and leaves both child aliases visible.

The [judgment](../../../../SQLean/VisibleScalar/Join.lean) checks nested
predicates before projections, then checks `WHERE` and sorting. It
records the relation alias and the selected routine at each call.
A failed column lookup precedes routine lookup. The 2,802 rejections
comprise 1,578 missing overloads (`42883`), 588 missing columns
(`42703`), 306 missing relation references (`42P01`), 282 ambiguous
columns (`42702`) and 48 predicate type errors (`42804`).

## Scope and verification

The checks use ordinary tables with complete metadata and a supplied
registry and search path. The direct and boundary tests compare 2,928
stored views across original and canonical SQL. The body replay uses
nine wrappers for 288 query and catalog combinations. It checks SQL
creation, PL/pgSQL creation and first use, and inline block execution
separately. Each replay checks both CLI assurance levels.

Eighteen scope controls stay outside the totals. Twelve now report
PostgreSQL's specific error for an out-of-scope relation or missing
`USING` key. Six remain unsupported. With an unqualified system column,
the comma list gives `42702`, but the printer emits a `CROSS JOIN`
that gives `42703`. The current tree loses the distinction between those
two input forms.

The [separate list survey](system-join-lists.json) includes those six
controls and 162 other contexts. It finds 24 groups where the same
typed tree in the same catalog corresponds to different native outcomes.
Of 168 contexts, 24 receive matching decisions and 144 remain unsupported.
All 120 source and canonical SQLSTATE differences are in the latter set.
In 24 cases the source succeeds and canonical SQL fails. In six cases an
ambiguous source becomes a valid query after printing.

The [empty-catalog replay](supplied-statements.json) preserves all
37,385 prior outcomes. The [verification record](verification.json)
identifies the local builds, inputs, comparison results and cleanup
checks. The separate SQL family regression exercises
`SELECT coalesce($1,$2)` on seven same-type stock bindings and a
supplied JSONB pair, in the source and canonical spellings.

## Reproduction

Use the checkout's Lean toolchain and psycopg. Set `PG_BIN` to the
directory containing PostgreSQL 16.15 server executables. The four
comparison drivers accept `--prior-binary` to replay the previous parser.

```bash
lake -KwarningAsError=true build sqlean
reports=$(mktemp -d)
for name in joins join_bodies join_edges join_fields
do
  python3 "scripts/check_visible_system_${name}_cli.py" --local-bin "$PG_BIN" \
    --report-json "$reports/visible-system-${name//_/-}.json"
done
python3 scripts/check_visible_system_join_population.py --reports "$reports" \
  --report-json "$reports/population.json"
python3 scripts/audit_visible_system_joins.py --local-bin "$PG_BIN" \
  --report-json "$reports/system-joins.json"
python3 scripts/audit_visible_system_join_lists.py --local-bin "$PG_BIN" \
  --report-json "$reports/system-join-lists.json"
```
