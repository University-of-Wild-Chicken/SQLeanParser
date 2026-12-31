# Grouped expressions on system columns

The static checker now decides **7,680 previously unsupported contexts**
on PostgreSQL 16.15. PostgreSQL accepts 2,814 and rejects 4,866.
The [inventory](population.json) counts 1,386 SQL texts. A context includes the
text, table metadata, installed signatures and effective search path.
The original and canonical spellings count once.

| Replay | Contexts | Valid | Invalid |
| --- | ---: | ---: | ---: |
| [Explicit grouping survey](visible-system-grouping.json) | 3,480 | 792 | 2,688 |
| [Aliases, binding identity and error order](visible-system-grouping-edges.json) | 780 | 200 | 580 |
| [Stock aggregates and partial primary keys](visible-system-grouping-aggregates.json) | 1,152 | 688 | 464 |
| [SQL and PL/pgSQL bodies](visible-system-grouping-bodies.json) | 2,268 | 1,134 | 1,134 |

The [earlier survey](../2026-12-29-system-applications/system-grouping.json)
deferred all 3,480 contexts in the first row. Its [replay](system-grouping.json)
agrees with PostgreSQL on all of them. The row already includes the
[18 controls](visible-system-application-expressions.json) from the earlier
expression tests. None of the four rows overlap each other or the first
five row call replays. Together the six replays cover 169,175 distinct
contexts on 86,090 texts, with 163,653 new decisions and 5,522 retained
decisions. These counts describe finite experiments with supplied catalogs.

## What makes two keys equal

Given an ordinary table `public.measurements(i integer)` and an installed
`public.sys_score(xid)` returning boolean, consider these queries with
`public` on the search path.

```sql
SELECT sys_score(m.xmin) AS v
FROM public.measurements AS m
GROUP BY public.sys_score(xmin);

SELECT sys_score(m.xmin) AS v
FROM public.measurements AS m
GROUP BY sys_score(m.xmax);
```

The first query is valid. Both spellings select the same declaration
and the same system attribute. The second gets `42803` because the
transaction IDs come from different attributes. Grouping by `m.xmin`
itself would also cover the first target. The [Lean judgment](../../../../SQLean/VisibleScalar/Grouping.lean)
retains the chosen routine, schema, input vector and attribute while
using [expression composition](../../../../SQLean/VisibleScalar/Composition.lean)
to type the projected value.

* `GROUP BY` checks input names before output names, including hidden
  system attributes. `ORDER BY` gives output labels priority. A label
  repeated for two different resolved calls can give `42702`. Integer
  positions reuse the target expression without adding another call.
* The checker resolves the targets and filter first, followed by
  `HAVING`, `ORDER BY` and the grouping keys. It checks ungrouped
  references after those clauses bind. A missing routine in `HAVING`
  can therefore take precedence over an out-of-range grouping position.
* When a whole expression matches a grouping key, its arguments
  need no separate keys. Otherwise every input outside an aggregate
  must be accounted for. The checker separately
  verifies aggregate arguments, ordering operators and collations.
  PostgreSQL can group `xid` and `cid` using hash equality even though
  their default ordering operators are absent.

## Evidence and limits

All four drivers compare both spellings with PostgreSQL and check both
CLI assurance levels. For the 792 accepted queries in the first row,
the driver inspects 1,584 stored views for the chosen routines, grouping
references and projected columns. The two-schema replay also probes
70 individual bindings. The [body checks](../../../../scripts/check_visible_system_grouping_bodies_cli.py)
compare nine wrappers around 252 queries. They distinguish SQL registration,
PL/pgSQL creation and first use, and inline blocks in rolled-back transactions.

The grouping judgment uses a single ordinary base relation without
column renamings. It requires a complete routine registry and primary key
metadata. **Six separate controls remain undecidable with the supplied
metadata.** A complete nondeferrable primary key allows a function of an
ungrouped column. A deferrable primary key on the same columns gives
`42803`. The snapshot lacks that distinction. These six controls are
excluded from the table.

The separate [grouping sets and DISTINCT survey](system-grouping-sets.json)
uses 1,680 other contexts, all [previously deferred](preceding-system-grouping-sets.json).
It now detects 580 missing routines in the target list before grouping.
Of the remaining 1,100 contexts, 620 involve grouping forms such as
`ROLLUP` and `GROUPING`, and 480 involve `DISTINCT` or `DISTINCT ON`.
PostgreSQL accepts 440 and rejects 660. This entire survey is outside
the four rows above. The
[empty-table catalog replay](supplied-statements.json) retains all
37,385 earlier decisions on accepted upstream statements.

## Reproduction

The [verification record](verification.json) identifies the executable,
source and report hashes. Use PostgreSQL 16.15 with psycopg and set
`PG_BIN` to the directory containing its server executables. Each of
the four comparison drivers accepts `--prior-binary` for a direct replay
of the predecessor.

```bash
lake -KwarningAsError=true build sqlean
reports=$(mktemp -d)
for name in grouping grouping_edges grouping_aggregates grouping_bodies application_expressions
do
  python3 "scripts/check_visible_system_${name}_cli.py" --local-bin "$PG_BIN" \
    --report-json "$reports/visible-system-${name//_/-}.json"
done
python3 scripts/check_visible_system_grouping_population.py --reports "$reports" \
  --report-json "$reports/population.json"
for name in grouping grouping_sets
do
  python3 "scripts/audit_visible_system_${name}.py" --local-bin "$PG_BIN" \
    --report-json "$reports/system-${name//_/-}.json"
done
```
