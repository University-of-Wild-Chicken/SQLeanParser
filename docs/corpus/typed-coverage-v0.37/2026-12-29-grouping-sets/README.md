# Grouping sets and DISTINCT with visible routines

PostgreSQL 16.15 and the public parser agree on **6,108 newly decided
contexts**. PostgreSQL accepts 3,190 and rejects 2,918. Each context
pairs a SQL source with its supplied table and routine catalog. The
[previous grouping survey](../2026-12-29-system-grouping/system-grouping-sets.json)
left 1,100 cases unsupported. All 1,100 now have decisions. The other
580 cases still identify the same missing routines, with unchanged
reports.

| Replay | Contexts | Newly valid | Newly rejected | Retained |
| --- | ---: | ---: | ---: | ---: |
| [Grouping sets and DISTINCT](visible-system-grouping-sets.json) | 1,680 | 440 | 660 | 580 |
| [SQL and PL/pgSQL bodies](visible-system-grouping-sets-bodies.json) | 2,592 | 1,782 | 810 | 0 |
| [Primary key metadata](visible-system-grouping-keys.json) | 2,016 | 768 | 1,248 | 0 |
| [DISTINCT target positions](visible-system-distinct.json) | 400 | 200 | 200 | 0 |
| **Total** | **6,688** | **3,190** | **2,918** | **580** |

The new rejections match PostgreSQL on the first SQLSTATE. They include
1,690 grouping errors (`42803`), 724 invalid references or sort orders
(`42P10`), 484 failed routine lookups (`42883`) and 20 ambiguous names
(`42702`). The [independent grouping survey](system-grouping-sets.json)
checks the first row a second time.

The [population checker](../../../../scripts/check_visible_system_grouping_sets_population.py)
regenerates the contexts from the test programs and verifies that they
are disjoint from the preceding six replays. Ten of the 1,360 SQL texts
also occurred earlier under different catalogs. The [combined inventory](population.json)
now contains 175,863 contexts across 87,440 SQL texts. Of these, 169,761
became decidable and 6,102 retained earlier decisions. These counts
describe the generated examples. They give no percentage for the full
PostgreSQL language.

## Which expressions qualify

For an ordinary table `public.measurements` and an application routine
`sys_score` that accepts `xid`, consider the following query.

```sql
SELECT sys_score(m.xmin), grouping(sys_score(m.xmin)) AS mask
FROM public.measurements AS m
GROUP BY ROLLUP (sys_score(m.xmin))
```

The [grouping checker](../../../../SQLean/VisibleScalar/Grouping.lean)
compares resolved expressions, including the chosen routine and input
attribute. The projected grouping key can be null on the subtotal row.
The mask has non-null type `int4`. When `ROLLUP(m.i)` omits a non-null
input column, the checker also makes `m.i + 1` nullable. It keeps
`coalesce(m.i, 0)` and `m.i IS NULL` non-null.

Replacing the key inside `ROLLUP`
with `m.xmin` alone makes the mask invalid. Grouping by the input column
permits the first projection but does not put the call itself in the
list of grouping expressions.

An optional boolean `primaryKeyDeferrable` on a table with a declared
`primaryKey` records the constraint's deferrability. For example, given a
non-null column `i`, the following table fields allow a reference to
`sys_score(m.xmin)` when every grouping set includes `m.i`.

```json
{"primaryKey": ["i"], "primaryKeyDeferrable": false}
```

Setting the flag to `true` removes that dependency, even if the constraint
is initially immediate. Omitting it leaves six earlier controls
unsupported because both PostgreSQL outcomes are possible. The
[key checker](../../../../SQLean/VisibleScalar/KeyMetadata.lean) proves
when a complete nondeferrable key is available. It uses bare columns
common to every alternative after resolving aliases, qualified names
and positions. A dependency cannot substitute for an exact `GROUPING`
argument.

For `DISTINCT ON`, target positions matter. With two identical expressions
at positions 1 and 2, `DISTINCT ON (1)` with `ORDER BY 2` gives `42P10`.
With `DISTINCT ON (1, 2)` the same ordering is legal. The sort may finish
before listing every distinct key. It may introduce an unrelated key only
after all distinct keys have appeared.

## Evidence and remaining scope

Each replay checks source and canonical SQL on PostgreSQL and both CLI
assurance levels. The first row includes 880 stored view checks and 1,760
result checks on empty and populated tables. The last row includes 400
stored view checks of target positions and sort references. The key replay
checks 1,536 stored view dependencies on actual primary key constraints
and repeats 2,016 spellings with initially deferred constraints. The body
replay checks nine wrappers around 288 query and catalog combinations,
separating SQL registration, PL/pgSQL creation and first use, and inline
execution in rolled-back transactions.

The totals exclude 13 controls for mask placement, the 31-argument limit
and output nullability, seven subtotal and first-error controls,
192 retained key errors, 96 alternate key spellings,
12 malformed metadata checks and the six missing-flag controls. The
[empty catalog replay](supplied-statements.json) preserves the decisions
for all 37,385 accepted upstream statements.

The [window and FILTER survey](system-windows.json) covers 96 other SQL
texts in 20 routine catalogs. The checker reports 58 missing routines and
leaves 1,862 cases open. PostgreSQL accepts 484 of those and rejects 1,378.
This survey is separate from the inventory above.

## Reproduction

The [verification record](verification.json) identifies the local binaries,
sources and results. Use PostgreSQL 16.15 with psycopg and set `PG_BIN`
to the directory containing the server executables. Each comparison driver
also accepts `--prior-binary` to replay the frozen predecessor directly.

```bash
lake -KwarningAsError=true build sqlean
reports=$(mktemp -d)
for name in grouping_sets grouping_sets_bodies grouping_keys distinct
do
  python3 "scripts/check_visible_system_${name}_cli.py" --local-bin "$PG_BIN" \
    --report-json "$reports/visible-system-${name//_/-}.json"
done
python3 scripts/check_visible_system_grouping_sets_population.py --reports "$reports" \
  --report-json "$reports/population.json"
for name in grouping_sets windows
do
  python3 "scripts/audit_visible_system_${name}.py" --local-bin "$PG_BIN" \
    --report-json "$reports/system-${name//_/-}.json"
done
```
