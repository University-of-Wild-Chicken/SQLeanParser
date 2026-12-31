# Windows and aggregate filters on system columns

The checker now decides **5,198 previously unsupported contexts** on
PostgreSQL 16.15. A context pairs a SQL statement with its table and
routine catalog. PostgreSQL accepts 2,626 and rejects 2,572 with the same
first SQLSTATE as SQLean. All 58 previously decided missing-routine
errors in the [original survey](../2026-12-29-grouping-sets/system-windows.json)
retain their reports.

| Replay | Contexts | Newly valid | Newly rejected | Retained |
| --- | ---: | ---: | ---: | ---: |
| [Window functions and FILTER](visible-system-windows.json) | 1,920 | 484 | 1,378 | 58 |
| [SQL and PL/pgSQL bodies](visible-system-window-bodies.json) | 2,592 | 1,782 | 810 | 0 |
| [Placement, inheritance and frame bounds](visible-system-window-edges.json) | 744 | 360 | 384 | 0 |
| **Total** | **5,256** | **2,626** | **2,572** | **58** |

The [population checker](../../../../scripts/check_visible_system_window_population.py)
reconstructs 1,146 distinct SQL texts and all 5,256 combinations from the
test programs. It checks for overlap with seven preceding inventories.
The [combined replay](population.json) now contains 181,119 contexts
across 88,586 SQL texts. Of these, 174,959 became decidable and 6,160
retained a decision. The counts describe generated examples under the
specified catalogs. They do not measure the fraction of PostgreSQL
syntax or static semantics covered.

## How the checker reaches a decision

Suppose the visible application routine `sys_score(anyelement)` returns
boolean and the table has an integer column `i`. Consider this example.

```sql
SELECT count(*) FILTER (WHERE sys_score(m.ctid)) OVER w AS running
FROM public.measurements AS m
WINDOW w AS (ORDER BY m.i ROWS BETWEEN 1 PRECEDING AND CURRENT ROW)
```

The [analysis plan](../../../../SQLean/VisibleScalar/WindowPlan.lean)
separates function arguments and filters from the window declarations.
The [window judgment](../../../../SQLean/VisibleScalar/Window.lean)
binds the visible call on `ctid`, checks its boolean result, resolves
`w` and checks the order key and frame offset. The result is a non-null
`bigint`. Replacing `OVER w` with `OVER (w)` tries to copy a framed
window, which PostgreSQL rejects with `42P20`. If the order key names
a missing column, the column error `42703` comes first.

An ordinary aggregate consumes its input rows before grouping. In a
window aggregate the arguments and filter still need to be available
after grouping. Grouping by a primary key can establish that dependency
when the supplied metadata proves the key is nondeferrable.

For a `RANGE` frame with an offset, PostgreSQL needs one distinct
sort reference. For example, `ORDER BY i, m.i::integer` refers to one
integer column. Two repetitions of the same resolved aggregate can
also share a sort reference. The checker retains the routine and
column identities when comparing expressions. If it cannot establish
that two references differ, it can defer the decision. It checks
the start offset before the end offset, including whether a conversion
is available and whether a row reference occurs inside a call.

## Verification and scope

Each replay checks source and canonical SQL on PostgreSQL and at both
CLI assurance levels. The [independent survey](system-windows.json)
repeats the first row. The direct and boundary replays examine 1,688
stored view definitions. The direct replay also checks results on
empty and populated tables. The body replay applies nine wrappers to
288 queries with their catalogs. Six SQL forms cover quoted and atomic
bodies, procedures and return expressions. PL/pgSQL function and
procedure creation are checked separately from first use. The ninth
form executes an inline `DO` block. Database changes are rolled back.

Two additional sets of controls stay outside the totals.

- The boundary replay preserves 120 earlier window name and copy errors.
- The [stress checks](visible-system-window-controls.json) cover 549 typed
  queries. They add 498 decisions, retain 46 correct decisions and fix
  five earlier errors in which the checker reported a window copy error
  before a missing column. Four further cases with illegal frame bounds
  fail in PostgreSQL's grammar and in both public parser modes.

The [empty-catalog replay](supplied-statements.json) preserves all
37,385 earlier outcomes. The [verification record](verification.json)
identifies the local executables, source hashes, test results and
post-cleanup checks. The SQL polymorphic family regression exercises
`SELECT coalesce($1,$2)` for seven equal-type stock bindings and a
separately supplied JSONB call. Those checks make no claim about
every possible polymorphic binding.

The [self-join survey](system-joins.json) records 1,920 further contexts
with application calls on system columns in joined scopes. All remain
unsupported. PostgreSQL accepts 528 and rejects 1,392. Among 18 extra
scope controls, six comma joins produce `42702` in the source and
`42703` after canonicalization as a cross join. The other 12 receive
generic rejection codes. These discrepancies are recorded separately.

## Reproduction

Use the Lean toolchain in this checkout and psycopg. Set `PG_BIN` to the
directory containing the PostgreSQL 16.15 server executables. The four
comparison drivers also accept `--prior-binary` for a direct replay of
the preceding executable.

```bash
lake -KwarningAsError=true build sqlean
reports=$(mktemp -d)
for name in windows window_bodies window_edges window_controls
do
  python3 "scripts/check_visible_system_${name}_cli.py" --local-bin "$PG_BIN" \
    --report-json "$reports/visible-system-${name//_/-}.json"
done
python3 scripts/check_visible_system_window_population.py --reports "$reports" \
  --report-json "$reports/population.json"
for name in windows joins
do
  python3 "scripts/audit_visible_system_${name}.py" --local-bin "$PG_BIN" \
    --report-json "$reports/system-${name}.json"
done
```
