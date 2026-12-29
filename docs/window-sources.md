# Window inputs and EXPLAIN lookup

A plan request must resolve its child query before PostgreSQL can
describe the plan. Consider this derived table.

```sql
EXPLAIN (COSTS OFF)
SELECT *
FROM (SELECT x, row_number() OVER (ORDER BY x) AS rn FROM window_input) w
WHERE rn < 3;
```

With a closed, empty table inventory, the inner query has no
`window_input` relation. PostgreSQL 16.15 reports `42P01`. Adding
`CREATE TABLE window_input(x int)` makes the query analyzable. Neither
outcome requires running the query or predicting a window frame's rows.

## Assumptions and evidence

The [Lean checker](../SQLean/SelectContract/WindowSources.lean) refines
a deferred query judgment with `{"tables":[]}`, optionally with an empty
`rawModeVariables` list. The table list does not close the routine,
schema or type namespaces. The conditional judgment explicitly requires
the stock PostgreSQL 16.15 namespace, no temporary objects, no user
overloads, and a stable search path. The report includes
`externalConditions`, the preceding diagnostic in `querySource.priorReason`
and either a lookup or the selected analysis rule.

* An ordered query-child or contextual input derivation supplies the
  failing lookup. For a missing relation the checker also requires an
  independent dependency witness on the same input. The scoped version
  accounts for visible WITH names. A CTE cannot be rejected merely
  because the underlying table list is empty.
* A missing callable must also fail the type inventory check. A
  single-argument call can name a conversion. The `Missing.excludes`
  theorem rules out a candidate in any visible inventory covered by the
  corresponding stock names. The joined window derivation checks both
  CTEs, the join and the preceding operands before resolving the call.
* Lateral errors use their own scoped rules. Positive judgments use a
  checked WITH query or table-function descriptor and the selected
  EXPLAIN output format. Planning, privilege checks, side effects,
  execution errors and data values remain outside this judgment.

A custom aggregate is a material assumption. For example,
`SELECT probe_agg(i) OVER (ORDER BY i) FROM generate_series(1, 3) i`
fails with `42883` on the stock path. Registering an integer aggregate
of that name changes the native result. This projection never takes
precedence over a richer supplied schema.

## Differential check

The [gate](../scripts/check_window_sources_cli.py) pins both spellings,
typed trees and prior reports. It sends PostgreSQL Parse and Describe
messages in a private cluster. It checks the first SQLSTATE, the object
name when identified, and the plan column descriptor for successful
requests. Additional controls introduce the missing table or aggregate
inside a transaction and verify that stock ranking queries retain their
existing judgments.

| Newly decided input | Valid | Invalid |
| --- | ---: | ---: |
| EXPLAIN with deferred window analysis | 0 | 40 |
| Other EXPLAIN queries | 4 | 45 |
| Window SELECTs with a missing user aggregate | 0 | 8 |
| Total | 4 | 93 |

There are 63 missing relations, 27 missing routines, two missing types
and one missing schema among the 93 errors. These counts cover all 89
previously deferred EXPLAIN statements in the upstream replay. Additional
EXPLAIN forms outside the replay can still require other contracts.

[Per-statement evidence](corpus/typed-coverage-v0.37/2026-12-27-window-and-catalog/window-sources.json)
