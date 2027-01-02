# Calling a SQL function with a row from an earlier FROM item

The [PostgreSQL regression](../../../../fixtures/statement_families/sources/postgres/src/test/regress/sql/rangefuncs.sql#L764)
calls a scalar helper and two table functions over a whole row. For
example, the following query can see the earlier table inside the
function argument even without an explicit LATERAL keyword.

```sql
SELECT x FROM int8_tbl, extractq2_2(int8_tbl) f(x);
```

The [body comparison](../2027-01-02-body-failures/README.md) checks
the wrapper definition. This replay supplies installed definitions
and checks the caller. The helper returns the bigint field `q2`.
One wrapper calls the helper with OFFSET 0 and the other omits the
offset. Each query returns a nullable bigint named `x`. A separate
non-executing EXPLAIN over each query returns a QUERY PLAN text column.

## Static evidence

The [certificate](../../../../SQLean/SuppliedLateralProjection.lean)
checks one direct projection and up to two wrappers. It checks every
installed body against the named public row type. Registry order does
not choose the callee. The checked names must be unique. Neither the
table's name nor the function's result alias can be a column of the
left input. The [Lean guards](../../../../Tests/SuppliedLateralProjection.lean)
exercise shadowing, incompatible wrappers and changes to the query.
The rule makes no prediction about the plan chosen for either wrapper.

The [prior](lateral-before.json) and [current](supplied-lateral-projection.json)
reports compare 51 statement and catalog pairs. The six original
statements gain decisions in three configurations each. Six further
cases change the field, the wrapper name or the LATERAL and alias
syntax. The 27 controls keep their earlier reports.

| Supplied routines and SQL | New valid decisions |
| --- | ---: |
| Only the definitions each original statement needs | 6 |
| All three installed definitions | 6 |
| The same definitions listed in reverse order | 6 |
| Generated variations | 6 |

A missing registry leaves lookup open. An explicitly empty registry
supports `42883`. The [shared non-SELECT replay](nonselect.json)
keeps its earlier results under both assumptions.

## Native comparison

The [driver](../../../../scripts/check_supplied_lateral_projection_cli.py)
checks output descriptors and compares multisets of projected values,
including duplicates and NULLs. It installs original and printed
definitions, then checks both spellings of the query. It checks the
type of the EXPLAIN result without comparing plan text. The replay
includes 112 PostgreSQL comparisons, 108 typed checks and 204 direct
assurance checks.

## Verification

All 91 integration checks passed, including the 16,940 installed-routine
cases and the 21,247-case static replay. After cleanup, all 19 repeat
checks passed. All 14 repeated JSON reports matched byte for byte.
The [verification record](verification.json) identifies both parser builds,
Lean trust inventory and check sources. The final scan found no Lean
intermediates.
