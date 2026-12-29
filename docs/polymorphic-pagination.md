# LIMIT, OFFSET and FETCH over polymorphic function results

An installed SQL or PL/pgSQL function can appear in one FROM item
with a [projection](polymorphic-projection.md), [WHERE](polymorphic-filters.md),
[ORDER BY](polymorphic-order.md) and [DISTINCT ON](polymorphic-distinct-on.md).
For example, consider this installed declaration.

```sql
CREATE FUNCTION f(x anyelement) RETURNS anyelement
LANGUAGE plpgsql AS 'BEGIN RETURN x+1; END';
```

This schema document supplies the caller.

```json
{"tables":[],"routineNamedCall":"SELECT DISTINCT ON (a) a FROM public.f(2147483647) t(a) ORDER BY a FETCH FIRST 0 ROWS WITH TIES"}
```

The count is zero, so the executor requests no rows. This non-immutable
PL/pgSQL function has no planning-time evaluation. Both assurance
levels report `routineBodySkipped` and an empty plan in `rangePagination`.
Changing the count to one exposes the body's integer overflow (`22003`).
Replacing the fetch clause with `OFFSET 1` also exposes it, since
discarding a row requires reading it.

## Binding and demand

* Caller targets, WHERE and sort keys resolve first. The checker then
  binds OFFSET before LIMIT, even when LIMIT appears first. Output
  aliases are invisible to both bounds. Input names resolve in the
  function range. A Boolean fails bigint assignment (`42804`) and an
  integer column fails the same-level variable check (`42P10`).
* LIMIT ALL, LIMIT NULL and FETCH FIRST NULL ROWS ONLY leave the count
  unrestricted. OFFSET NULL starts at zero. A bare NULL with WITH TIES
  fails at binding (`2201W`). The 1,664-target check follows binding,
  including hidden sort targets.
* Bounded numeric literals use exact integer arithmetic. Assignment to
  bigint rounds halves away from zero and rejects overflow (`22003`).
  The executor then checks for negative OFFSET (`2201X`) and negative
  count (`2201W`) in that order.
* A zero count establishes an empty result. Pruning the function also
  requires ruling out planning-time evaluation. The checker admits
  non-immutable PL/pgSQL bodies, volatile SQL set or anonymous record
  results, and strict SQL set-returning functions. For possible
  inlining or immutable evaluation, a competing body error can leave
  the result unsupported. A `scan` plan describes demand from the
  bounds alone. WHERE and strict NULL inputs can still prevent entry.

The [Lean contract](../SQLean/RoutineContract/RangePagination.lean)
proves the nearest-integer bound, agreement on the failing clause,
phase and SQLSTATE, and a characterization of accepted bounds and
safe pruning. For an already ordered input, the row model proves
that pruning selects no rows for any supplied tie relation. Actual
row values and tie ordering are external. General expressions,
parameterized counts, joins and locking clauses can still defer.

## PostgreSQL 16.15 comparison

The [native gate](../scripts/check_polymorphic_pagination_cli.py)
checks both assurance levels and original and canonical declarations.
Each declaration and caller pair counts once. The previous local
checkpoint deferred all 1,866 pairs. The population uses 100 upstream
functions plus five additional SQL record functions. These installed
function calls are separate from initial-catalog statement coverage.

| Function group | Functions | Accepted | Rejected |
| --- | ---: | ---: | ---: |
| SQL with declared results | 80 | 480 | 960 |
| PL/pgSQL | 18 | 106 | 214 |
| SQL with anonymous RECORD | 7 | 48 | 58 |
| Total | 105 | 634 | 1,232 |

Of the rejections, 305 occur before pagination, 608 during bound
binding, 97 at bigint conversion, 206 at the sign checks and 16 in
the invoked function. Additional controls exercise numeric rounding,
width precedence, nullable keys, ties, planner behavior and deliberate
deferrals. See the [Lean examples](../Tests/RangePagination.lean).
