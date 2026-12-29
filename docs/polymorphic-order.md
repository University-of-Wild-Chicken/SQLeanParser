# ORDER BY and DISTINCT over polymorphic function results

The [function range](polymorphic-from.md) gives the query input fields,
while the [projection](polymorphic-projection.md) gives it output names.
A bare name in ORDER BY searches the output first. A qualified name or a
reference inside a predicate uses the input. For example, supply this
installed declaration to the parser.

```sql
CREATE FUNCTION f(a anyelement) RETURNS anyelement
LANGUAGE sql AS 'SELECT $1';
```

Use the following schema document.

```json
{"tables":[],"routineNamedCall":"SELECT k AS a FROM public.f(1) WITH ORDINALITY t(a,k) ORDER BY a DESC, t.a"}
```

The first key selects output column zero, a bigint. The second key
selects the integer input field. The query still returns one column.
Adding DISTINCT makes the second key illegal because the integer field
is absent from the projection. PostgreSQL reports `42P10`.

## Resolution

The [Lean contract](../SQLean/RoutineContract/RangeOrder.lean) checks
the sort list from left to right after resolving the targets and any
[WHERE condition](polymorphic-filters.md). A constant false filter
cannot suppress an invalid key. Binding errors take precedence over
invocation errors and the final width check.

* Integer ordinals count expanded targets starting at one. Zero,
  negative positions and positions beyond the visible result raise
  `42P10`. Other bare constants raise `42601`.
* Duplicate output labels can name the same transformed expression.
  The checker compares input positions after star expansion, including
  qualified and unqualified references. For a scalar, `a IS NULL` and
  `NULL IS NOT DISTINCT FROM a` share an identity. For a whole record
  the first test inspects its fields and the second tests the record
  itself. Conflicting label matches raise `42702`.
* Resolving one bare NULL target for sorting can change later label
  lookup. With `NULL AS x, NULL AS x`, sorting by `2,x` gives
  `42702` because only the second target has become text. Sorting by
  `1,2,x` resolves both before the name lookup.
* An unprojected expression can add a hidden target. It counts toward
  the 1,664-column limit and never becomes available as an ordinal.
  Repeated references to one input field add at most one hidden target.
  DISTINCT requires every key to be projected. All keys resolve before
  this check, so a later missing field can take precedence.
* `rangeOrder.keys` retains each written key's source, type, direction
  and effective null placement. Output references carry `targetIndex`.
  A binding failure carries `keyIndex`. Both use zero-based numbering.

Theorems cover star expansion length, ordinal stability, output label
priority, uniqueness of ordered bindings and exclusion of a successful
binding by the first failing key. The width proof considers every
possible number of additional targets for predicates with AND or OR.
When projection identity matters and cannot be determined, the checker
defers. [DISTINCT ON](polymorphic-distinct-on.md) uses the same keys.
The contract accepts USING < and USING >, including pg_catalog-qualified
operators. Other explicit operators, arbitrary expressions,
additional ranges and joins can still defer. [Pagination](polymorphic-pagination.md)
uses these same keys. The contract
assumes stock operators, compatible collations and the supplied
installed candidate. It does not predict row values or tie order.

## Native comparison

The [PostgreSQL 16.15 replay](../scripts/check_polymorphic_order_cli.py)
compares both assurance levels, original and canonical declarations,
SQLSTATEs, visible column names and types, and native result rows. Each
declaration and caller pair counts once. Parser `1da6a2eb` deferred all
1,880 pairs. Of the 105 functions, 100 come from upstream declarations.
The remaining five exercise anonymous RECORD. These measurements
require supplied calls and leave initial-catalog body counts unchanged.

| Function group | Functions | Accepted | Rejected |
| --- | ---: | ---: | ---: |
| SQL with declared results | 80 | 480 | 960 |
| PL/pgSQL | 18 | 104 | 212 |
| SQL returning anonymous RECORD | 7 | 40 | 84 |
| Total | 105 | 624 | 1,256 |

Of the 1,256 rejections, two occur during lookup, 12 during descriptor
binding, 97 in WHERE, 1,133 during ordering or duplicate elimination
and 12 during invocation. Additional checks exercise the ordering of
nullable array elements, width limits, earlier deferred callers and
[Lean examples](../Tests/RangeOrder.lean).
