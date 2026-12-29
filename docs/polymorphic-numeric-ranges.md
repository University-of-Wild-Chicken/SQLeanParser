# SQL calls with numeric ranges in PostgreSQL 16.15

One SQL function in [polymorphism.sql](../fixtures/statement_families/sources/postgres/src/test/regress/sql/polymorphism.sql#L64)
is called twice in a SELECT. Each call fixes a different element type.

```sql
create function polyf(x anycompatiblerange, y anycompatible, z anycompatible) returns anycompatiblearray as $$
  select array[lower(x), upper(x), y, z]
$$ language sql;
```

To replay the caller on line 68, supply the CREATE statement above
along with this schema. The range declaration comes from
[test_setup.sql](../fixtures/statement_families/sources/postgres/src/test/regress/sql/test_setup.sql#L242).

```json
{
  "tables": [],
  "routineRegistry": {
    "searchPath": ["public"],
    "definitions": [
      "CREATE FUNCTION public.polyf(x anycompatiblerange, y anycompatible, z anycompatible) RETURNS anycompatiblearray AS $$ SELECT ARRAY[lower(x), upper(x), y, z] $$ LANGUAGE sql"
    ]
  },
  "routineRangeType": "create type float8range as range (subtype = float8, subtype_diff = float8mi);",
  "routineNamedCall": "select polyf(int4range(42, 49), 11, 2::smallint) as int, polyf(float8range(4.5, 7.8), 7.8, 11::real) as num;"
}
```

The first range has integer bounds. PostgreSQL promotes the smallint to
integer before entering the body. The second range fixes double precision,
so both the numeric literal and the real argument convert to double
precision. The two columns in `numericRangeCall.columns` are
`["int","integer[]"]` and `["num","double precision[]"]`.
Each target records its range, multirange, subtype and formal parameter
types in argument order. A [registry without the installed range](polymorphic-target-list.md)
gives a different result because it cannot resolve the nested constructor.

## Static contract

The [checker](../SQLean/RoutineContract/NumericRangeCalls.lean) checks
the CREATE TYPE transition, including the stock float8 btree operator
class, generated names, constructors and optional `float8mi` difference
function. The registry identifies the only user SQL function. The
implicit stock `pg_catalog` precedes `public`.

The caller is a plain SELECT of positional applications. Each application
has one range or multirange parameter, in any position. Its type comes
from the installed range or the stock `int4range`, `int8range` and
`numrange` families. Simple parameters require identical types.
Compatible scalar and array inputs must coerce to the subtype and
corresponding array type. A wider scalar cannot promote a narrower range.
The SQL body returns a scalar expression, including array construction,
endpoint reads, array indexing, range operations or addition of two
elements. `Family.closedAdd` proves that addition has the required result
for all four subtype choices.

`assign_iff` characterizes the argument check. `Decision.incompatible`
shows that a failed coercion in any target takes precedence over errors
during range construction. `Checked.position` and `Checked.argument`
connect each original target to its column and parameter conversions.
Repeated aliases do not merge positions.

The numeric reader bounds the absolute numerator at 100,000,000 and
the denominator at 1,000. The `separation` theorem gives a minimum gap
of 0.000001 between unequal rationals. At these magnitudes the gap
exceeds one binary64 rounding interval under the stock conversion
assumption. Unbounded endpoints use NULL. Finer precision, additional
user types, missing installation facts and multiple simultaneous
constructor errors can leave the invocation unresolved.

## Native replay

The [comparison](../scripts/check_polymorphic_numeric_ranges_cli.py)
uses 19 upstream SQL definitions. It includes the five original calls
on lines 52, 68, 78, 93 and 106 of `polymorphism.sql` plus 470 additional
calls. Each case was deferred on the previous parser with the supplied
range declaration. Both source and canonical definitions use the same
caller on PostgreSQL 16.15 and both assurance levels. For successful calls,
a separate observer with the same input signature returns the result of
`pg_typeof` on every parameter. The script checks these types and the
native result descriptors, and checks the SQLSTATE on rejected calls.

| Outcome | Original | Additional |
| --- | ---: | ---: |
| Accepted | 5 | 224 |
| Incompatible arguments, 42883 | 0 | 132 |
| Invalid flags, 42601 | 0 | 38 |
| Reversed bounds or NULL flags, 22000 | 0 | 76 |

Sixteen controls outside this population retain their deferrals. The
[Lean examples](../Tests/PolymorphicNumericRanges.lean) also check
argument order, numeric precision, error precedence and lookup scope.
A declaration without an invocation still needs type bindings.
