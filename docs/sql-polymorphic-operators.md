# Polymorphic SQL bodies with stock operators

The result type of an operator can depend on the caller. Consider the
following strict SQL function.

```sql
CREATE FUNCTION sum3(anyelement, anyelement, anyelement)
RETURNS anyelement AS 'SELECT $1+$2+$3' LANGUAGE sql STRICT;
```

With `{"tables":[]}`, the contract tier reports `valid` and the executable
tier reports `checked` for the body. Both include the same
`polymorphicOperators` object.

```json
{
  "scope": "stock-operator-bindings",
  "inputs": ["anyelement", "anyelement", "anyelement"],
  "outputs": ["anyelement"],
  "operation": ["sum", ["input", 1], ["input", 2], ["input", 3]],
  "elementTypes": ["int2", "int4", "int8", "numeric", "float4", "float8"],
  "compatible": false,
  "procedure": false,
  "setReturning": false,
  "strict": true
}
```

This decision applies **only within the reported profile**. The nested
`invocationAssurance` preserves the unresolved caller's previous judgment.
For example, text cannot instantiate this sum. Even an admitted call can
fail during execution. PostgreSQL 16.15 raises `22003` on
`sum3(32767::int2, 1::int2, (-1)::int2)`. The first addition overflows
before the third argument could bring the sum back into range.

## Interpreting the proof

The [Lean certificate](../SQLean/RoutineContract/SQLPolymorphicOperators.lean)
checks the typed, quoted SELECT against its polymorphic obligation.
Positions start at one and refer to the packed inputs. The active family
is `anycompatible` and its relatives when `compatible` is true. Otherwise
the operation uses the traditional `anyelement` family.

The profile presupposes an installed routine, successful argument
resolution, coercion, variadic packing, SQL handler type checks, stock
types and operators, compatible collations and normalized range bounds.
Each actual substitution must respect the declaration, including linked
range and multirange types. A missing type from the list makes no claim
about whether PostgreSQL can handle it by other means.

| Checked operation | Admitted element types for the pinned definitions |
| --- | --- |
| Two or three operands added | int2, int4, int8, numeric, float4, float8 |
| Sums involving a range or multirange | int4, int8, numeric |
| One offset or a two-element array of offsets by int4 literals | int4, int8, numeric, float8, date |
| MIN with an optional LEAST or GREATEST bound | int2, int4, int8, numeric, float4, float8, text, date |
| Binary LEAST, GREATEST and distinctness tests | The MIN profile plus bool |
| Procedure returning an input and an assigned int4 literal | int2, int4, int8, numeric, float4, float8, text |

The checker filters nine stock types by the actual operator signature
and by range availability. For example, a date plus an int4 is a date,
but adding two dates has no stock overload. An int2 plus an int4 yields
int4 and thus falls outside a profile that preserves the element type.

* `admitted_iff` and `Certificate.requirement` connect the list to the
  operator's substitution predicate. `Certificate.typed` proves the
  specialization, the single output row on successful evaluation and
  agreement of its column types with the caller's result descriptor.
* `Certificate.entry` separates strict function bypass from body entry.
  For already converted integer cells, `integer_failure` and
  `Certificate.signed` check every addition or assignment at the resolved
  signed width. Other scalar implementations are parameters to the typing
  proof. It does not bound floating-point, numeric or date execution.
* `aggregate_scan` and `minimum_scan` account for array rank and lower
  bounds. A one-index scan of a matrix contributes NULLs. For example,
  `myleast(VARIADIC ARRAY[[1,2],[3,4]])` returns NULL, while
  `myleast(VARIADIC '[-2:0]={3,2,1}'::int[])` returns 1.
  Under the stated comparison laws, `Comparison.minimum` proves that
  a non-NULL result belongs to the input and no input is smaller.
  It permits collating ties.

## Replay against PostgreSQL 16.15

The [differential check](../scripts/check_sql_polymorphic_operators_cli.py)
lists 22 declaration occurrences in `OPERATORS` by zero-based index.
There are 21 distinct strings. The gate checks both SQL spellings,
both assurance tiers, the original initial database reports and the
unresolved caller. For each spelling it compares 149 native results with
expected type OIDs and cell values, and checks 12 errors by SQLSTATE.
It also checks 26 boundaries. Six exercise names in queries that use
`generate_subscripts`. PostgreSQL clips identifiers at a character
boundary within 63 bytes. A generator alias or column can then shadow a
parameter inside an aggregate query and cause `42803`. The
[scope check](../SQLean/RoutineContract/GuardedOutput.lean) requires
the input names, table alias and column name to fit before comparing
them. The tests cover four collisions, including a multibyte character
at the boundary, and two successful calls using 63-byte names.
[Lean tests](../Tests/SQLPolymorphicOperators.lean)
exercise strict entry and intermediate overflow at different widths.

```sh
python3 scripts/check_sql_polymorphic_operators_cli.py --local-bin /path/to/postgresql-16.15/bin
```

Use `--baseline --binary /path/to/prior` to verify the earlier unsupported
results. In the [434-definition replay](sql-declaration-exclusions.md),
these 22 operator checks contribute to the 90 polymorphic body decisions.
A [separate rule](sql-polymorphic-frames.md) covers 16 bodies with
array edits, text conversion or indexed records. All 90 caller
obligations remain separate.
