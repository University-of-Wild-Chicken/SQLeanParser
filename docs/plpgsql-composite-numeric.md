# Exact decimal fields in PL/pgSQL composite calls

The [composite invocation contract](plpgsql-composite-inputs.md) accepts
finite NUMERIC fields alongside smallint, integer, bigint, Boolean and text
attributes. It uses the named row of an installed function and evaluated
arguments. The caller supplies attributes in descriptor order. Registration,
evaluation of the argument expressions and [ordered aggregate execution](plpgsql-aggregate-numeric.md)
are separate checks.

For example, the upstream `avg_finalfn` in `aggregates.sql` returns int4.
The following invocation returns -4. The function divides -7 by 2 as NUMERIC
and the return cast rounds -3.5 away from zero. If both fields are integers,
the integer division operator truncates the quotient to -3.

```json
{
  "tables": [],
  "plpgsqlCompositeTypes": [{
    "schema": "public",
    "name": "avg_state",
    "exposeUnqualified": true,
    "columns": [
      {"name": "count", "type": "smallint"},
      {"name": "total", "type": "numeric(4,2)"}
    ]
  }],
  "routineInvocationArguments": [[2, -7]],
  "routineInvocationNulls": [false]
}
```

## What the checker establishes

The [Lean rules](../SQLean/PLpgSQL/CompositeNumeric.lean) share the typed
body projection, descriptor lookup, positional decoding and argument
null checks with the integer checker. At least one attribute must be
NUMERIC for this extension to apply. The operator proofs resolve division,
addition and comparison against the finite stock catalog. In particular,
an unrelated decimal attribute leaves integer division unchanged.

The input checker represents a decimal by signed integer units and a
scale. For unconstrained NUMERIC the JSON number must encode the evaluated
datum's scale, including any significant trailing zeros. For NUMERIC(p)
or NUMERIC(p,s), the declared scale applies. An input such as 0.499 for
NUMERIC(4,2) stays unsupported because it would require an extra rounding
step in the caller. The bounded profile admits a decoded JSON mantissa
with at most 38 digits, a decoded decimal scale from 0 to 38, and declared
precision from 1 to 38 with scale from 0 to 38. Scale can exceed precision.
Special values, negative declared scales and inputs beyond these bounds
remain unsupported.

The transition function tests the entire row for NULL, including attributes
outside its two counters. It adds the integer argument in decimal units
and checks the destination precision on assignment. A single field overflow
stops execution with SQLSTATE 22003. NULL arithmetic operands propagate
through the individual operations. In particular, dividing a NULL numerator
by zero yields NULL. A non-NULL numerator divided by zero yields 22012.

For division, the checker uses the first nonzero base-10000 group and its
position in each operand to compute the display scale, following PostgreSQL
16.15 `select_div_scale` in `src/backend/utils/adt/numeric.c`. It rounds
the quotient to that scale before the separate cast to int4. For instance,
the NUMERIC quotient of 10²⁴ − 1 and 2 × 10²⁴ rounds to 0.5 before casting
to 1. Rounding the exact fraction directly to an integer would give 0.
The theorem `nearest_iff` proves the unique nearest magnitude, including
the choice at a tie. Other proofs cover exact input conversion, assignment
overflow, preservation of untouched attributes, execution equivalence
and uniqueness of a certified result for each decoded invocation.

## Verification

[Lean examples](../Tests/PLpgSQLCompositeNumeric.lean) exercise scale changes,
two-stage rounding and branch behavior. The
[differential gate](../scripts/check_plpgsql_composite_numeric_cli.py) checks
the source and canonical spellings of three functions from `aggregates.sql`
and one from `copy2.sql` on PostgreSQL 16.15. It compares SQL results or
SQLSTATE with typed output and both assurance modes. The 138 invocation
snapshots contain 112 successes, 20 range errors and six divisions by zero.
Eleven additional controls stay unsupported. These are calls with supplied
descriptors and values. The four declarations still need context under
an empty catalog.

Run the gate with `--local-bin` pointing to the PostgreSQL 16.15 binaries.
Passing `--baseline --binary PATH` requires the earlier executable to defer
every counted invocation while recording the same native observations.
