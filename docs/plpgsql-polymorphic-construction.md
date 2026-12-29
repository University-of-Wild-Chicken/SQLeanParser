# PL/pgSQL constructors over resolved type families

A PL/pgSQL function can build a typed value before the checker knows the
actual argument types. For example, both columns of this function use
the same element type.

```sql
CREATE FUNCTION duplicate_value(i anyelement, OUT j anyelement, OUT k anyarray)
LANGUAGE plpgsql AS $$
BEGIN
  j := i;
  k := ARRAY[j, j];
END
$$;
```

With `{"tables":[]}`, the contract reports a valid body and a separate
unsupported creation judgment. The body carries a `polymorphicReturn`
object. The checked tier returns the same object with a checked verdict.

```json
{
  "stage": "function-invocation",
  "scope": "all-resolved-calls",
  "strict": false,
  "inputs": ["anyelement"],
  "outputs": ["anyelement", "anyarray"],
  "operations": [["input", 1], ["array", ["input", 1], ["input", 1]]]
}
```

The second assignment reads the newly assigned first OUT slot. For a
NULL integer input the two results are NULL and `{NULL,NULL}`. The
array has a lower bound of one and length two. A strict function bypasses
this construction on a NULL argument. A present composite whose fields
are all NULL still counts as a value.

Single-column proofs use `result` and `operation`. For example, a
non-strict `RETURN ARRAY[lower(x),upper(x)]` maps a NULL, empty or
fully unbounded range to two NULL cells. It maps `'(4,10]'::int4range`
to `{5,11}` because the discrete input range is normalized before
entry. In contrast, the simple family's `multirange(x)` distinguishes
NULL, the empty multirange and a multirange with one nonempty span.

## What Lean checks

The [constructor checker](../SQLean/PLpgSQL/PolymorphicConstruction.lean)
uses the [PL/pgSQL argument and assignment rules](../SQLean/PLpgSQL/PolymorphicEntry.lean).
The fresh-array rule takes scalar elements and range bounds, including
a repeated pure read in a constant-size `array_fill`. It excludes array
parameters because their rank, lower bounds and actual array identity
could affect a conversion. The pair rule requires the scalar and array
outputs to belong to the same family.

* `Builder.total` proves a unique result row over arbitrary element
  carriers. Its shapes agree with the declared outputs. For every
  represented type binding it also gives a target typing derivation.
* `Fresh.produces` proves the lower bound, cell count and position of every
  element. For a simple range it proves that merging the constructed
  multirange recovers the original input.
* `Certificate.determined` proves a unique constructor outcome, including
  the strict bypass, using the actual argument null flags.
* `EnumSuffix.total` checks a separate scalar rule for `anyenum` cast to
  text and concatenated with a literal. A present label belongs to the
  input enum. A NULL input yields NULL.

These judgments apply after successful selection of the installed
function, compatible coercions and PL/pgSQL compilation of the input,
OUT and result types. They assume ordinary typed values, normalized
ranges, the selected element's associated array type, stock unshadowed
operators, functions and casts, compatible collations and representable
result sizes. Supplied calls still use the concrete invocation checker.

## Native boundaries

The [PostgreSQL 16.15 gate](../scripts/check_plpgsql_polymorphic_construction_cli.py)
checks both spellings of seven pinned upstream definitions and five
variants. It compares the output types and text of 218 successful calls
with direct expressions and checks 12 rejections during Parse. Six further
definitions check exclusions for missing or cross-family values, user
functions, arithmetic and OUT order. Two more require the separate
[ordinary-array proof](plpgsql-polymorphic-projection.md) for subscript
reads in a constructor or fill.

Six further calls illustrate why a successful Parse alone cannot
establish the contract. In scalar position an OUT record can be
described before the caller supplies a type with an associated array.
An ordinary integer array as the element of the example above gives
`42704` during compilation. An anonymous row can require `record[]`,
which PL/pgSQL refuses with `0A000` during compilation of the return
type or OUT parameters.

Four more controls check the same compatible multirange function with
validation enabled and disabled. In PostgreSQL 16.15,
[`do_compile`](../fixtures/plpgsql_grammar/compiler/pl_comp.c#L505)
uses `int4multirange` for `anymultirange` during validation. For
`anycompatiblemultirange` it falls back to integer. In the creating
backend, the matching `int4range` input can reuse that validator result
and fail with `22P02`. Deferring validation gives `{}` on the same
empty input. The checker leaves this compatible result open.

The seven upstream definitions are in `enum.sql` line 229,
`multirangetypes.sql` line 868 and `plpgsql.sql` lines 1612, 1621,
1630, 1746 and 1758. Together with the four
[direct returns](plpgsql-polymorphic-return.md), two ordinary-array
constructors and one notice, 14 of the original 18 polymorphic PL/pgSQL
definitions have an explicit empty-table decision under the stated
conditions. Four still require caller evidence. The 18 original and 39 additional
concrete PL/pgSQL invocation comparisons still use their original inputs.
