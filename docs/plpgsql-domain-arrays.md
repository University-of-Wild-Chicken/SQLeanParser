# Array checks on PL/pgSQL domains

A CHECK can inspect an entire array on every write to a local domain.
For example, the `testoa` function in `plpgsql.sql` at line 4099 first
builds a pair and then replaces its second element. The following
[domain binding](plpgsql-domain-inputs.md) checks both writes.

```json
{
  "tables": [],
  "plpgsqlLocalBinding": {
    "schema": "public", "layers": ["orderedarray"], "baseOid": 1007,
    "typmod": -1, "notNull": false, "checks": ["(0 < ALL (VALUE))"],
    "default": null
  },
  "routineInvocationArguments": [1, null, 0]
}
```

Implicit NULL initialization satisfies this CHECK. On `[1, null]` the
comparison with the second element is UNKNOWN and the CHECK still passes.
The last write produces `[1, 0]`, so PostgreSQL raises `23514`. Changing
the last argument to 2 gives a successful call with result `[1, 2]`.

## Rules

The [array operations](../SQLean/PLpgSQL/DomainArrays.lean) use stock int4
operators on empty arrays and one-dimensional arrays with lower bound one.
The [typed evaluator](../SQLean/PLpgSQL/DomainChecks.lean) supports array
constructors, the input array and its helper parameter, typed NULL arrays
and typed empty arrays. A scalar domain can also supply elements for a
constructor. Each element expression must have a supported type.

| Operation | Behavior |
| --- | --- |
| `ANY`, `SOME`, `ALL` | The six integer comparisons use SQL three-valued logic. An empty array gives false for ANY and true for ALL, even with a NULL scalar. A NULL array gives UNKNOWN. |
| `=`, `<>`, `<`, `<=`, `>`, `>=` | Compare cells in order, with NULL cells equal to each other and greater than integers. For a common prefix the shorter array sorts first. A NULL array gives UNKNOWN. |
| `IS DISTINCT FROM` and its negation | Compare entire nullable arrays, including pairs of NULL arrays. |
| `@>`, `<@`, `&&` | Containment and overlap use non-null witnesses. Duplicates can share a witness. An array containing a NULL cell cannot be contained in another array. |
| `array_position`, `array_positions` | Search with IS NOT DISTINCT FROM semantics. A NULL needle finds NULL cells. The singular form searches the domain input and can take a literal integer start index. |
| `array_remove`, `array_replace` | Remove or replace every matching cell, including NULL cells when the needle is NULL. |
| `array_append`, `array_prepend` | Extend the back or front of the vector. Extending a NULL array gives a singleton. |

`less_iff` proves agreement with lexicographic order. `contains_iff` and
`overlaps_iff` characterize the required witnesses. `position_from_first`
and `positions_iff` connect the search results to the original indices.
`admitted_all` and `admitted_any` characterize domain admission in the
presence of other checks and a NOT NULL flag. `overwrite_all` proves for
all integer arguments and all six comparisons that the test in the
example must hold or be UNKNOWN on every original and replacement cell.
The [Lean examples](../Tests/PLpgSQLDomainArrays.lean)
also exercise untyped arrays, unresolved operators and invalid element types.

## PostgreSQL 16.15 comparison

The [native replay](../scripts/check_plpgsql_domain_arrays_cli.py) uses six
functions and four DO blocks from `src/test/regress/sql`. It compares each
original program and its canonical rendering in separate rolled-back
transactions. The count includes each combination of source, installed
constraints and arguments once. Each program is checked through the typed
script endpoint and both assurance levels. The `--baseline` option checks
that the earlier parser defers all counted cases with the same bindings.

| Source | Successful | CHECK failure |
| --- | ---: | ---: |
| `case.sql` line 226, array local | 186 | 144 |
| `case.sql` line 233, equality of admitted domain arguments | 162 | 0 |
| `domain.sql` lines 728 and 748, integer locals | 28 | 84 |
| `plpgsql.sql` line 4099, overwriting a cell | 194 | 202 |
| `domain.sql` line 709, initialized ordered pair | 123 | 108 |
| `plpgsql.sql` lines 4350, 4357, 4372 and 4380, inline writes | 45 | 37 |
| Total | 738 | 575 |

For line 709 and the DO blocks the replay also probes individual
assignments on the installed domain to locate the first failure. Another
135 argument pairs violate a domain before entry. The checker leaves
those invocation contexts unresolved. Fifteen more controls cover broken
or unsupported inputs. These judgments assume registration or successful
inline compilation with the supplied domain visible. The initial database
can lack that domain. Multidimensional arrays, nonstandard lower bounds,
unresolved names and a NULL start index are outside these rules.
