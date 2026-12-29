# Positional SELECT targets for PostgreSQL 16 SQL functions

Use the installed function declaration as the SQL input and supply the
calling query in `routineNamedCall`. A positional call can omit trailing
defaults. Pure OUT parameters contribute no input positions.

```sql
CREATE FUNCTION pair(x anyelement, OUT a anyelement, OUT b anyarray)
LANGUAGE sql AS 'SELECT $1,ARRAY[$1]';
```

```json
{"tables":[],"routineNamedCall":"SELECT public.pair(17) AS item"}
```

The field `namedCall` records input position zero and its integer type.
The [target projection](../SQLean/RoutineContract/TargetCall.lean)
produces this additional `selectedCall` field.

```json
{
  "name": "item",
  "type": "record",
  "setReturning": false,
  "fields": [
    {"name":"a","type":"integer"},
    {"name":"b","type":"integer[]"}
  ]
}
```

The outer query sees one column, even for a record. An explicit target
alias sets that column's name. Without an alias the function name wins,
including when a single OUT parameter has its own name. A
[function in FROM](polymorphic-from.md) can expose the attributes
individually. A set-returning function still contributes one target
column and can emit zero or more rows.

## Binding and limits

The [caller parser](../SQLean/RoutineContract/NamedArguments.lean)
requires a qualified function in a single SELECT target with no other
clauses. It first looks up the supplied arguments, then resolves the
polymorphic types including stored defaults. A conflict among supplied
types can exclude the candidate with `42883`. A conflict introduced by
a stored default can fail later with `42804`. The binding stage can also
succeed before an operator in the specialized SQL body fails.

The positional proof shows that the supplied positions form an initial
segment of the callable signature. The projection proof determines a
unique result label and specialized field list after successful binding.
The projection preserves the scalar type of a single field and gives
multiple fields the PostgreSQL record type. It describes the result
shape before evaluating the body. A STRICT function can skip execution
when an input is NULL.

[Literal checking](../SQLean/RoutineContract/NamedLiterals.lean) now
covers finite numeric tokens up to 512 bytes with decimal exponent
magnitude at most 512. It compares the endpoints of two-argument
`numrange` constructors by exact integer cross products. A
`nummultirange` call requires checked component ranges. Reversed bounds,
unverified casts, extra query clauses and unrelated schema inputs
remain deferred.

The contract assumes that the function is installed as the only
candidate in its schema, with PostgreSQL 16.15 stock types, casts and
range constructors. An unqualified declaration belongs to public.
Permissions, data-dependent runtime failures and returned values remain
external. [Anonymous record](polymorphic-records.md) and
[variadic](polymorphic-nulls.md#variadic-sql-calls) calls use their own rules.

## Verification

The [native replay](../scripts/check_polymorphic_targets_cli.py)
checks 1,175 distinct pairs of canonical declaration and query across
74 polymorphic SQL functions. The previous checker deferred every pair.
The population includes all 234 numeric vectors, 566 typed NULL calls
with target aliases and 375 calls testing arity, defaults, unknowns
and additional literals. Both original and canonical declarations run
on PostgreSQL. The replay compares the two assurance modes and checks
record attributes through the corresponding FROM call.

| PostgreSQL outcome | Cases |
| --- | ---: |
| Accepted | 778 |
| No array type for the chosen element, 42704 | 4 |
| Unresolved or conflicting polymorphic type, 42804 | 43 |
| Function or operator lookup failure, 42883 | 349 |
| Too many arguments, 54023 | 1 |

The 349 lookup failures include 42 operator or comparison failures inside the bound
function. Eighteen additional controls stay outside the contract.
[Lean tests](../Tests/TargetCall.lean) exercise label selection,
default conflicts, decimal comparisons and projection shape.
