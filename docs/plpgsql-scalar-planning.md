# PL/pgSQL scalar calls before argument values are known

A named type and an installed PL/pgSQL function can determine the possible
results of a call before the caller supplies any values. Use the
[scalar input descriptor](plpgsql-scalar-inputs.md) and omit
`routineInvocationArguments`. The optional `routineInvocationNulls` list
must give one Boolean per argument. Each true entry denotes a NULL and
each false entry denotes a non-NULL datum of the supplied type.

For example, consider the
[comparison at line 265 of expressions.sql](../fixtures/statement_families/sources/postgres/src/test/regress/sql/expressions.sql#L265)
with the following schema.

```json
{
  "tables": [],
  "plpgsqlScalarInput": {"type": "myint", "representation": "binary-int4"},
  "routineInvocationNulls": [true, false]
}
```

The left operand becomes zero through COALESCE. The right operand can
equal zero or differ from it. The body succeeds in both cases and the
`scalarPlanning` field is

```json
{
  "type": "myint",
  "rule": "integer-equality",
  "sqlstate": "00000",
  "values": [false, true]
}
```

Changing the flags to `[true, true]` gives `[false]`. The two-NULL IF
branch runs before COALESCE. Using the earlier definition at line 155
with `[true, false]` gives `[null]` because its equality operator receives
a NULL operand. With no flags the earlier definition can produce all
three results.

The wrapper at line 165 needs the installed comparison's `definition`
in `plpgsqlScalarInput`. A STRICT helper returns NULL without entering
its body if either argument is NULL. The wrapper applies SQL NOT to that
result. An observation about one helper invocation cannot establish its
behavior on other inputs.

For `echo_me`, the planner appends the suffix to every admitted enum label.
It includes NULL when allowed. An empty enum and a non-NULL flag are
inconsistent and stay unsupported. For the identity function on
`int_custom`, `integerRange` gives inclusive signed int4 endpoints or an
empty list if only NULL is possible. `allowsNull` reports the NULL case
separately. A supplied argument list still uses the concrete call rules.
An incomplete or invalid list cannot trigger this planning rule.

## Proof and native comparison

The [Lean checker](../SQLean/PLpgSQL/ScalarPlanning.lean) uses the same
typed body projection, helper resolution and enum label checks as
concrete calls. The integer comparison proof reduces the full int4
domain to NULL, −1 and the replacement literal, using zero when the
body has no replacement. The literal is always nonnegative. These
representatives preserve the null pattern, equality, strict dispatch
and negation. The theorem `outcomes_iff` proves both directions for
every admitted pair, including replacements at the int4 upper bound.

Each certificate establishes that at least one argument tuple is admitted,
each tuple gives a unique result and every listed result is attainable.
`Certificate.uniform_iff` characterizes when all completions give the
same answer. [Lean examples](../Tests/PLpgSQLScalarPlanning.lean) check
strictness, NULL behavior, replacement bounds and enum cardinality.

The [PostgreSQL 16.15 replay](../scripts/check_plpgsql_scalar_planning_cli.py)
uses both the source and canonical SQL, both assurance levels and the
typed CLI. Each declaration and partial context counts once. All 74
contexts previously deferred. Each now has a successful body judgment.

| Body | Contexts | One possible result | Multiple results |
| --- | ---: | ---: | ---: |
| Named integer identity | 3 | 1 | 2 |
| Enum label concatenation | 11 | 6 | 5 |
| Integer comparison | 15 | 7 | 8 |
| Negating wrapper | 45 | 21 | 24 |
| Total | 74 | 35 | 39 |

The six upstream definitions supply 44 contexts with original helper
bodies or no helper. Another 30 exercise STRICT, renaming or a boundary
replacement. The native run checks every enum label, NULL and representative
integer values including both signed endpoints. Twenty-one controls stay
unsupported. All judgments assume the supplied type and function bindings.
Creation in the fresh database remains a separate check.

Run the replay with `--local-bin` pointing to the server binaries.
`--baseline --binary PATH` requires the earlier parser to defer each
counted case while collecting the same native observations.
