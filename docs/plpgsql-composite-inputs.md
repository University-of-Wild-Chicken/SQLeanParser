# PL/pgSQL arithmetic with composite arguments

For a function with a named composite input, a row descriptor establishes
the available fields. Supplying evaluated arguments also lets SQLean check
arithmetic for one invocation. The [projection](../SQLean/PLpgSQL/BodyEffects.lean)
extracts the operations from the routine AST. The
[invocation checker](../SQLean/PLpgSQL/CompositeTransfer.lean) resolves field
names against the unique visible type and checks the argument widths.
The execution relation has a unique result. Registration remains separate.

For example, use this schema with the upstream avg_finalfn function.

```json
{
  "tables": [],
  "plpgsqlCompositeTypes": [
    {
      "schema": "public", "name": "avg_state", "exposeUnqualified": true,
      "columns": [
        {"name": "count", "type": "bigint"},
        {"name": "total", "type": "bigint"}
      ]
    }
  ],
  "routineInvocationArguments": [[3, -7]]
}
```

The argument lists live fields in descriptor order. The quotient is -2 because PostgreSQL
truncates integer division toward zero. Replacing the argument with `[0, 1]`
gives SQLSTATE 22012. With `[0, null]` the quotient is NULL. Both `null` and
`[null, null]` satisfy the composite IS NULL test. Only the first is a NULL
datum for `routineInvocationNulls`. The transition function initializes an
empty state on a non-NULL input and returns a NULL composite on a NULL input.
Bigint overflow and narrowing to an out-of-range integer yield 22003.

The report contains `compositeInvocation` with the operation, column order,
SQLSTATE and, on success, the SQL result. A successful row is keyed by field
name. Standalone composite types and visible table descriptors can supply
the binding. With only `{"tables":[]}` the checker reports the outstanding
`composite-input` conditions.

## Mixed integer widths

Arithmetic fields may be smallint, integer or bigint independently. The
[arithmetic rules](../SQLean/PLpgSQL/CompositeArithmetic.lean) check the
operator output before the destination conversion. For example, change
both fields above to smallint and pass `[[-1, -32768]]`. The division
overflows with 22003. Changing only `count` to integer makes the quotient
32768 representable. For an addition of an integer argument to a smallint
field the sum can fit integer but overflow on assignment to the field.

An additional integer, Boolean or text field participates in the whole-row
IS NULL test. For instance, if `avg_transfn` receives
`[[null, null, "kept"], 5]` with `count`, `total` and `label` in that order,
the update branch preserves the label and both NULL counters. If the label
is also NULL, initialization gives `[1, 5, null]` in the same order.

`promote_stock` identifies the unique exact stock overloads for addition
and division. `increment_exact` reduces a successful increment to checking
the stored sum. `divide_success` and `divide_overflow` characterize both
width checks for non-NULL operands. `store_written` and `store_preserves`
cover updates and untouched fields. `evaluate_iff`, `bind_iff` and
`Call.unique` relate the executable decisions to the invocation rules
and the supplied inputs. [Lean examples](../Tests/PLpgSQLCompositeArithmetic.lean)
exercise the distinct NULL, conversion and failure branches.

## PostgreSQL 16.15 comparisons

The [native replay](../scripts/check_plpgsql_composite_transfer_cli.py) covers
four PostgreSQL 16.15 functions in source and canonical form. It compares
the actual result or SQLSTATE, checks both descriptor orders for the aggregate
functions and excludes malformed argument vectors.

The [mixed-width comparison](../scripts/check_plpgsql_composite_arithmetic_cli.py)
uses the same four pinned functions. It reports one invocation per program,
descriptor and argument vector. The original and canonical spellings run in
separate rolled-back transactions. Both assurance levels and typed script
output have to agree. The previous parser (`4d4fb847`) defers all 743 calls
with these inputs under `--baseline`. Fifteen malformed or inconsistent
inputs stay open. The outcomes assume successful registration.

| Source | Successful | Overflow (22003) | Division by zero (22012) |
| --- | ---: | ---: | ---: |
| `aggregates.sql` line 1010 | 276 | 133 | 0 |
| `aggregates.sql` line 1032 | 148 | 28 | 32 |
| `aggregates.sql` line 1043 | 94 | 4 | 0 |
| `copy2.sql` line 384 | 28 | 0 | 0 |
| Total | 546 | 165 | 32 |
