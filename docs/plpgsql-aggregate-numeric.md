# Ordered PL/pgSQL aggregates with decimal state

The [ordered group checker](../SQLean/PLpgSQL/AggregateCalls.lean) accepts a
state whose live fields mix NUMERIC, smallint, integer, bigint, Boolean
and text. The supplied transition and final declarations must project
to the supported [composite operations](plpgsql-composite-inputs.md).
Both must already be installed. The result concerns one ordered group
of evaluated int4 inputs. It leaves function and aggregate registration
to their own checks.

## Initial state and execution

Submit the upstream
[avg_transfn](../fixtures/statement_families/sources/postgres/src/test/regress/sql/aggregates.sql#L1010)
with the following schema.

```json
{
  "tables": [],
  "plpgsqlAggregateInput": {
    "state": {
      "name": "avg_state", "schema": "public", "exposeUnqualified": true,
      "columns": [
        {"name": "count", "type": "smallint"},
        {"name": "total", "type": "numeric(4,2)"}
      ]
    },
    "command": "CREATE AGGREGATE composed(int4) (SFUNC = avg_transfn, STYPE = avg_state, FINALFUNC = sum_finalfn, INITCOND = '(1,0.495)')",
    "final": "CREATE FUNCTION sum_finalfn(state avg_state) RETURNS int4 AS $$ BEGIN IF state IS NULL THEN RETURN NULL; ELSE RETURN state.total; END IF; END $$ LANGUAGE plpgsql;",
    "values": []
  }
}
```

The composite input routine rounds 0.495 to 0.50 for NUMERIC(4,2).
The group is empty, so the finalizer reads this initial value. Its int4
return conversion rounds 0.50 to 1. Changing the input to 0.494 gives 0.
With `INITCOND = '(32766,0)'` and `"values":[1,1,null]`, the second
addition to the smallint count fails with 22003. The report records
`"stage":"transition"` and `"completed":1`. The NULL never reaches the
transition. A NULL that does reach it clears the entire state.

A composite INITCOND uses unquoted fields in physical order. An empty
field is a SQL NULL, while an omitted option starts with a NULL datum.
Numeric fields accept signed finite decimal notation, optional decimal
exponents, and digit separators between digits. The normalized coefficient
must fit 38 decimal digits and the decimal shift must have magnitude
at most 38. The [field domains](plpgsql-composite-numeric.md) bound
precision and scale. Fixed-scale decimal input rounds before the precision
check. An evaluated argument supplied to a standalone composite call
must already fit. A malformed or out-of-range initial condition defers
the body judgment because it does not establish an initial state.

The transition adds each integer to the total and increments the count,
checking both assignments in order. Division uses the numeric operator
when either operand is decimal. A decimal in an unrelated attribute
leaves integer division unchanged. The aggregate invocation still
requires the [serial execution conditions](plpgsql-aggregate-calls.md).

## Verification

The [Lean rules](../SQLean/PLpgSQL/AggregateNumeric.lean) establish the
rounding bounds (`initial_rounding`) and exact precision test
(`initial_fixed`). The theorem `whole_execution` embeds each integer-only
composite execution with distinct fields into the mixed evaluator,
preserving NULLs, assignment failures and return values. In Lean the
aggregate state now uses `CompositeNumeric.Row`. The function
`AggregateCalls.wholeRow` converts a `CompositeTransfer.Row`. The same
ordered group proofs cover the completed prefix, the first error and
the unique verdict. [Lean tests](../Tests/PLpgSQLAggregateNumeric.lean)
exercise rounding, mixed operators, NULL resets and early exits.

The [PostgreSQL 16.15 replay](../scripts/check_plpgsql_aggregate_numeric_cli.py)
uses the three unchanged definitions at lines 1010, 1032 and 1043 of
`aggregates.sql`. It varies six layouts and 108 aggregate declarations.
Each of 240 groups is submitted from both the transition and final
declaration. Each submission checks the original and canonical SQL,
the typed CLI and both assurance levels. Native notices and exception
contexts identify the failing call.

| Submitted body contexts | Success | Transition 22003 | Final 22003 | Final 22012 | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| Average finalizer | 164 | 48 | 10 | 18 | 240 |
| Sum finalizer | 174 | 48 | 18 | 0 | 240 |
| Total | 338 | 96 | 28 | 18 | 480 |

All 480 body contexts previously deferred. Twenty-three additional
controls remain unsupported. Run the gate with `--local-bin` set to
the server binary directory. Adding `--baseline --binary PATH` checks
the previous parser against the same native observations.
