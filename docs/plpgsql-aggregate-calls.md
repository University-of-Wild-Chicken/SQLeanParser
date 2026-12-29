# Ordered PL/pgSQL aggregate calls

The [group checker](../SQLean/PLpgSQL/AggregateCalls.lean) composes the
[composite invocation rules](plpgsql-composite-inputs.md) for one ordered
group. It checks the transition and final functions against the parsed
`CREATE AGGREGATE` declaration. Both functions must already be installed
with the indicated public composite type and stock operators and casts.
The checker makes a separate judgment about registration.

## Supplying one group

For example, submit the transition function `avg_transfn` from
[aggregates.sql, line 1010](../fixtures/statement_families/sources/postgres/src/test/regress/sql/aggregates.sql#L1010)
with this schema document.

```json
{
  "tables": [],
  "plpgsqlAggregateInput": {
    "state": {
      "name": "avg_state", "schema": "public", "exposeUnqualified": true,
      "columns": [
        {"name": "total", "type": "bigint"},
        {"name": "count", "type": "bigint"}
      ]
    },
    "command": "CREATE AGGREGATE composed(int4) (SFUNC = avg_transfn, STYPE = avg_state, FINALFUNC = avg_finalfn)",
    "final": "CREATE FUNCTION avg_finalfn(state avg_state) RETURNS int4 AS $$ BEGIN IF state IS NULL THEN RETURN NULL; ELSE RETURN state.total / state.count; END IF; END $$ LANGUAGE plpgsql;",
    "values": [3, null, 7]
  }
}
```

The transition first builds `(3,1)`. The NULL argument clears the state,
so the final transition builds `(7,1)`. The `aggregateInvocation` report
has `stage` equal to `final`, `completed` equal to 3 and `result` equal to 7.
To check the same group from the finalizer, submit its function definition
and provide `transition` with the transition definition in place of `final`.

A serial invocation takes at most 4,096 already evaluated int4 values or
NULLs in transition order. The two non-strict functions use one visible
row descriptor. The checker resolves their arithmetic fields by name and
uses each field's declared width or [NUMERIC format](plpgsql-aggregate-numeric.md).
When present, `INITCOND` must spell an unquoted composite value in
attribute order, using canonical signed integers, decimal inputs for
NUMERIC fields, lowercase Booleans or blank NULL fields. For example, an empty
input with `INITCOND = '(2,0)'` calls the average finalizer and fails with
22012. Omitting the option starts with a NULL state. Unsupported option
sets, inconsistent function or field identities and unrepresentable
inputs remain conditional.

## Evidence

`run_iff` relates the evaluator to a sequence of individual function
executions. `Group.progress` identifies the number of completed transitions
and `Group.first_error` proves that changing inputs after a failed transition
preserves its index and SQLSTATE. `null_reset` characterizes the next state
after a NULL input. `Call.unique` gives a unique verdict for the same
binding. [Lean examples](../Tests/PLpgSQLAggregateCalls.lean) include
integer division, overflow, NULLs and empty groups.

The [PostgreSQL 16.15 replay](../scripts/check_plpgsql_aggregate_calls_cli.py)
executes the three upstream definitions at lines 1010, 1032 and 1043 with
five state layouts and 34 groups per layout. It compares original and
rendered SQL for both functions and for 112 distinct aggregate declarations.
The native transition emits one notice per call. The replay checks the
count and uses the backend exception context to distinguish a failed
transition from a failed finalizer.

| Finalizer | Groups | Success | Transition 22003 | Final 22003 | Final 22012 |
| --- | ---: | ---: | ---: | ---: | ---: |
| avg_finalfn | 170 | 113 | 42 | 5 | 10 |
| sum_finalfn | 170 | 120 | 42 | 8 | 0 |

Each of the 340 groups contributes two body checks, one per submitted
function. The earlier parser deferred all 680. The checker now accepts
466 and rejects 214 under these supplied facts. Another 27 controls retain
their prerequisites. The initial catalog still lacks the state type.

