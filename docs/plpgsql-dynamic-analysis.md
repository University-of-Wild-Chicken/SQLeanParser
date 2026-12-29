# PL/pgSQL errors in supplied SQL commands

The [dynamic SQL checker](plpgsql-dynamic-sql.md) now follows a protected
first command through literal conversion, execution and exception handling.
For example, consider an installed function with this body.

```sql
CREATE FUNCTION pg_temp.classify(q text) RETURNS text LANGUAGE plpgsql AS $$
BEGIN
    EXECUTE q;
    RETURN 'ok';
EXCEPTION
    WHEN numeric_value_out_of_range THEN RAISE;
    WHEN OTHERS THEN RETURN SQLSTATE;
END
$$;
```

Pass the declaration to `sqlean --assurance contract --schema call.json`.
For the following invocation the division would fail at planning or execution,
but PostgreSQL converts the unknown literal to integer during analysis.
The second handler therefore returns `22P02`.

```json
{"tables":[],"routineInvocationArguments":["SELECT 1/0, 'bad'::integer"]}
```

The `dynamicAnalysis` field records the state entering the block's handlers,
the zero-based handler position and the observed return or escaping state.

```json
{"commandState":"22P02","handler":1,"returned":"22P02"}
```

Changing the command to `SELECT '32768'::smallint` selects handler zero.
The rethrow leaves the invocation invalid with diagnostic `postgresql.22003`.
An unmatched error also escapes, with `handler` set to JSON null. The
declaration has a separate creation check.

## Evaluation order

The checker parses the full command string first. A syntax error in a later
statement can precede any error in the first statement. Within one SELECT,
a failure resolving a target or converting a literal precedes evaluating
the target list. The checker tracks the order of analysis failures.

| Supplied command | EXECUTE discarding rows | FOR record IN EXECUTE |
| --- | --- | --- |
| `SELECT 1/0, 'bad'::int` | 22P02 | 22P02 |
| `SELECT 1/0; SELECT 'bad'::int` | 22012 | 22P02 |
| `SELECT 1/0; SELECT 2` | 22012 | 42P11 |
| `SELECT 'bad'::int; SELECT (` | 42601 | 42601 |

A dynamic cursor analyzes every statement before requiring one plan.
The cursor rows here describe the checked JSONB accumulator loop. Its
`OTHERS` handler returns a JSON object containing the state and a null
`rows` field. The ordinary command runs its statements sequentially.
An early failure can skip a catalog lookup later in a protected body.

## Contract and limits

Each call supplies one text argument by value or via `plpgsqlCommandText`.
An explicit SQL null in the invocation vector gives `22004`. Missing inputs,
contradictory null flags and command strings exceeding 4,096 UTF8 bytes
remain outside this rule. The checker requires the stock PostgreSQL 16.15
profile, empty user table list, default search path and unshadowed built-ins.
Registration, concurrency and resource failures remain separate.

The [Lean implementation](../SQLean/PLpgSQL/DynamicAnalysis.lean) checks
closed SELECT targets and selected integer VALUES queries without USING
parameters. It recognizes unmodified smallint, integer, bigint, boolean,
UUID, JSON, JSONB and text casts of unknown literals through the shared
[input rules](../SQLean/SelectContract/LiteralInput.lean). Runtime casts of
typed text and competing arithmetic failures need additional evidence.
The result covers the reached error path. Successful commands and unknown
command strings still need the separate dynamic SQL judgments.

`failure_exact` proves equivalence between the diagnostic search and the
inductive first-error relation. `cursor_order` separates cursor analysis
from sequential execution. `selected_handler` provides the selected
PL/pgSQL arm and its result, and `Certificate.unique` proves that
certificates for the same routine and supplied context agree on both
the original failure and the exit.

## Replay

The [native replay](../scripts/check_plpgsql_dynamic_analysis_cli.py) uses
the [pinned dynamic declarations](../scripts/check_dynamic_obligations_cli.py)
and four variations of the handlers. It counts each canonical declaration
and command once. These are supplied invocations, so no unbound declaration
acquires a guessed command string.

| Functions | Invocations | Valid | Invalid |
| --- | ---: | ---: | ---: |
| 18 SQLSTATE observers | 144 | 144 | 0 |
| 1 catalog observer with a JSONB handler | 8 | 8 | 0 |
| 2 cursor loops | 84 | 84 | 0 |
| 4 handler variations | 96 | 36 | 60 |
| Total | 332 | 272 | 60 |

Both original and canonical definitions run in an isolated PostgreSQL 16.15
cluster. The check compares both assurance levels and the typed body report.
The earlier parser deferred all 332 invocations. Fifteen additional controls
exercise incomplete contexts and unrepresented commands. The
[Lean tests](../Tests/PLpgSQLDynamicAnalysis.lean) cover error ordering,
missing arguments, casts and multi-statement cursors.
