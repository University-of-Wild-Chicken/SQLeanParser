# SQL routine commands

A quoted SQL-language body and a SQL-standard BEGIN ATOMIC body can contain MERGE and top-level WITH commands whose common table expressions modify data. Each MERGE receives the routine's input type OIDs and the complete base-table catalog. Its match condition, source and target rows, and each action are checked by the mutation judgment. A writable WITH receives the same catalog and parameter environment. Its own binding judgment derives the visible RETURNING columns, resolves later CTE references and checks the final statement. Every command in the sequence has a derivation, even when a later query supplies the routine result. [Independent rules](../SQLean/RoutineContract/Spec.lean) · [Checker](../SQLean/RoutineContract/Checker.lean)

```sql
CREATE FUNCTION take_value(integer) RETURNS integer LANGUAGE sql
BEGIN ATOMIC
    WITH removed AS (DELETE FROM entries WHERE id = $1 RETURNING value)
    SELECT value FROM removed;
END;
```

Named routine input variables in MERGE and writable WITH expressions can require more binding rules. The checker accepts a command when its regular SQL names resolve independently and each numbered argument refers to a declared input. If this analysis fails and named inputs are available, the checker can return `unsupported`. The existing SQL routine rules for ordinary SELECT, INSERT, UPDATE and DELETE continue to resolve named arguments. [SQL parameters](routine-body-contract.md)

PostgreSQL 16 rejects utility statements in an unquoted SQL-language body. The typed syntax covers CREATE, ALTER and DROP TABLE, EXPLAIN, TRUNCATE, transaction locks and constraint settings, the covered GUC commands, and the notification/session utility family. The checker rejects these forms in BEGIN ATOMIC. Quoted SQL bodies support NOTIFY after validating the channel and payload under the UTF-8, 8 KiB-page profile. Transaction completion, actual delivery and privileges depend on execution. Quoted DECLARE checks its query and cursor options. CALL resolves argument names and a procedure signature against the supplied registry and checks the restriction on output parameters. For EXPLAIN and CREATE TABLE AS, the source query is analyzed before the SQL-standard utility diagnostic. A quoted VACUUM can pass creation and fail at invocation. The gate exercises both phases. [Routine command checker](../SQLean/RoutineContract/Checker.lean)

The native gate checks the stored SQL body flag, the changed table contents, RETURN and RETURNING values, statement errors and notification delivery on the same PostgreSQL session. [Native gate](../scripts/check_routine_commands_cli.py) · [Lean regressions](../Tests/RoutineCommands.lean)

A STABLE or IMMUTABLE SQL function can read through CTEs, derived tables, joins, set operations and expression subqueries. The read-only check descends through these forms to find row-locking queries. Each admitted query still needs its own expression, namespace and result derivation. PostgreSQL checks a called function's own volatility and execution separately. [Read-only rules](../SQLean/RoutineContract/Spec.lean) · [PostgreSQL function volatility](https://www.postgresql.org/docs/16/xfunc-volatility.html) · [Native regressions](../scripts/check_plpgsql_function_attributes_cli.py)


A quoted SQL function can contain statements such as CREATE VIEW, COMMENT and another CREATE FUNCTION. Its typed `quotedRoutine.commands` includes the child statement ASTs in source order. The grammar supplies the byte boundaries even when a nested routine contains semicolons. With a complete `languageRoutineState`, the declaration checker combines a body-analysis witness with the language, privilege, signature and overload checks and returns the new `pg_proc` row. For supported utility commands, PostgreSQL checks the command syntax at creation and resolves its operands at invocation. Embedded SELECT and DML still use the creation-time catalog. Creating a view in the first command cannot satisfy a reference to it in the second command during function creation. [PostgreSQL analysis rules](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/parser/analyze.c#L368-L395) · [Public parser and definition evidence](../SQLean/PostgresScript.lean) · [Native execution checks](../scripts/check_language_routines_cli.py)

For ANALYZE and VACUUM, the SQL routine checker uses an active transaction and the supplied privilege and relation metadata. PostgreSQL can accept the function definition and reject its VACUUM at invocation. The tests compare both phases. [Maintenance checker](../SQLean/MaintenanceContract/Checker.lean) · [Routine command comparisons](../scripts/check_routine_commands_cli.py)
