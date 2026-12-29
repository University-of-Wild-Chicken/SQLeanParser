# PL/pgSQL handlers for failed PREPARE and temporary views

An installed function can return normally when a command fails. The
[session checker](../SQLean/PLpgSQL/SessionFailures.lean) follows the
first dynamic command in a checked [wrapper](../SQLean/PLpgSQL/DynamicObligation.lean)
through its `WHEN OTHERS` arm. This declaration appears in the original
session examples.

```sql
CREATE FUNCTION pg_temp.set_analysis(q text) RETURNS text LANGUAGE plpgsql AS $$
BEGIN
    EXECUTE 'PREPARE set_probe AS ' || q;
    DEALLOCATE set_probe;
    RETURN '00000';
EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE;
END $$;
```

Run the declaration through `sqlean --assurance contract --schema call.json`.
Use this invocation for `call.json`.

```json
{"tables":[],"plpgsqlInitialCatalog":true,"routineInvocationArguments":["SELECT 1/0, 'no'::int WHERE false"]}
```

PostgreSQL converts the string literal when analyzing the target list.
The invalid integer prevents planning, so division by zero and row filtering
do not determine the result. The handler returns `22P02`. The body is
valid for this call. Its `sessionFailure` field records the command and
its observed return.

```json
{"command":"PREPARE","name":"set_probe","stage":"analysis","commandState":"22P02","returned":"22P02"}
```

The same rule distinguishes a SQL NULL command (`22004`) from the empty
query text after `AS` (`42601`). A syntactically invalid later command
can prevent analysis of the first query. A helper that prepares a
statement before creating a view stops at the preparation failure.
Neither a prepared plan nor a temporary relation has been installed at
these exits. The checked exception arms can return the state itself,
a JSON array encoded as text, or a JSONB object with the state in
`prepare` and null `plan` and `execute` fields.

## Evidence and limits

The checker uses the complete invocation vector or the non-null
`plpgsqlCommandText` and optional `plpgsqlCommandSecondArgument` fields.
It requires an initial catalog, an empty table list, fresh session
objects, stock resolution and temporary object privileges. It checks
null flags against actual arguments. Function registration is a
separate obligation.

The analysis covers scalar SELECT targets without FROM, optional
predicates and equal-width VALUES rows. It uses
[stock input conversion](../SQLean/SelectContract/LiteralInput.lean)
for integer, boolean, UUID, bytea, JSON, JSONB and text literals.
It checks integer arithmetic types and boolean operands before planning.
An unknown earlier expression keeps the answer open. The supported
analysis requires a single parsed utility. Syntax errors are checked
on the expanded text, including any additional commands. Unresolved
placeholders, calls to arbitrary functions, dependent table lookups and
commands exceeding 4,096 UTF8 bytes can still defer.

The theorem `first_exact` characterizes the first failed expression.
`Raises.location` supplies its successfully analyzed prefix and
`Raises.append` shows that later expressions cannot change that error.
`stop_exact` covers null, parse and analysis failures.
`Certificate.unique` shows that the wrapper, stage and SQLSTATE agree
for any two derivations of a given call.

## PostgreSQL 16.15 comparison

The [paired replay](../scripts/check_plpgsql_session_failures_cli.py)
compares original and rendered definitions on an isolated server, checks
the handler return and empty session inventories, and checks the public
typed report and both assurance levels. The previous executable deferred
all 388 invocations. Every invocation returns normally under these
premises. Of these, 364 use the 15 original helpers and 24 use one
supplementary helper. Distinct argument vectors for a single canonical
declaration count separately.

| First failed command | Null command | Syntax | Analysis | Total |
| --- | ---: | ---: | ---: | ---: |
| PREPARE | 13 | 49 | 230 | 292 |
| CREATE TEMP VIEW | 4 | 16 | 76 | 96 |
| Total | 17 | 65 | 306 | 388 |

Twenty-one additional controls remain deferred. The [Lean tests](../Tests/PLpgSQLSessionFailures.lean)
exercise argument consistency, error precedence and refusal boundaries.
