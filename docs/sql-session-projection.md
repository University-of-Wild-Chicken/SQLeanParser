# SQL routines that read and change session settings

With `{"tables":[]}` as the explicit catalog, the
[vendored function](../fixtures/statement_families/sources/postgres/contrib/citext/sql/create_index_acl.sql#L29)
below now has a valid SQL body under the stated stock session conditions.

```sql
CREATE FUNCTION public.setter() RETURNS bool VOLATILE
  LANGUAGE SQL AS $$SET search_path = s; SELECT true$$;
```

The report keeps the separate fresh registration check in
`sqlInstallation`. Its `settingPlan` contains the following single action.

```json
[
  {
    "command": "SET",
    "key": "search_path",
    "local": false,
    "action": {"kind": "identifier", "name": "s"}
  }
]
```

The identifier is symbolic. The display of the path depends on
`quote_all_identifiers`. PostgreSQL permits setting a path entry even
when the schema does not exist. The next vendored definition calls
`public.setter()` and still needs an overload registry. Each statement
receives the same input catalog.

## What the checker requires

The body judgment assumes stock PostgreSQL 16.15, an enabled SQL validator,
a usable signature and namespace, appropriate privileges, and one ordinary
active transaction after snapshot acquisition. Each reached command uses
a standard readable USERSET entry and the stock hooks and bounds. These
conditions exclude parallel restrictions and concurrent changes.

The rule covers quoted, volatile SQL functions and procedures in the
default or public schema without replacement, defaults or routine-local
configuration. The supported inputs and scalar results are integer,
bigint, boolean and text. A scalar function needs a final checked SELECT
with an exact result, such as a matching positional argument, integer
literal or boolean expression. A procedure or void function can end in
a utility statement. A scalar function ending in a utility statement
fails validation with `42P13` before any setting command runs.

[SessionExecution](../SQLean/RoutineContract/SessionExecution.lean)
recovers the complete typed command list and validates the result.
[SQLSessionProjection](../SQLean/RoutineContract/SQLSessionProjection.lean)
checks the stock SET, SET LOCAL, RESET and SHOW operations in source
order. `Trace.transfer` proves that every completion satisfying the
entry requirements has a concrete execution with the reported SQLSTATE
and completed command count. Each successful step passes its output
state to the continuation. `Trace.complete` proves that success covers
the full list. An execution refusal records the first failing statement
in `failedStatement` and ends the plan. For example, a 63 kB work memory
limit fails before a subsequent extension setting lookup. If the lookup
comes first it remains unresolved.

Only the supplied empty table list takes this path. The symbolic result
omits `sessionCommands` and `changedSettings`. Explicit session settings
and the initial catalog retain their existing concrete judgments.

## Verification

The [36-case comparison](../scripts/check_sql_session_projection_cli.py)
runs with `--local-bin /path/to/postgresql-16.15/bin`. It checks one
vendored declaration and 35 generated programs on all twelve supported
keys, using the source and canonical SQL with both assurance levels.
For each spelling, two isolated PostgreSQL calls vary entry work memory
and identifier quoting. Creation and execution failures are checked
separately. The eleven refusals comprise ten third-statement errors and
one validation error. There are 25 valid results. Nine additional
controls exercise unresolved settings, result types and caller contexts.
With `--baseline --binary /path/to/previous-sqlean`, all 36 are unsupported.

Only the one vendored declaration contributes to the
[434-definition comparison](sql-declaration-exclusions.md). The
[39-program session check](../scripts/check_sql_session_commands_cli.py)
also compares fresh and supplied concrete values, commit and rollback
behavior, and the limits of a bare table list.
