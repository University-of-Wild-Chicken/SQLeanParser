# PL/pgSQL registration in an application schema

A closed routine registry and namespace list let the checker verify
that the requested name is free and the user can create the routine.
With just `{"tables":[]}`, a [conditional insertion](plpgsql-creation-actions.md)
lists these prerequisites for a supported definition.

```sql
CREATE FUNCTION f(a int) RETURNS int LANGUAGE plpgsql AS $$
BEGIN
  RETURN a;
END
$$;
```

With the following schema, the routine name is free and the ordinary
role can create functions in `public`. The effective search path also
includes the stock system catalog. Pass the JSON to `--schema` with
`--postgres-typed`.

```json
{
  "tables": [],
  "tableNamespace": {
    "creationSchema": "public",
    "namespaces": ["public"],
    "searchPath": ["public"],
    "createSchemas": ["public"],
    "relations": [],
    "types": []
  },
  "routineRegistry": {"searchPath": ["public"], "definitions": []}
}
```

The `routineCompilation` field of the creation report identifies the
new row by schema, routine name and input type OIDs. It also records
the result type OID, set-returning flag and routine kind. In the example,
the input and result both have OID 23. Removing `public` from
`createSchemas` produces `42501`. Supplying a public overload of `f`
leaves registration deferred, even for CREATE OR REPLACE.

## Assumptions

The application schema has no tables or user types. The public routine
registry must cover all ordinary definitions. The actor is a
non-superuser with the listed privileges, stock type access, trusted
PL/pgSQL, the stock validator, and `check_function_bodies` enabled.
The role name used internally represents this actor. It does not
supply an owner name to a caller.

For temporary creation, list `pg_temp` alongside `public` in both
`namespaces` and `createSchemas`. This declares a fresh session
namespace and TEMP permission. The returned `pg_temp` designates the
actual backend namespace. An omitted session namespace leaves a
temporary definition open. A supplied full language catalog goes
through its own validation path.

The [Lean proof](../SQLean/PLpgSQL/FreshRegistration.lean) links the
parsed header, the exact AS literal, the compiler context and the
registered row. It proves that the name is absent from the supplied
registry, the target is writable and the stored definition compiled.
A compiler refusal excludes an installation through this checker.
The [compiler](../SQLean/PostgresScript/PLDefinition.lean) validates the
stored program separately from later SQL planning. For example, a
body can compile before a table read inside it can be planned.

The typed script gives the creation verdict first and keeps the
invocation check in `bodyAssurance`. The direct assurance modes put
the invocation first and nest the same registration in
`creationAssurance`. The registration result alone does not authorize
a call or certify its result.

## Native comparison

The [gate](../scripts/check_plpgsql_fresh_registration_cli.py) replays
494 upstream declarations against PostgreSQL 16.15 under a non-superuser.
Each transaction creates just one routine and rolls back. The check
compares input and result OIDs, routine kind, schema, name and set-returning
flag against `pg_proc`. Neither spelling is invoked.

| PG16.15 outcome | Declarations |
| --- | ---: |
| Function created | 420 |
| Procedure created | 5 |
| Undefined object, `42704` | 43 |
| Syntax error, `42601` | 11 |
| Missing schema, `3F000` | 5 |
| Missing relation, `42P01` | 4 |
| Invalid definition, `42P13` | 3 |
| Datatype mismatch, `42804` | 2 |
| Permission denied, `42501` | 1 |

All 494 registrations previously deferred under this same schema.
The [first-call check](plpgsql-registered-call.md) subsequently resolved
12 invocation reports in that environment. The 494 body reports now
include 164 valid, 136 invalid and 194 deferred decisions. The gate
retains the earlier digest of the 482 unaffected reports.

```sh
python3 scripts/check_plpgsql_fresh_registration_cli.py --local-bin "$PG_BIN"
python3 scripts/check_plpgsql_fresh_registration_cli.py --local-bin "$PG_BIN" --binary "$PRIOR" --baseline
```
