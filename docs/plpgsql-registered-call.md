# Missing calls on PL/pgSQL entry

PostgreSQL 16.15 can install the following definition before resolving
the call inside `RETURN`.

```sql
CREATE FUNCTION error2(p_name_table text) RETURNS text LANGUAGE plpgsql AS $$
BEGIN
  RETURN error1(p_name_table);
END
$$;
```

In a fresh public schema, `SELECT error2('input')` fails with `42883`.
Installing a matching `error1(text)` or exposing one in another schema
can change that outcome. A table list cannot establish either absence.

The [registration snapshot](plpgsql-fresh-registration.md) closes the
application routine registry and the relation and type inventories.
The [entry checker](../SQLean/PLpgSQL/RegisteredCall.lean) requires
successful registration of the exact stored body. It permits the
implicit system catalog and a public application search path. It
assumes that the function is entered with well-typed arguments and
the same inventories, with no temporary objects or intervening changes.

## What the certificate establishes

The checker identifies the first call whose arguments can be resolved
from literals, parameters and scalar locals. It can step past a literal
notice or a null statement. It can inspect a call in a return value,
assignment, field selection, `PERFORM`, single-value `SELECT INTO` or
the argument to a range function. Conditional branches, unknown earlier
expressions and runtime SQL cannot supply this evidence.

The Lean theorem `Witness.absent` excludes the newly installed routine,
existing application definitions, system functions and type names,
including relation row types. This matters because PostgreSQL can
interpret a one-argument call as a type conversion. Even one application
overload of the same name stops the absence check.

An uncaught lookup error gives an invalid invocation verdict. Inside an
exception block the checker requires a selected handler for `42883`,
a typed action and a checked exit. `Witness.recovery` exposes that
derivation. For example, an `OTHERS` arm may return a literal integer,
or a void function may read stacked diagnostics and emit a notice.
An unverified handler still defers the invocation decision.

The typed script records creation separately from `bodyAssurance`.
Direct assurance modes present the body first and include
`creationAssurance`. The body field `registeredCall` records the
callee, argument count, call site, lookup SQLSTATE and whether a
verified handler catches it.

## PostgreSQL comparison

The [paired gate](../scripts/check_plpgsql_registered_call_cli.py)
uses an ordinary role in an isolated PostgreSQL 16.15 cluster.
Before execution it checks the digest of both source and canonical
definitions. It validates the registered `pg_proc` metadata, invokes
each spelling and rolls back. It also checks the direct contract and
checked reports, missing inventories, competing functions, an alternate
search path, self-reference, uncertain argument binding and control flow.

| Upstream statement indices | First invocation |
| --- | --- |
| 26361, 26533, 26555, 26632, 26938, 26939, 26971, 26972 | Uncaught `42883` |
| 3507, 3709 | Handler returns 0 or 2, respectively |
| 26564, 27023 | Handler reports the missing callee and completes |

These 12 bodies previously deferred in the same supplied snapshot.
The separate registration decisions were already valid.

```sh
python3 scripts/check_plpgsql_registered_call_cli.py \
  --binary .lake/build/bin/sqlean --local-bin /path/to/pg16/bin
```

Pass `--baseline` for the preceding binary and `--report-json PATH`
to save either comparison.
