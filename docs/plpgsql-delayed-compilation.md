# PL/pgSQL validation and deferred compilation

With the default initial catalog the parser can distinguish a missing argument type from a missing local type. For example, consider this definition.

```sql
CREATE FUNCTION probe() RETURNS void LANGUAGE plpgsql AS $$
DECLARE
  x no_such_type;
BEGIN
  NULL;
END
$$;
```

The stock validator rejects the declaration of `x` with `42704`. With `check_function_bodies` disabled, the same signature and source register successfully. The PL/pgSQL compiler still needs the type when an invocation first compiles that source. It raises `42704` before executing the block. Moving the missing type to the argument list prevents registration even with the validator disabled. The checker then leaves the body question open.

## Evidence

The [certificate](../SQLean/PLpgSQL/DelayedCompilation.lean) ties the parsed routine and its header to the initial catalog. It records the validator refusal, the deferred registration and two independent checks on the stored AS literal in its argument and result context. All three errors must agree on SQLSTATE. `Certificate.fails` proves that either validator setting gives the recorded compiler failure for that context. The conclusion concerns the checker under fixed bindings. Call resolution, the data seen by the block and the effects of executing it require their own evidence.

In `--postgres-typed` the statement still describes registration. An independent compiler refusal appears under `bodyAssurance.compileFailure`. Direct assurance reports put the registration under `creationAssurance` and the compiler refusal under `compileFailure`. The `conditionalEntry` field preserves the earlier body question under different bindings. Its `staticContract` in the typed script describes the outstanding assumptions. A caller who supplies an explicit schema opts out of the initial catalog.

## PostgreSQL 16.15 replay

The [native comparison](../scripts/check_plpgsql_delayed_compilation_cli.py) pins the original and canonical forms of eight functions. It first requires the CREATE error. Two separate transactions register with validation disabled and invoke the stored function. One leaves validation disabled and the other restores it before the call. The trigger case uses an INSERT on a dedicated relation, the record-returning function has a caller descriptor and the polymorphic array function receives an integer array. Every call must fail during PL/pgSQL compilation.

| First failed operation | Occurrences | SQLSTATE |
| --- | ---: | --- |
| Look up a local type or array element type | 5 | 42704 |
| Resolve a missing %ROWTYPE relation | 1 | 42P01 |
| Parse an unresolved %TYPE anchor | 1 | 42601 |
| Bind a cursor loop to a scalar refcursor | 1 | 42601 |

The [supplied-catalog replay](../scripts/check_plpgsql_catalog_bodies_cli.py) still checks the same 56 programs under alternative bindings. The eight compiler results close initial body questions only. The remaining 41 named definitions fail registration before a body decision can be established, and seven DO blocks retain conditional execution questions behind their initial compiler failures.
