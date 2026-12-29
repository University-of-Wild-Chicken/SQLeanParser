# ALTER FUNCTION with a specified application signature

For a declaration such as

```sql
ALTER FUNCTION test_strict(text) CALLED ON NULL INPUT;
```

the statement identifies the routine and the attributes to update.
A table list by itself cannot establish the existence of that routine.
The [standalone rule](../SQLean/RoutinePropertyContract/Standalone.lean)
makes its additional assumptions visible in `externalConditions` and
`routineAttributes`.

An explicitly typed public signature selects an application SQL function
owned by the bootstrap superuser. The function returns a scalar integer,
has cost 100 and starts with the recorded default attributes. Its OID
is symbolic. The rule excludes stock name collisions and leaves
unrepresented argument types open. It assumes no other application
schemas or additional support functions. An omitted argument list
has an empty visible overload set in this profile. A written empty list
selects the zero-argument application function.

The original property checker resolves the identity, checks the object
kind and privileges, applies the changes and checks the resulting
attributes. The theorem `needs_target` rules out a certificate when
there is no visible candidate. The result shows the objects,
before and after attributes and SQLSTATE. Arbitrary supplied object
and property catalogs still use their own inventories.

The [test](../scripts/check_routine_attributes_cli.py) creates each
application function inside a rolled-back transaction. It compares
the input argument types, owner, volatility, estimates, security flags,
strictness, configuration and support dependencies with PostgreSQL 16.15.
The [22 upstream inputs](corpus/typed-coverage-v0.37/2026-12-27-catalog-and-privileges/routine-attributes.json)
include 20 successes, one absent schema and one absent support function.
Of 48 generated inputs, two have an explicit empty argument list and
succeed. The other 46 omit the signature and fail with `42883`.
