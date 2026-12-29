# Entering a polymorphic SQL function

A successful CREATE can leave the type of a SQL expression open until
the function is called. Consider a function that reads one array cell and
takes the maximum over a generated set of subscripts.

```sql
CREATE FUNCTION packed(VARIADIC anyarray) RETURNS anyelement
LANGUAGE sql AS $$
  SELECT greatest($1[1], max($1[i]))
  FROM generate_subscripts($1, 1, true) AS g(i)
$$;
```

Save this definition as `packed.sql`. With the default PostgreSQL 16.15
catalog, the following command checks the definition and its body.

```sh
.lake/build/bin/sqlean --assurance contract < packed.sql
```

`creationAssurance` reports a valid installation in `public`. The body
has a conditional positive result. Its `familyContext` is

```json
{
  "schema": "public",
  "domain": "broad",
  "policy": "partitioned",
  "count": 7,
  "admitted": 5,
  "refused": 2
}
```

`polymorphicEntry.broadVectors` gives the inputs in declaration order.
`polymorphicEntry.broadDecisions` records each admission or first failure.
For this function the checker accepts integer, bigint, numeric, text and
date arrays. PostgreSQL has no stock MAX for Boolean or JSON elements.
Those two calls fail with `42883` before GREATEST can compare values.
The unbound `invocationAssurance` remains unsupported because the caller
has yet to choose a type.

## Check one call

Save the following as `types.json` and use
`sqlean --assurance contract --schema types.json < packed.sql`.

```json
{"tables": [], "routineInvocationTypes": ["date[]"]}
```

The result is valid. Changing `date[]` to `boolean[]` gives an invalid
result with diagnostic `postgresql.42883`. The executable tier
`--assurance checked` reports `checked` or `rejected` respectively.
A bare `{"tables":[]}` checks the conditional body with
`polymorphicEntry.installation` set to `assumed`. It supplies no
registration inventory or actual argument types.

With `--postgres-typed`, an initial script keeps CREATE in `static`
and the conditional result in `static.bodyAssurance`. An explicit call
snapshot instead checks that call. Every example assumes stock operators
and casts, compatible collations, successful argument binding and the
declared search path. Data-dependent runtime results are separate.

## Installation and first use

* A name in an absent user schema fails CREATE with `3F000`. For a fresh
  writable schema, the [supplied registration proof](../SQLean/RoutineContract/SuppliedFamilyRegistration.lean)
  rechecks the same source, header and stored text. The body can then
  report `supplied-schema`. The initial failure stays visible. This rule
  excludes system schemas and a namespace that would activate the
  session user's entry in the default search path.
* An omitted text default supplies its literal value. Explicit SQL NULL
  bypasses the default and remains NULL under the strict text cast.
  The seven type vectors refer to fully supplied arguments. The
  [default proof](../SQLean/RoutineContract/Invocation.lean) treats
  omission separately.
* A single missing base relation in a quoted polymorphic SELECT can
  produce `42P01` on every legal entry. With no intervening schema or
  search-path changes, FROM resolution precedes the target expression.
  The result has a `polymorphicEntry` naming the relation and no
  positive family. A concrete call against a catalog containing the
  relation gets its own lookup and column checks.

The [entry proof](../SQLean/RoutineContract/EntryFamily.lean) combines
installation with a symbolic body program. A positive family requires a
nonempty set of admitted calls and exactly one decision for each
generated vector. Each refusal carries a first-failure proof. The
missing-relation case derives the lookup error for every legal binding
independently of the finite domain. See the [paired PostgreSQL replay](../scripts/check_sql_entry_vectors_cli.py)
and the [upstream SQL families](sql-family-context.md) for the two
different declaration samples.
