# Parameter inference and inline settings in the supplied catalog

The [conditional description checker](../SQLean/InitialCatalog/DescribeLookup.lean)
specializes an outstanding query, WITH or CALL obligation for
`{"tables":[],"rawModeVariables":[]}` or `{"tables":[]}`. Its
`externalConditions` specify the bootstrap namespace and an extended
protocol request with no parameter types fixed in advance. Supplying a
richer schema, session or parameter environment disables this fallback.

## Parameter types depend on analysis order

Consider two queries on the same catalog table.

```sql
SELECT relkind = $1 FROM pg_class WHERE relname = $1;
SELECT relname = $1 FROM pg_class WHERE relkind = $1;
```

Both return a Boolean. PostgreSQL analyzes the target list before WHERE,
so the first query infers the internal type `"char"` for the parameter.
The second infers `name`. The cross-type equality comparison in WHERE
keeps the previously inferred parameter type. The
[Lean analyzer](../SQLean/InitialCatalog/PreparedQueries.lean) now checks
the expressions in that order. It also checks for holes in the parameter
vector before it produces a descriptor.

The result includes `inferredParameterTypes`, `sqlOutputTypes`, output
columns and collations for successful descriptions. An absent named call
can be rejected only after checking for an earlier failure and excluding a
descriptor from the main rule. The original diagnostic remains in
`describeLookup.priorDiagnostic`. A prior `staticContract` is preserved so
an application can inspect the unspecialized binding requirements.

The [native test](../scripts/check_describe_lookup_cli.py) sends query
and CALL text to an isolated PostgreSQL 16.15 server with Parse and
Describe. It never binds or executes those statements. This includes
examples involving advisory locks, notifications and backend termination.
The test compares the first error, inferred parameter vector and column
names and types for source and canonical SQL. This judgment cannot predict
whether the caller is authorized to perform a function's effects.

## A bounded PL/pgSQL setting transition

The [inline body rule](../SQLean/InitialCatalog/BodyLookup.lean) uses
the [session transition](../SQLean/SessionGucContract/Spec.lean) for
a single SET of `effective_io_concurrency`, optionally enclosed in a
block with an empty `invalid_parameter_value` handler. It assumes
prefetch support and an active transaction starting at the stock value
of 1. The direct body result is separate from inline compilation.

| Action | During transaction | After commit | After rollback |
| --- | ---: | ---: | ---: |
| SET to 50 | 50 | 50 | 1 |
| SET LOCAL to 17 | 17 | 1 | 1 |
| SET to 1001 with the handler | 1 | 1 | 1 |

Without the handler, 1001 fails with SQLSTATE `22023`. With the handler,
the protected operation rolls back and control returns normally. The
`bodyLookup` result reports the values and whether the exception was
caught. A different handler or a following instruction needs its own
derivation. The native test executes only the reviewed SET blocks and
checks both transaction outcomes in a disposable cluster.
