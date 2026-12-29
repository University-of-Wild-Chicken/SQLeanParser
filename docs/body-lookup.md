# SQL definitions and inline PL/pgSQL with an empty table list

The [Lean checker](../SQLean/InitialCatalog/BodyLookup.lean) can specialize
a previously conditional result for a single command with `{"tables":[]}`
or the same input with an empty `rawModeVariables` list. It records the
extra assumptions in `externalConditions`. These include the PostgreSQL
16.15 stock search path and types, an empty public schema, no installed
application functions or additional languages, the bootstrap owner, enabled
validators and default settings. A supplied routine registry or a richer
catalog keeps its own semantics.

## Definition versus first use

Consider the following SQL function.

```sql
CREATE FUNCTION give_access() RETURNS void LANGUAGE sql
AS 'GRANT reporting TO analyst';
```

The validator can install the function without resolving the two role
names. With neither role present, invocation fails with `42704`.
The report can therefore contain a valid registration and an invalid
invocation for the same definition. Compare `bodyLookup.registration`,
`stage` and the top-level diagnostic. The original `staticContract`
retains the facts needed to check a different environment.

* **SQL creation** checks the target schema before inspecting calls in
  the body. A missing overload gives `42883`, an unknown composite
  default type gives `42704` and an unresolved regclass literal passed
  to `nextval` gives `42P01`. Configuration options and language
  transforms are also checked at registration.
* **SQL invocation** checks the first failing utility after verifying
  creation. The native replay checks two role grants, a subscription
  edit and a procedure that reads an unavailable setting. Each operation
  runs inside a transaction that rolls back.
* **Inline PL/pgSQL** separates the compiler result in `inlineCompilation`
  from first use. Two casts target absent extension types. A named call
  and a nested zero-argument call have no visible overload. In the latter
  block the exception handler rethrows. The outer range function never
  executes.
* **Language dispatch** checks the anonymous block handler before running
  a body. The generated unknown-language case gives `42704`.

The [native test](../scripts/check_body_lookup_cli.py) pins 29 distinct
upstream statements plus one generated command. It checks both spellings,
both assurance levels, the installation facts in pg_proc and the first
failure. A second control changes the visible overload registry and
checks the resulting change against PostgreSQL.

The separate [SQL occurrence test](../scripts/check_sql_signature_obligations_cli.py)
also covers one repeated definition and a psql-expanded body. The
[coverage report](corpus/typed-coverage-v0.37/2026-12-27-definitions-and-lookups/README.md)
counts these separately. Unknown invocation inputs, caller data and
arbitrary handler behavior remain outside these decisions.
