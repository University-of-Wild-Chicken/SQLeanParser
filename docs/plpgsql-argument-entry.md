# Installing PL/pgSQL functions with a missing type

A fresh PostgreSQL 16.15 database rejects the following function with
`42704` because `weight` does not exist. The parser keeps that result
and also checks the unchanged source in a second catalog.

Save the definition as `adjust.sql`.

```sql
CREATE FUNCTION adjust(x weight) RETURNS weight AS $$
DECLARE
  y weight := 4;
BEGIN
  y := x - 5;
  RETURN y - 2;
END$$ LANGUAGE plpgsql;
```

Run these commands from the repository root after building `sqlean`.

```sh
.lake/build/bin/sqlean --postgres-typed < adjust.sql
.lake/build/bin/sqlean --assurance contract < adjust.sql
.lake/build/bin/sqlean --assurance checked < adjust.sql
```

In the typed script, `statements[0].static` is the creation judgment.
Its status is `invalid` and its diagnostic code is `postgresql.42704`.
Read `statements[0].static.bodyAssurance` for the conditional result.
The direct commands report the body at the top level, with the original
failure under `creationAssurance`.

| Body field | What to check |
| --- | --- |
| `argumentEntry` | The operation, type binding, admitted inputs and SQLSTATE. The two subtraction amounts are 5 and 2. |
| `externalConditions` | The installation, name resolution, value and execution assumptions. |
| `invocationAssurance` | The caller remains unresolved without these assumptions. Its `staticContract` retains the original signature obligation. |
| `independentBody` | A separate fact with its own scope. For this function the fact assumes a positive, non-null domain. |

## Why the domain matters

The installation for `argumentEntry` supplies a **nullable integer
domain without a check constraint**. The function accepts NULL. For a
non-null input the two subtractions fit in `int4` exactly when the
input is at least −2,147,483,641. This is `minimumNonNull`.
The declarative and executable judgments are `valid` and `checked`
under these conditions.

In a disposable database, use psql with its default error handling.
Both transactions intentionally end with a failing call.

```sql
BEGIN;
CREATE DOMAIN weight AS integer;
\i adjust.sql
SELECT adjust(NULL), adjust(7), adjust(-2147483641);
SELECT adjust(-2147483642);
ROLLBACK;

BEGIN;
CREATE DOMAIN weight AS integer NOT NULL CHECK (VALUE > 0);
\i adjust.sql
SELECT adjust(7);
ROLLBACK;
```

The first query returns NULL, 0 and −2,147,483,648. The next call raises
`22003` on the second subtraction. In the second transaction the input 7
is positive and the local assignment succeeds. Converting the return
value 0 to the constrained domain raises `23514`. The same source
therefore has different outcomes under the two bindings.

## Other argument types

The composite example below uses two nullable integer fields.

```sql
CREATE FUNCTION rate(s measurement) RETURNS int4 AS $$
BEGIN
  IF s IS NULL THEN RETURN NULL;
  ELSE RETURN s.distance / s.duration;
  END IF;
END$$ LANGUAGE plpgsql;
```

With `measurement AS (distance integer, duration integer)`, a call
with `ROW(7,-3)::measurement` returns −2. If both fields are non-null,
the divisor must be nonzero and the quotient must fit in `int4`.
A zero divisor raises `22012`. Reversing the attribute order also
requires reversing the positional row values to preserve the named
inputs. The [composite proof](../SQLean/PLpgSQL/CompositeArgument.lean)
checks registration and field lookup in both orders.

The [domain proof](../SQLean/PLpgSQL/DomainEntry.lean) covers result
casts, initialization, local assignments, integer arrays, equality
and decrements. The [scalar proof](../SQLean/PLpgSQL/ScalarArgument.lean)
covers identity, enum output and Boolean negation. The negation case
installs a unique non-strict helper. It returns true for two NULLs
and otherwise compares the two integer casts. Thus the wrapper returns
false for two NULLs and NULL for exactly one NULL.

All three checks require the original declaration to register with
validation enabled in the stated public schema. Symbolic type identities
link the signature and arguments. The base representation, constraints,
labels, attributes and helper behavior must match the displayed
conditions. The [PostgreSQL replay](../scripts/check_plpgsql_argument_entry_cli.py)
checks the corresponding native catalog and calls. A caller supplying
an explicit schema continues to use the
[argument invocation rules](plpgsql-argument-invocation.md).
