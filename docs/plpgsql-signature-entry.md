# PL/pgSQL entry with a supplied domain

PostgreSQL resolves the argument and result types of a function before
its PL/pgSQL validator can compile the body. A missing type therefore
leaves two separate questions. Can the current database register the
function? What would the same body return if the type were available?

## A missing array result

Save this declaration as `array.sql`.

```sql
CREATE FUNCTION f() RETURNS void[] LANGUAGE plpgsql AS $$
BEGIN
  RETURN NULL;
END
$$;
```

Run these commands from the repository root.

```sh
.lake/build/bin/sqlean --postgres-typed < array.sql
.lake/build/bin/sqlean --assurance contract < array.sql
.lake/build/bin/sqlean --assurance checked < array.sql
```

The typed script reports `static.status = invalid` and
`static.diagnostic.code = postgresql.42704`. The built-in type
`pg_catalog.void` has OID 2278 and no array companion. Adding
`public.void` alone still leaves `pg_catalog.void` first in the
default lookup order. PostgreSQL selects the base type before
checking for its array companion.

In the separate installation described by `static.bodyAssurance`,
create a nullable domain over integer and set the search path **before**
replaying the exact same declaration. The following example uses psql
in a fresh test database.

```sql
BEGIN;
CREATE DOMAIN public."void" AS integer;
SET LOCAL search_path = public, pg_catalog;
\i array.sql
SELECT public.f() IS NULL AS returned_null,
       pg_typeof(public.f()) = 'public.void[]'::regtype AS domain_array;
ROLLBACK;
```

Both expressions return true. The function returns SQL NULL of the
domain's array type. An empty array would give a different result.

## A missing scalar argument

Save this definition as `compare.sql`.

```sql
CREATE FUNCTION myinteq(myint, myint) RETURNS bool AS $$
BEGIN
  IF $1 IS NULL AND $2 IS NULL THEN
    RETURN true;
  ELSE
    RETURN $1::int = $2::int;
  END IF;
END;
$$ LANGUAGE plpgsql IMMUTABLE;
```

The stock registration again fails with `42704`. With the single
additional domain `public.myint AS integer`, the default path suffices.
Both arguments must resolve to that same domain. For the declaration
above, `signatureEntry.values` is `[null, false, true]`.

| Arguments | Result |
| --- | --- |
| Both NULL | true |
| Exactly one NULL | NULL |
| Two non-NULL integer payloads | Their equality |

Other accepted forms return false in the first branch or replace a
single NULL using the same bounded integer constant on both sides of
the comparison. With replacement, only false and true are possible.
The [scalar input guide](plpgsql-scalar-inputs.md) covers individual calls.

## Reading the evidence

The direct contract reports `valid` and the executable tier reports
`checked` for the conditional body. The enclosing `creationAssurance`
retains the original error. The script places that error on `static`
and the same body judgment on `static.bodyAssurance`. In both forms
`signatureEntry` gives the domain, effective path, successful compilation
and result set. `invocationAssurance` retains the unresolved caller and
its original `staticContract`. No function has been installed by the CLI.

The [registration proof](../SQLean/InitialCatalog/SignatureRegistration.lean)
uses fresh symbolic OIDs for a domain and array. The initial failure rules
out registration even if body validation is postponed. The alternative
installation checks the same parsed declaration, stored literal,
validator, parameters and result type. The
[entry proof](../SQLean/PLpgSQL/SignatureEntry.lean) then checks the
return path or derives the exact image of the comparison over all pairs
of nullable int4 inputs. The unconstrained, nullable integer representation
is an explicit premise. Arbitrary domain constraints, custom casts and
changes to the environment require separate checks.

The [native replay](../scripts/check_plpgsql_signature_entry_cli.py)
runs both spellings in rollback-only transactions on PostgreSQL 16.15.
It checks the actual catalog rows and stored text and exercises NULLs,
integer bounds and the two search paths. Explicit schema requests keep
their independent contracts.
