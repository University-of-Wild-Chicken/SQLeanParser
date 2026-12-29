# PL/pgSQL functions returning a missing composite type

A fresh PostgreSQL 16.15 database refuses both functions below with
`42704` because it cannot resolve the declared return type. SQLean
preserves that result. It also checks whether the **same source** can
be installed in a separate database with a specific public composite,
then judges a call in that environment.

## Constructing a row

Save this definition as `make_pair.sql`.

```sql
CREATE FUNCTION make_pair() RETURNS pair_result LANGUAGE plpgsql AS $$
BEGIN
  RETURN (9, 'λ'::varchar);
END;
$$;
```

Run these commands from the repository root.

```sh
.lake/build/bin/sqlean --postgres-typed < make_pair.sql
.lake/build/bin/sqlean --assurance contract < make_pair.sql
.lake/build/bin/sqlean --assurance checked < make_pair.sql
```

In the typed script, `statements[0].static.status` is `invalid` and
`statements[0].static.diagnostic.code` is `postgresql.42704`. Inspect
`statements[0].static.bodyAssurance.compositeReturn` for the conditional
invocation.
With `public.pair_result AS (x integer, y varchar)` the result is
`[[9,"λ"]]` and the SQLSTATE is `00000`. Replacing `varchar` with
`text` in that type changes the positional return to `42804`.

The direct assurance commands return the body decision at the top
level. Under the stated conditions, this example is `valid` at the
contract tier and `checked` at the executable tier. Both retain the
initial failure in `creationAssurance` and the unresolved general
caller in `invocationAssurance`. Its `staticContract` records the
missing type, input positions and applicable descriptor cases.

## Reading the same name as a relation

Save this definition as `read_pair.sql`.

```sql
CREATE FUNCTION read_pair() RETURNS SETOF pair_result LANGUAGE plpgsql AS $$
DECLARE
  item pair_result%ROWTYPE;
BEGIN
  FOR item IN SELECT * FROM pair_result LOOP
    RETURN NEXT item;
  END LOOP;
  RETURN;
END;
$$;
```

For this scan the displayed environment supplies a standalone
`public.pair_result AS (x integer)`. The type satisfies `%ROWTYPE`
during compilation. The first invocation attempts to open the composite
as a table and fails with `42809`. This is a different error from the
initial CREATE refusal. The body has status `invalid` or `rejected`
and contains no returned rows.

In a fresh test database the following psql commands reproduce that
distinction. The first transaction encounters the expected error and
the second returns the single inserted row.

```sql
BEGIN;
CREATE TYPE public.pair_result AS (x integer);
\i read_pair.sql
SELECT * FROM public.read_pair();
ROLLBACK;

BEGIN;
CREATE TABLE public.pair_result (x integer);
INSERT INTO public.pair_result VALUES (7);
\i read_pair.sql
SELECT * FROM public.read_pair();
ROLLBACK;
```

## Scope of the proof

The [Lean certificate](../SQLean/PLpgSQL/CompositeReturn.lean) connects
the stock refusal to a separate PL/pgSQL registration with validation
enabled. It checks the same parsed plan, visibility of the named type
and its array, the ordered attributes and the stored argument and
result types. OIDs in this model stand for fresh identities. The native
[replay](../scripts/check_plpgsql_composite_return_cli.py) checks the
actual catalog rows and validator, then calls the installed function
in the same transaction.

For a direct row with a varchar label, the first field can use the sum
of two nonnegative `int4` literals. The [value rules](../SQLean/PLpgSQL/BodyTransfer.lean)
require each literal to fit. A sum over 2,147,483,647 raises `22003`
before row conversion. Larger individual literals require a separate
operator rule. The PostgreSQL lexers agree on bare CR and LF as comment
terminators, so an addition following either is part of the expression.
Form feed separates tokens and stays inside a line comment.

The result applies to the displayed fields, nullability, arguments,
search path and dependency inventory. An absent mapping function may
cause `42883` and an absent sequence may cause `42P01`. A table, a
different layout, another argument or another installed dependency can
change the outcome. A supplied schema continues to use the
[explicit invocation rules](plpgsql-row-invocation.md).
