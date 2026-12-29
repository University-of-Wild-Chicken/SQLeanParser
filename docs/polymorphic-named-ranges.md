# SQL callers with an installed range type

The [PostgreSQL setup](../fixtures/statement_families/sources/postgres/src/test/regress/sql/test_setup.sql#L244)
creates a text range with C collation. An [upstream caller](../fixtures/statement_families/sources/postgres/src/test/regress/sql/rangefuncs.sql#L419)
then uses its constructor to bind an SQL function's polymorphic input.

```sql
CREATE FUNCTION dup (f1 anycompatiblerange, f2 out anycompatible, f3 out anycompatiblearray, f4 out anycompatiblerange)
AS 'select lower($1), array[lower($1), upper($1)], $1' LANGUAGE sql;
```

Use the function declaration as the input and the following document as
the schema. The type declaration describes an installed object in public.
The checker uses the [CREATE TYPE rules](../SQLean/InitialCatalog/TypeCreation.lean)
to recover its range, subtype, multirange, constructors and collation.

```json
{
  "tables": [],
  "routineNamedCall": "SELECT dup(textrange('aaa', 'bbb'));",
  "routineRangeType": "CREATE TYPE textrange AS RANGE (subtype = text, collation = \"C\");",
  "routineRegistry": {
    "searchPath": ["public"],
    "definitions": [
      "CREATE FUNCTION public.dup (f1 anycompatiblerange, f2 out anycompatible, f3 out anycompatiblearray, f4 out anycompatiblerange) AS 'select lower($1), array[lower($1), upper($1)], $1' LANGUAGE sql;"
    ]
  }
}
```

The SELECT returns one field named `dup` with type `record`.
The `namedRangeCall.bodyColumns` descriptor lists `f2 text`,
`f3 text[]` and `f4 textrange`. A caller using `SELECT * FROM dup(...)`
receives these three fields separately. In the [earlier lookup](polymorphic-input-calls.md)
the complete catalog contained no range constructor. That call still
fails with 42883 in its original context.

## Checking the call

1. Match the installed function and type on the stock-first public path.
   One range or multirange input fixes the nominal family, including
   the range name used by `range_merge`. A range with int4 bounds can
   have its own type identity alongside the stock `int4range`.
2. Check the constructor's two endpoints and optional bound flags.
   SQL NULL represents an unbounded endpoint. A NULL flags argument
   fails with 22000. Invalid flags fail with 42601 before the constructor
   compares endpoints. Equal endpoints are legal, even if the result
   is empty.
3. Derive each output of the quoted SQL body in order. The fragment
   includes argument references, lower and upper bounds, arrays of
   bounds, range predicates, typed text literals, `multirange` and
   `range_merge`. It checks scalar functions, named OUT and INOUT fields
   and multiple TABLE columns. A single typed bound cannot satisfy a
   range, multirange or array result by assignment in this environment.

In the [Lean checker](../SQLean/RoutineContract/NamedRangeCalls.lean),
`Decision.sound` gives successful constructor checks and a typed
derivation at the declared roles. `Targets.unique` and
`Decision.noTransfer` exclude a second derivation that could satisfy
a rejected result. `Checked.position` relates the displayed field type
to the inferred role at the same index.
[Lean tests](../Tests/PolymorphicNamedRanges.lean) cover both families,
integer bounds, constructor precedence and unrelated metadata.

The scope assumes a UTF8 database, one ordinary installed SQL function,
one public user range, stock casts and operators and no additional
objects affecting resolution. The range uses the int4 operator class
or text with C or POSIX collation. Other collations, user support
functions, conversions of string bounds to int4, competing overloads and
additional caller clauses need further rules. No catalog is inferred
for an unbound declaration.

## PostgreSQL 16.15 comparison

The [paired replay](../scripts/check_polymorphic_named_ranges_cli.py)
checks 589 previously deferred calls against 25 declarations. Eighteen
declarations come from the upstream polymorphic population. One call
uses the original setup, function and caller together. The remaining
calls vary the type, constructor, projection and body. Each pair counts
once across the two declaration spellings and two assurance levels.

| Result | Calls |
| --- | ---: |
| Accepted | 334 |
| Incompatible constructor arguments, 42883 | 48 |
| Invalid flags, 42601 | 48 |
| Reversed bounds or NULL flags, 22000 | 99 |
| Incompatible SQL body result, 42P13 | 60 |

The replay reads the live range catalog, compares SQLSTATEs and obtains
both the caller and expanded field descriptors for accepted calls.
It also checks native output rows between the two spellings. Thirteen
controls retain deferral and are outside the table.
