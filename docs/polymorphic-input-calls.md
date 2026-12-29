# Polymorphic SQL argument conversions and record assignment

The [registry replay](polymorphic-search-path.md) includes a function
whose variadic parameter has type `anycompatiblearray`. Here are two
callers from [polymorphism.sql](../fixtures/statement_families/sources/postgres/src/test/regress/sql/polymorphism.sql#L1132).

```sql
select x, pg_typeof(x) from anyctest(11, '12') x;
select x, pg_typeof(x) from anyctest(11, '12.2') x;
```

The known integer determines the element type. PostgreSQL converts the
second argument to integer before packing the array. The first call
returns `{11,12}` and the second fails with 22P02. In both cases the
routine declaration itself is well formed.

## Order of checks

The [input checker](../SQLean/RoutineContract/InputCalls.lean) uses the
complete public registry, an implicit stock `pg_catalog` and an empty
table catalog. It assumes no added types, casts or operators. The primary
input remains the CREATE statement. For the first call above the schema
input can be written as follows.

```json
{
  "tables": [],
  "routineRegistry": {
    "searchPath": ["public"],
    "definitions": [
      "CREATE FUNCTION public.anyctest(VARIADIC anycompatiblearray) RETURNS anycompatiblearray AS $$ SELECT $1 $$ LANGUAGE sql"
    ]
  },
  "routineNamedCall": "select x, pg_typeof(x) from anyctest(11, '12') x;"
}
```

1. An ordinary nested call must resolve before the outer function. For a
   nested application with two to 100 closed arguments the checker can
   exclude both stock and registered candidates. A single argument may
   instead denote a type conversion and stays outside this absence rule.
2. The existing binder chooses argument positions, accounts for defaults
   and solves the two polymorphic families. An unknown string does not
   supply a range or multirange identity. An unresolved type gives 42804
   before the checker attempts to parse the string as that type.
3. Once the types are known, the checker handles stock integer, numeric,
   Boolean, text, numeric array and supported point inputs. It uses each
   actual's written index to retrieve its destination. Named arguments
   can target a different declaration position. A variadic element targets
   the scalar type before packing. The `inputConversions` report includes
   the zero-based index, destination and SQLSTATE through the first failure.
4. For a function returning anonymous record, the caller supplies a
   descriptor. On entry the checker specializes the body and types the
   projected row. A numeric field of a multi-column row cannot be assigned
   to a point field, giving 42P13. The `recordMismatch` report identifies
   the zero-based position and both types.

The [literal reader](../SQLean/RoutineContract/NamedLiterals.lean) accepts
bounded numeric coordinates for the stock point constructor. A textual
point needs two double precision coordinates in parentheses. The compact
`to_date` rule covers valid eight-digit dates with a YYYYMMDD mask and
years 1000 through 9999. The registry permits the checker to qualify these
stock functions. Other schemas, competing definitions, unrecognized formats
and missing lookup evidence can still defer a call.

## Verification

`Missing.absent` proves that no visible registered declaration matches the
nested name. `Conversions.once` and `Conversions.allAccepted` establish
that successful conversion covers every unknown string at its original
position exactly once. `Mismatch.incompatible` refutes a field-by-field
transfer using the typed source row and supplied descriptor. The
[Lean tests](../Tests/PolymorphicInputCalls.lean) exercise reordered
arguments, integer limits, multiple input errors, calendar dates and
point assignments in either field.

The [paired PostgreSQL 16.15 replay](../scripts/check_polymorphic_input_calls_cli.py)
runs the 14 previously deferred regression calls and 83 additional probes
against 11 original SQL definitions. Each case uses both declaration
spellings and both assurance levels. The 14 original calls overlap the
188-case registry replay. All 97 calls were deferred on the preceding
parser.

| Outcome | Original calls | Additional probes |
| --- | ---: | ---: |
| Accepted | 5 | 36 |
| Integer out of range, 22003 | 0 | 9 |
| Invalid input, 22P02 | 1 | 11 |
| Unresolved polymorphic type, 42804 | 3 | 12 |
| Missing or incompatible routine, 42883 | 3 | 7 |
| Record type mismatch, 42P13 | 2 | 8 |

The original `dup(textrange('aaa', 'bbb'))` call fails because this
isolated installation has no `textrange` constructor. A database that
also installs that range type can supply its [type declaration](polymorphic-named-ranges.md).
The replay checks static decisions in this explicit catalog and records native
values for comparison. Execution in a full regression database remains
outside that claim.
