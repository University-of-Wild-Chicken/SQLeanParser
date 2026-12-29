# SQL functions returning a constructed row

A single `ROW` expression in a quoted SQL function can supply the entire
declared composite. This check assumes unshadowed built-in types and the
stock PostgreSQL 16.15 cast inventory for the input and result fields. An
additional user-defined assignment cast can change a rejection into a valid
declaration. PostgreSQL applies assignment casts to fields of a
bare row. Writing a cast to the named result type enables explicit casts
for the fields. For example, with a visible table `pair(a integer, b date)`,
the function below passes the SQL validator.

```sql
CREATE FUNCTION make_pair(x integer, y text) RETURNS pair
LANGUAGE SQL AS 'SELECT ROW(x, y)::pair';
```

Removing `::pair` fails with `42846` at field 2. An existing text value needs
an explicit cast to date. Whether that text contains a valid date depends on
the call. Both definitions use the following schema with
`sqlean --assurance contract --schema pair.json`.

```json
{"tables":[{"schema":"public","name":"pair","exposeUnqualified":true,
  "columns":[{"name":"a","type":"integer"},{"name":"b","type":"date"}]}]}
```

A standalone composite can be supplied through `plpgsqlCompositeTypes`
alongside an empty `tables` list. The SQL body report records the ordered
source and destination types, coercion mode and one-based failure position
under `rowConstructor`. Missing and extra fields also give `42846`. A failed
conversion takes precedence over any later width error. The
[Lean rules](../SQLean/RoutineContract/SQLRowConstructor.lean) prove that
success is equivalent to matching every field in order and that each
reported failure identifies the first obstruction. These rules follow
[PostgreSQL's record coercion](../fixtures/values_queries/primary_sources/parse_coerce.c#L1016).

## What the comparison covers

[The PostgreSQL 16.15 comparison](../scripts/check_sql_row_constructor_cli.py)
creates each definition and its rendered form in rollback transactions
and checks both assurance levels. The baseline used the same inputs and
supplied descriptors. All 204 cases previously deferred.

| Supplied descriptor and SQL | Valid | Invalid |
| --- | ---: | ---: |
| Three upstream definitions with eight row descriptors each | 12 | 12 |
| All ordered pairs of nine scalar types under both coercion modes | 104 | 58 |
| Argument order, failed casts and row width | 1 | 17 |
| Total | 117 | 87 |

The [mki8 and mki4 definitions](../fixtures/factor_sources/sources/postgres/src/test/regress/sql/join.sql#L1591)
include cases with their [regression table descriptors](../fixtures/statement_families/sources/postgres/src/test/regress/sql/test_setup.sql#L67).
[makedcomp](../fixtures/statement_families/sources/postgres/src/test/regress/sql/domain.sql#L176)
uses the same definition text with alternative ordinary composites.
Its original domain over a composite still needs a domain contract.
A missing descriptor remains a [type obligation](sql-supplied-signatures.md).
The count of deferred declarations under `{"tables":[]}` is unchanged.

The checked profile uses one quoted SELECT without FROM, scalar inputs,
and a named row or SETOF that row. Elements may be positional or named
arguments, Boolean constants or small integer literals. The scalar types
are smallint, integer, bigint, numeric, real, double precision, Boolean,
text and date without modifiers. The descriptor lists every live attribute
in order. Table NOT NULL constraints do not restrict a constructed composite
value. Stock coercions and body checking are assumed. Invocation, privileges,
custom casts and value-dependent errors require separate evidence.

Run the gate with `--local-bin /path/to/postgresql-16.15/bin`. To repeat
the original comparison, add `--baseline --binary /path/to/prior/sqlean`.
