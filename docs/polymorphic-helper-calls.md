# Polymorphic SQL calls with installed scalar helpers

A helper can supply an argument to a polymorphic function. Give the
parser the outer CREATE statement and supply the caller's SELECT in
`routineNamedCall`. The registry must describe the installed public
target and all competing helpers. The parser checks the SQL body at the
argument types it derives. Installation and execution are separate.

## A helper in a table query

The [inlining test](../fixtures/statement_families/sources/postgres/src/test/regress/sql/polymorphism.sql#L555)
defines a PL/pgSQL function that prints its input and a SQL function
that selects one of two arguments.

```sql
create function sql_if(bool, anyelement, anyelement) returns anyelement as $$
select case when $1 then $2 else $3 end $$ language sql;
```

```json
{
  "tables": [{
    "name": "int4_tbl", "schema": "public", "exposeUnqualified": true,
    "columns": [{"name": "f1", "type": "integer", "nullable": true}]
  }],
  "routineNamedCall": "select f1, sql_if(f1 > 0, bleat(f1), bleat(f1 + 1)) from int4_tbl;",
  "routineRegistry": {
    "searchPath": ["public"],
    "definitions": [
      "CREATE FUNCTION public.sql_if(bool, anyelement, anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT CASE WHEN $1 THEN $2 ELSE $3 END'",
      "CREATE FUNCTION public.bleat(integer) RETURNS integer LANGUAGE plpgsql AS 'BEGIN RAISE NOTICE ''bleat %'', $1; RETURN $1; END'"
    ]
  }
}
```

The `helperCall` report identifies positions 2 and 3, the helper's
integer return type, and the argument vector `boolean, integer, integer`.
Both output columns have type integer.

The [Lean contract](../SQLean/RoutineContract/HelperCalls.lean) uses a
[table projection](polymorphic-table-calls.md) to type every leaf.
Each helper occurrence must be a direct unary call to the same function.
`SameType.preserves` proves that every marked input slot exists and has
the helper's declared input and output type. This preserves the input
collation as well for a unary function returning the same collatable
type. The checker can then specialize the outer SQL function. It never
substitutes a leaf value for its helper's result.

The native replay inserts 2147483647, −1 and 0. After PostgreSQL inlines
the SQL body, only the selected CASE arm runs for each row. Both source
and canonical definitions emit exactly three notices, for 2147483647,
0 and 1. The unselected addition would overflow on the first row. The
static result describes argument binding and body validity. Runtime
inlining, notices, returned values and exceptional execution remain
outside that result.

## A helper in a range function

The [dblink test](../fixtures/statement_families/sources/postgres/contrib/dblink/sql/dblink.sql#L434)
installs a SQL function named `unnest` and calls it with an array
obtained from the extension.

```sql
create function unnest(anyarray) returns setof anyelement
language sql strict immutable as $$
select $1[i] from generate_series(array_lower($1,1), array_upper($1,1)) as i
$$;
```

```json
{
  "tables": [],
  "routineNamedCall": "SELECT * FROM unnest(dblink_get_connections()) ORDER BY 1;",
  "routineRegistry": {
    "searchPath": ["public", "pg_catalog"],
    "definitions": [
      "CREATE FUNCTION public.unnest(anyarray) RETURNS SETOF anyelement STRICT IMMUTABLE LANGUAGE sql AS 'SELECT $1[i] FROM generate_series(array_lower($1,1), array_upper($1,1)) AS i'",
      "CREATE FUNCTION public.dblink_get_connections() RETURNS text[] AS '$libdir/dblink', 'dblink_get_connections' LANGUAGE C PARALLEL RESTRICTED"
    ]
  }
}
```

The registry supplies the zero-argument helper's installed signature.
Its C implementation remains external. The result type `text[]` fixes
the outer element type to `text`. The `Visible` rule checks the three
stock overloads when an unqualified user `unnest` competes with
`pg_catalog.unnest`. Listing `public` before `pg_catalog` hides the
stock anyarray signature. Listing only `public` puts the implicit
`pg_catalog` first and leaves this user body unselected. Explicit
`public.unnest` selects the public function directly.

## Evidence and boundaries

`Decision.accepted` extracts an installed helper and the outer function's
body certificate. A complete registry can instead establish an absent
helper. Unlisted casts, overload ambiguity, implicit coercions that
change the leaf type, and incomplete caller metadata can prevent a
decision.

The [paired replay](../scripts/check_polymorphic_helper_calls_cli.py)
checks both declaration spellings at both assurance levels on PostgreSQL
16.15. It compares the output descriptors and collations for successful
calls. The test creates the packaged dblink extension in a rolled-back
transaction and checks both path orders with `pg_function_is_visible`.
It opens no remote connections.

| Previously deferred callers | Valid | 42883 | 42P10 |
| --- | ---: | ---: | ---: |
| Table calls | 46 | 52 | 27 |
| Range calls | 37 | 1 | 36 |
| Total | 83 | 53 | 63 |

The 199 cases span nine declarations and include the two original
upstream calls. SQLSTATE 42883 covers missing helpers, incompatible
fixed arguments and outer type conflicts. SQLSTATE 42P10 covers
out-of-range sort positions. Thirteen further controls preserve
deferral under registry, path, caller and invocation conflicts.
