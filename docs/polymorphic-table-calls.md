# Polymorphic SQL calls with table columns and stock functions

PostgreSQL's [collation tests](../fixtures/statement_families/sources/postgres/src/test/regress/sql/collate.sql#L193)
pass a table column to a polymorphic identity function and order by the
result. The expression gets its type and collation from the caller.

```sql
CREATE FUNCTION dup (anyelement) RETURNS anyelement
    AS 'select $1' LANGUAGE sql;

SELECT a, dup(b) FROM collate_test1 ORDER BY 2;
```

Give the parser the CREATE statement. Supply the SELECT in the schema
file with the table and the complete installed user routine registry.

```json
{
  "tables": [
    {
      "name": "collate_test1",
      "schema": "public",
      "exposeUnqualified": true,
      "columns": [
        {"name": "a", "type": "integer", "nullable": true},
        {"name": "b", "type": "text", "nullable": false}
      ],
      "columnCollations": [{"column": "b", "collation": "C"}]
    }
  ],
  "routineRegistry": {
    "searchPath": ["public"],
    "definitions": [
      "CREATE FUNCTION public.dup(anyelement) RETURNS anyelement AS 'select $1' LANGUAGE sql"
    ]
  },
  "routineNamedCall": "SELECT a, dup(b) FROM collate_test1 ORDER BY 2;"
}
```

The `tableCall` report places the text result at position two with
collation `C`. The sort key is position two in the original output.
A separate `routineInvocationTypes` vector conflicts with this evidence.
Supplying both leaves the caller unsupported. Previously a nonempty
catalog could cause the vector alone to decide the body.

## Static rules

[TableCalls](../SQLean/RoutineContract/TableCalls.lean) checks the full
query grammar before deriving a SELECT of the arguments and other
projected columns over the same table. This supplies the types for
candidate resolution without selecting a sample row. The public
[registry](polymorphic-search-path.md) must contain exactly the declared
function. A successful call needs an exact concrete binding, one scalar
result, determinate input collation, resolvable sort keys and a routine
certificate at the inferred types. The rule covers columns, typed
integer and Boolean literals and supported binary expressions. It can
use positional or unique output-label ordering.

`Row.arity` relates the input vector to the written argument count.
`Row.position` preserves the original target position.
`Specialized.unique` proves the projected column is unique for that row.
`Outcome.accepted` extracts the body certificate and sort evidence from
a successful decision. Row counts, actual values, null-dependent
execution, arithmetic overflow and locale-specific sort order remain
external. Defaults, variadic table calls, nested user helpers, multiple
call targets over a table, predicates and joins require further rules.

With an empty table list the checker can use PostgreSQL's stock relation
descriptors. Two [upstream calls](../fixtures/statement_families/sources/postgres/src/test/regress/sql/polymorphism.sql#L23)
read `pg_statistic.stavalues1`. Its pseudo-type `anyarray` supplies no
element OID. Returning `anyelement` fails during type resolution with
42804. The scalar SQL identity returning `anyarray` reaches planner
inlining and fails with 42P13. The latter rule requires the ordinary
unmodified SQL function and stock planner context.

[StockCall](../SQLean/RoutineContract/StockCall.lean) handles two additional
forms with a singleton public registry and empty table list. A stock
`pg_typeof` wrapper returns `regtype` and reports the selected function's
concrete result type. The built-in `concat(VARIADIC "any")` shares a
name with [the public variadic function](../fixtures/statement_families/sources/postgres/src/test/regress/sql/polymorphism.sql#L678).
For ordinary arguments, a leading text value gives the public function
an exact match. A bare string favors the string category over the
pseudo-type. With explicit VARIADIC the two supplied positions exclude
the unary stock signature. The checker independently requires a
successful binding, argument conversions and body certificate.
`Checked.admitted` proves the binding has no outstanding issue and has
checked its conversions. Other stock name collisions remain outside
this rule.

## PostgreSQL 16.15 comparison

[The paired check](../scripts/check_polymorphic_table_calls_cli.py)
requires the baseline to defer all 180 caller contexts. Each replay
checks the original and canonical declaration at both assurance levels.
The table metadata comes from live relation attributes. A temporary view
independently exposes result collation identities. A private locale
directory supplies UTF-8 en_US and sv_SE through localedef, and the
isolated server supplies the ICU identities. The host locale archive
stays unchanged. The overload probes compare native unqualified calls
with both the public and stock alternatives.

| Caller population across 14 distinct declarations | Success | Refusal | Total |
| --- | ---: | ---: | ---: |
| Original table queries | 9 | 2 | 11 |
| Original stock interaction queries | 5 | 0 | 5 |
| Generated table queries | 67 | 79 | 146 |
| Generated stock interaction queries | 18 | 0 | 18 |
| Total | 99 | 81 | 180 |

The 81 refusals comprise ten 42804, eighteen 42883, forty-three 42P10
and ten 42P13 results. The counts describe concrete callers. They leave
definitions without invocation evidence open. For callers that depend
on `bleat` or `dblink_get_connections`, see the [installed helper
contract](polymorphic-helper-calls.md).
