# Polymorphic SQL calls in a view definition

PostgreSQL's [dfview regression](../fixtures/statement_families/sources/postgres/src/test/regress/sql/polymorphism.sql#L988)
calls [dfunc](../fixtures/statement_families/sources/postgres/src/test/regress/sql/polymorphism.sql#L934)
twice over the same row. The arguments of the second call appear in a
different order.

```sql
CREATE VIEW dfview AS
   SELECT q1, q2,
     dfunc(q1,q2, flag := q1>q2) as c3,
     dfunc(q1, flag := q1<q2, b := q2) as c4
     FROM int8_tbl;
```

Pass this statement to `sqlean --postgres-typed --schema view.json`
with the following catalog in `view.json`.

```json
{
  "tables": [{
    "name": "int8_tbl", "schema": "public", "exposeUnqualified": true,
    "columns": [
      {"name":"q1","type":"bigint","nullable":true},
      {"name":"q2","type":"bigint","nullable":true}
    ]
  }],
  "routineRegistry": {
    "searchPath": ["public"],
    "definitions": [
      "CREATE FUNCTION public.dfunc(a anyelement, b anyelement DEFAULT NULL, flag bool DEFAULT true) RETURNS anyelement LANGUAGE SQL AS $$ SELECT CASE WHEN $3 THEN $1 ELSE $2 END $$"
    ]
  }
}
```

The returned `viewColumns` are four nullable bigint attributes. The
`polymorphicView.calls` entries identify the two targets, the one-based
parameter positions in written order, and the concrete types in
declaration order.

```json
[
  {"target":3,"positions":[1,2,3],"parameterTypes":["bigint","bigint","boolean"],"stage":"body"},
  {"target":4,"positions":[1,3,2],"parameterTypes":["bigint","bigint","boolean"],"stage":"body"}
]
```

The same check is available when the SQL input is the function declaration.
Add the complete view statement as `routineNamedCall` to the schema file.
The registry must agree with the installed function. The resulting
`polymorphicView` describes the invocation in the view, separately from
the declaration's creation report.

## Static checks

The [Lean checker](../SQLean/RoutineContract/PolymorphicViewCalls.lean)
uses the following steps.

1. Verify the ordinary table inventory, the fresh public name and the
   single installed public SQL function. For direct view input, require
   the rendered command to parse to the original typed tree.
2. Type each field and every call's supplied arguments over the original
   table using the SELECT contract. Check that named arguments form a
   suffix with distinct names. Resolve them against parameter names and
   place the supplied types in declaration order. Omitted slots need a
   Boolean default or a polymorphic NULL default.
3. Resolve the polymorphic families for each call independently. Require
   an exact match for each supplied type after dropping argument type
   modifiers. Check the specialized routine body using the same parameter
   types and derive the output collation from the operands.
4. Bind sort positions against the original projection and then apply
   view aliases. A view can rename two identical target labels to
   distinct attribute names. Excess aliases fail with 42601, repeated
   stored names with 42701 and out-of-range sort positions with 42P10.
   A bad argument order fails with 42601. An unresolved call fails with
   42883.

`Layout.determined` and `Invocation.unique` prove uniqueness of the
argument placement and specialization within a binding. `Decision.accepts`
characterizes successful selection, sorting and view columns on the
checked slots. `Checked.created` relates each original target to its
typed result and proves that the new view inventory satisfies the
namespace and stored descriptor contract.

The profile covers a plain permanent view over one ordinary public table,
a single scalar SQL function with input parameters, and a projection of
columns and function applications. Operands include column references,
bounded integer and Boolean literals and supported binary expressions.
Sort keys can refer to output positions and unambiguous labels. The
supplied catalog closes the public relation names and the installed
function. Assume the stock catalog precedes public, no hidden temporary
objects or conflicting standalone types, sufficient privileges and no
additional casts or operators. Other paths can still decide a statement
outside this profile. The proof does not establish row values, future
execution success or automatic updatability.

## Matched PostgreSQL 16.15 replay

The [replay](../scripts/check_polymorphic_view_calls_cli.py) checks 321
view definitions with 23 distinct upstream routine declarations. One view
is the unchanged upstream command above. The other 320 exercise argument
order, omitted defaults, type conflicts, multiple calls and output naming.
The preceding executable deferred all 321 both as view statements and as
calls supplied with the function declaration. Each pair counts once.

| PostgreSQL result | Pairs |
| --- | ---: |
| Created | 213 |
| 42883 | 70 |
| 42601 | 30 |
| 42701 | 5 |
| 42P10 | 3 |

The replay compares original and canonical SQL, both assurance levels and
the public typed parser. It reads 496 attributes from `pg_attribute` and
284 calls from the view rules in `pg_rewrite`. For each call it checks
the original target number and the type and stored parameter number of
each written argument. Seventy-one views contain two calls. It also checks
the sort positions of 210 ordered views. The rule reader is limited to
the pinned PostgreSQL 16.15 tree format and the reviewed argument grammar.
Fourteen separate controls with missing or unsupported evidence stay open.

```sh
python3 scripts/check_polymorphic_view_calls_cli.py --binary "$BEFORE" --local-bin "$PG_BIN" --baseline
python3 scripts/check_polymorphic_view_calls_cli.py --binary "$AFTER" --local-bin "$PG_BIN"
```
