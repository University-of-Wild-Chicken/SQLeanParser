# Resolving an unqualified polymorphic SQL call

The PostgreSQL regression suite often creates a function, calls it without
a schema name and drops it before testing a different definition. A concrete
caller needs evidence about which declaration is visible. Consider the
following function from [polymorphism.sql](../fixtures/statement_families/sources/postgres/src/test/regress/sql/polymorphism.sql#L1005).

```sql
CREATE FUNCTION anyctest(anycompatible, anycompatible)
RETURNS anycompatible AS $$ SELECT greatest($1, $2) $$ LANGUAGE sql;
```

Supply the complete public routine registry with the caller in the schema
input. The registry stores the same declaration with an explicit schema.

```json
{
  "tables": [],
  "routineRegistry": {
    "searchPath": ["public"],
    "definitions": [
      "CREATE FUNCTION public.anyctest(anycompatible, anycompatible) RETURNS anycompatible AS $$ SELECT greatest($1, $2) $$ LANGUAGE sql"
    ]
  },
  "routineNamedCall": "select x, pg_typeof(x) from anyctest(11, 12.3) x;"
}
```

The search path implicitly begins with the stock `pg_catalog`. PostgreSQL
chooses `numeric` for both arguments. The caller projects `x` as numeric
and `pg_typeof` as non-null regtype. The native query returns `12.3` and
`numeric`. The static contract checks binding, body validity and types.
Returned values and runtime side effects remain external.

## Scope and proof

[SearchPath](../SQLean/RoutineContract/SearchPath.lean) requires a single
matching public installation of the SQL routine. It compares the typed
definition, including argument names, defaults and body. It excludes names
in the stock routine and type inventories, since an unqualified call may
also denote a type conversion. The contract assumes a complete registry
and stock types, operators and casts. Extra overloads, other paths, missing
metadata or unrelated schema fields leave the call deferred.

The original SQL passes the grammar, reduction checks and typed parser.
The resolver qualifies the single SELECT target, function range or CALL.
It can also qualify the stock `pg_typeof` in the target list of a plain
function range query. The qualified SQL must parse back to the transformed
tree. `Witness.visible` proves that the same singleton candidate is visible
under either spelling. `Witness.unique` proves that two successful lookups
in one supplied registry agree on the installation. The `routineLookup`
report gives the effective search path, selected schema, name and qualified
SQL. Existing [argument rules](../SQLean/RoutineContract/NamedArguments.lean)
then check the supplied expressions, bind the signature and specialize the
body for the actual inputs.

The qualified interface also handles several expressions used by these
callers.

* A [range constructor](../SQLean/RoutineContract/NamedLiterals.lean) with
  ordered bounds determines the OID of `multirange(range)` for int4range,
  int8range or numrange. The corresponding type-name call on the same
  range type preserves its identity.
* [Array append](../SQLean/RoutineContract/ValuesArguments.lean) can consume
  `array_append(ARRAY[x], y)` over typed VALUES columns. The constructor
  produces a non-null one-dimensional array even with a null element. The
  rule requires the stock overload for an exact element type.
* [Projection](../SQLean/RoutineContract/RangeProjection.lean) checks the
  operand of `pg_catalog.pg_typeof` in the same namespace as the other
  targets. Grouping, ordering and filtering on this expression remain
  outside this rule.

## Differential replay

The [PostgreSQL 16.15 replay](../scripts/check_polymorphic_search_path_cli.py)
checks 159 original caller occurrences from the regression sources and
29 generated VALUES callers across 84 distinct SQL declarations. Each
definition runs in isolation in both source and canonical spelling. The
replay checks both assurance levels, compares native fields and rows or
SQLSTATE, and verifies that a missing registry still defers representative
unqualified calls. All 188 cases were deferred before the search path rule.

| Caller population | Accepted | Rejected | Deferred |
| --- | ---: | ---: | ---: |
| Original regression callers | 120 | 39 | 0 |
| Supplemental VALUES callers | 29 | 0 | 0 |

Two original caller strings each occur twice under the same definition.
The 188 decisions cover 186 distinct declaration and query pairs. There
are 26 lookup failures (42883), nine unresolved polymorphic types (42804),
one missing record descriptor (42601), two record field mismatches (42P13)
and one invalid string conversion (22P02). The [input checks](polymorphic-input-calls.md)
cover the final 14 original calls in this population. The replay checks
another 39 derived qualified calls
under the existing caller schema without a registry. Those controls were
also deferred before the search path rule and are excluded from the table.

[Lean tests](../Tests/PolymorphicSearchPath.lean) check visibility, name
collisions, range identity, array construction and missing evidence.
