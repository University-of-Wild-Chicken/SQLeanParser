# Independent polymorphic calls in a SELECT list

The first example in PostgreSQL's
[polymorphism.sql](../fixtures/statement_families/sources/postgres/src/test/regress/sql/polymorphism.sql#L6)
binds one declaration twice.

```sql
create function polyf(x anyelement) returns anyelement as $$
  select x + 1
$$ language sql;

select polyf(42) as int, polyf(4.5) as num;
```

Give the parser the CREATE statement and supply this invocation context
in the schema file.

```json
{
  "tables": [],
  "routineRegistry": {
    "searchPath": ["public"],
    "definitions": [
      "CREATE FUNCTION public.polyf(x anyelement) RETURNS anyelement AS $$ SELECT x + 1 $$ LANGUAGE sql"
    ]
  },
  "routineNamedCall": "select polyf(42) as int, polyf(4.5) as num;"
}
```

The [registry](polymorphic-search-path.md) identifies the only installed
user routine. Stock `pg_catalog` precedes `public`. The first invocation
specializes the body at `integer` and produces column `int`. The second
specializes it at `numeric` and produces column `num`. A caller using
`public.polyf` throughout can omit the registry under the existing
[qualified target](polymorphic-targets.md) assumptions.

## Static rule

The [checker](../SQLean/RoutineContract/TargetList.lean) admits a plain
SELECT with two through 1,664 positional applications of the same
polymorphic SQL function. The whole caller passes the PostgreSQL grammar
and reduction checks. Each isolated target must parse back to the same
typed SELECT item. Its declaration, lookup, argument types, defaults,
null flags and specialized output are checked independently. Each
composite result occupies one column. Repeated labels and repeated
applications preserve their original positions.

All targets must bind before any body is needed. For this declaration,
`SELECT polyf(TRUE), polyf(NULL)` fails with 42804. The second target has
no determining input type. In `SELECT polyf(TRUE), polyf(2)` both inputs
have known types. The Boolean body lacks an addition operator and fails
with 42883. A strict null input can skip its own application while
another still needs a checked body.

The JSON `targetList.stage` identifies argument analysis or body checking.
Its ordered `targets` include `namedCall`, the selected column when bound,
and any registry or input conversion evidence. For a bound slot
`strictSkip` describes its null-input action if invoked. The checker
makes no claim about result values, row counts or planner evaluation
order. Two failing bodies, an unresolved body with no earlier argument
error, additional clauses, unrelated expressions, anonymous record
returns, named or variadic arguments and incomplete lookup evidence
remain outside this rule.

The Lean theorem `priority` gives the first argument diagnostic precedence.
`Batch.atPosition` proves that every position in a successful caller has
a matching binding at the same index. Its null-input action either skips
the application or the body has a routine certificate at that position's
own concrete input types.

## Paired PostgreSQL 16.15 replay

[The differential check](../scripts/check_polymorphic_target_list_cli.py)
uses the original and canonical CREATE statements at both assurance
levels. It installs each definition in a separate rollback transaction,
then compares the native SQLSTATE or ordered result labels and types.
It pins the input digest and native observations, including successful
rows. Baseline mode requires a deferred answer on all 168 callers.

| Population across 74 distinct declarations | Calls | Success | 22P02 | 42804 | 42883 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original two-target calls in polymorphism.sql | 10 | 5 | 0 | 0 | 5 |
| Generated error ordering, conversion and repetition cases | 10 | 2 | 2 | 2 | 4 |
| Two type vectors, duplicate aliases and a typed NULL | 74 | 74 | 0 | 0 | 0 |
| Empty middle argument list | 74 | 1 | 0 | 0 | 73 |
| Total | 168 | 82 | 2 | 2 | 82 |

Five original calls refer to `float8range`, which is absent in this
isolated installation. The [nested lookup check](../SQLean/RoutineContract/InputCalls.lean)
examines the first argument, including a call inside `multirange(...)`,
before the outer candidate. With the [installed numeric range](polymorphic-numeric-ranges.md)
from the regression setup, all five callers succeed. In the last group
only `dfunc` supplies a default for its entire input list.

These are decisions for concrete caller contexts. A polymorphic
definition supplied without the caller still needs its invocation types.
