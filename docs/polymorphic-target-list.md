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

## Checking a standalone query

To check the SELECT itself, keep only `tables` and `routineRegistry`
from the example schema. The input SQL provides the caller. Use an
empty list of tables and a schema-qualified stored definition. The
[installed routine checker](../SQLean/RoutineContract/RegisteredTargets.lean)
verifies the stored program, requires one matching definition and
checks lookup separately at each position. Its `Decision.atPosition`
theorem connects the item, binding, visible definition and output
column at that index. A registry may contain unrelated names.

If a CREATE statement has both a caller and a language snapshot, the
checker requires body checking to be enabled, matching typed programs,
and registration of both definitions in the same initial state.
`Registration.identity` proves agreement on identity, result type
and strictness. A supplied caller cannot override a registration error.

See the [PostgreSQL 16.15 replay](corpus/typed-coverage-v0.37/2026-12-29-polymorphic-callers/README.md)
for standalone calls, record results and the separate declaration tests.

## Standalone targets over installed functions

The [target replay](corpus/typed-coverage-v0.37/2026-12-29-installed-targets/README.md)
uses matching qualified and unqualified calls. It checks the selected
namespace as well as binding and result columns. For supported built-in
and installed signatures, the [overload rule](../SQLean/RoutineContract/RegisteredOverload.lean)
distinguishes no match, a stock function and the supplied definition.
`Outcome.publicBody` connects a successful installed selection to its
specialized body. Explicit qualification bypasses this competition.

For a call on a single derived VALUES table, the
[VALUES rule](../SQLean/RoutineContract/RegisteredValues.lean) uses
`Frame.row` to connect each row's null flags to the common argument
types. `Body.reached` supplies the body check for an entered row.
A strict scalar SQL function can still require inlining checks before
any row executes. The [EXPLAIN rule](../SQLean/RoutineContract/RegisteredExplain.lean)
checks the child binding before options and checks SQL inlining only
after the options pass. `Decision.output` fixes the plan descriptor.

## Standalone functions in FROM

The [range checker](../SQLean/RoutineContract/RegisteredRange.lean)
uses the installed program to resolve a single function in FROM.
The [clause checker](../SQLean/RoutineContract/RangeClauses.lean)
retains the typed query and the same visible namespace throughout.
`Plan.projected` relates visible columns to the original targets even
when sorting adds hidden columns. `Plan.grouped` connects aggregate
targets to their grouping keys. `Valid.unique` fixes the output columns
for a bound call. `Valid.entered` supplies the body certificate when
the query needs the call and the null-input rule enters the body.

The [installed query replay](corpus/typed-coverage-v0.37/2026-12-29-installed-queries/README.md)
checks how a binding error, a skipped call and a reached body error
affect the same query. These rules are separate from SELECT-list calls.

## Static rule

The [checker](../SQLean/RoutineContract/TargetList.lean) admits a plain
SELECT with up to 1,664 applications of the same polymorphic SQL
or supported PL/pgSQL function. Standalone checks also accept a
single target. Expanded variadic arguments, named record calls and
PL/pgSQL OUT fields use this single-target rule. The multi-target
rule keeps its narrower restrictions on call forms and failure order.
A declaration has its own checker for single applications.
The whole caller passes the PostgreSQL grammar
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
order. For PL/pgSQL, the checker records the entry or strict bypass
of each bound application. Competing body failures stay open unless
every target is the identical registered expression and yields the
same missing-relation diagnostic. An unresolved body with no earlier
argument error, additional clauses, unrelated expressions and incomplete
lookup evidence remain outside this rule. Functions in FROM and
anonymous record results use a separate descriptor check.

The Lean theorem `priority` gives the first argument diagnostic precedence.
`Projection.atPosition` proves that every position in a successful caller has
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
