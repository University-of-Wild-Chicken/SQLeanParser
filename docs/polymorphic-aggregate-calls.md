# SQL transition and final functions in PostgreSQL 16 aggregates

The [aggregate matrix in polymorphism.sql](../fixtures/statement_families/sources/postgres/src/test/regress/sql/polymorphism.sql#L216)
uses nine installed SQL functions. Six have polymorphic signatures. A
declaration can bind to a support function before the element type of a
particular call is known.

## Checking an invocation

Use the following schema with `sqlean --assurance contract --schema aggregate.json`
or `sqlean --assurance checked --schema aggregate.json`.

```json
{
  "tables": [{
    "name": "t",
    "columns": [
      {"name":"f1","type":"integer","nullable":true},
      {"name":"f2","type":"integer[]","nullable":true},
      {"name":"f3","type":"text","nullable":true}
    ]
  }],
  "routineRegistry": {
    "searchPath": ["public"],
    "definitions": [
      "CREATE FUNCTION public.tfp(anyarray,anyelement) RETURNS anyarray AS 'select $1 || $2' LANGUAGE SQL",
      "CREATE FUNCTION public.ffp(anyarray) RETURNS anyarray AS 'select $1' LANGUAGE SQL"
    ]
  },
  "aggregateDefinition": "CREATE AGGREGATE myaggp20a(BASETYPE = anyelement, SFUNC = tfp, STYPE = anyarray, FINALFUNC = ffp, INITCOND = '{}')"
}
```

Pass this [regression query](../fixtures/statement_families/sources/postgres/src/test/regress/sql/polymorphism.sql#L539)
as the SQL input.

```sql
select f3, myaggp20a(f1) from t group by f3 order by f3;
```

The `sqlAggregate` evidence retains the declared state `anyarray`. In
`sqlAggregate.bodies`, the transition receives `integer[]` and `integer`,
the final receives `integer[]`, and the aggregate returns `integer[]`.
The result columns are `f3` of type text and `myaggp20a` of type integer array.

To check a support routine as the input statement, add the same complete query
as `routineNamedCall` and supply either selected function declaration. A
different function or a changed body does not qualify. For the independent
creation check, pass the aggregate declaration as SQL, omit
`aggregateDefinition` and `routineNamedCall`, and supply an empty `tables` array
with the registry.

## What each check establishes

[The Lean contract](../SQLean/RoutineContract/PolymorphicAggregateCalls.lean)
distinguishes two phases.

1. Creation checks whether an input can determine the state. It then
   matches the complete transition vector and finally the optional unary
   final function. A single substitution must work for every occurrence
   of `anyelement` and `anyarray` in a signature. In particular, fixed
   `integer[]` and unresolved `anyelement` cannot jointly match
   `(anyarray,anyelement)`. The decision theorem characterizes success by
   the three validity premises.
2. Invocation uses the ordinary SELECT checker to type the grouping key
   and actual inputs. The specialization lemma preserves the matched
   support signatures when the caller supplies integer arguments. The
   body certificates use those same types and check every selected SQL
   function, including any nonpolymorphic partner. The query result
   theorem identifies the aggregate column at its projected position.

The registry represents complete, unambiguous installed definitions in
public, with stock pg_catalog precedence, operators, type names and casts.
The creation judgment assumes a fresh name. Invocation assumes the named
aggregate is already installed. The ordinary table projection records
the visible columns, including the temporary input table used by the
regression. Privileges, hooks, effects, ordering within groups and actual
row values are external.

The fragment covers ordinary star, legacy BASETYPE and positional
aggregate declarations with integer or integer-array states and their
simple polymorphic counterparts. The initial value is zero or an empty
array. The transition and optional unary final preserve the state type.
The invocation fragment uses integer inputs with one aggregate and
optionally a single text column projected, grouped and ordered ascending.
Other specializations, moving or ordered-set aggregates, overloaded
support functions, and unproved bodies stay outside this certificate.

## Differential evidence

Run [the replay](../scripts/check_polymorphic_aggregate_calls_cli.py)
with `--local-bin /path/to/postgresql-16.15/bin`. Add
`--binary /path/to/prior --baseline` to check the previous dispositions.
Each judgment uses both the original and rendered SQL and both assurance levels.
All 103 source statements from the helper declarations through the last
aggregate SELECT are pinned, including the table and eight inserts.
The test replays the source and canonical function, aggregate and query
forms in separate rollback transactions. For accepted declarations it
compares pg_proc and pg_aggregate. At invocation it reads the selected
aggregate and actual argument OIDs from PostgreSQL's stored Aggref,
checks the output descriptor and compares the complete native row results.

| Unchanged input population | Prior behavior | Checked result |
| --- | --- | --- |
| 61 CREATE AGGREGATE statements | Both levels unsupported | 24 created, 18 state failures (42P13), 18 transition and 1 final lookup failures (42883) |
| 26 support routine and caller pairs | Both levels unsupported | 26 checked invocations of six reviewed polymorphic SQL definitions |
| 24 direct SELECT statements | Contract unsupported, executable rejected with expanded.rejected | All 24 accepted with matching columns |

The 26 caller pairs reuse the 24 direct queries. They cover the open
declarations at lines 216, 223, 230, 233, 237 and 241 with 3, 5, 3, 6, 1
and 8 calls respectively. These are contextual results. The declaration-only
population of 90 SQL functions is unchanged.

Eighteen separate controls stay unsupported. Among them, a transition
body returning the scalar second argument passes both native CREATEs
and fails at invocation with 42P13. The certificate withholds a decision
for that body. The native result digest includes the creation outcomes,
actual calls, returned rows and the support-to-caller mapping.
