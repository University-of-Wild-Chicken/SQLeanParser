# Aggregate targets over polymorphic functions

A schema with a `routineNamedCall` supplies a caller for an installed
SQL or PL/pgSQL function. For example, take the declaration

```sql
CREATE FUNCTION f(a anyelement) RETURNS anyelement
LANGUAGE SQL AS 'SELECT $1';
```

and the schema

```json
{"tables":[],"routineNamedCall":"SELECT a, count(*) FILTER (WHERE k IS NOT NULL) AS n FROM public.f(1) WITH ORDINALITY AS t(a,k) GROUP BY a"}
```

The range supplies an integer and a bigint ordinality. The
`rangeAggregate` field reports an integer named `a` and a non-null
bigint named `n`. Target 0 supplies the grouping key. Target 1 is an
aggregate, so the reference to `k` inside its FILTER need not be grouped.
Changing the key to `GROUP BY n` fails with 42803 because the requested
output label denotes an aggregate.

## Binding and evidence

The [Lean rules](../SQLean/RoutineContract/RangeAggregates.lean) check
each target in order. Within a call, the argument binds before the
FILTER predicate. The check for a Boolean predicate precedes aggregate
overload lookup. For example, `sum(a IS NULL) FILTER (WHERE k)` fails
with 42804 for the bigint predicate. A Boolean filter instead reveals
42883 because the stock catalog lacks a Boolean sum.

* COUNT, SUM, AVG, MIN and MAX use the scalar signature table. COUNT
  yields a non-null bigint. The others admit NULL for empty input.
  DISTINCT arguments require a modeled ordering operator. The absence
  of a scalar signature proves refusal only for a closed family, such
  as SUM over Boolean, text or array arguments.
* Flat GROUP BY keys share [the grouping lookup rules](polymorphic-grouping.md).
  A matching input takes priority over an output alias. The first invalid
  key is reported before ungrouped targets. The width limit includes
  hidden grouping targets. Target and key indexes start at zero.
* FILTER can suppress an aggregate's input after a function row has
  been requested. A false FILTER alone cannot justify skipping the
  body. A caller with an incompatible record descriptor may still
  encounter an earlier binding failure in the aggregate list.

`Result.correct` characterizes successful binding by the existence of
a typed target list with legal grouping keys, coverage of all ordinary
outputs and the target width bound. `Certificate.agree` gives unique
outcomes including the failing stage, index and SQLSTATE.
`group_ref_in_bounds` proves every bound grouping reference points
inside the expanded target list. See the [Lean examples](../Tests/RangeAggregates.lean).

The aggregate rule assumes one installed function, stock signatures,
casts, comparisons and collations. The checker leaves additional WHERE,
HAVING, ordering, pagination and query-level DISTINCT outside this rule.
It derives the result descriptor and invocation status. Aggregate
values, transition-state overflow and resource failures remain external.

## PostgreSQL 16.15 comparison

The [native replay](../scripts/check_polymorphic_aggregates_cli.py)
checks the 100 upstream declarations and five SQL record examples used
for flat grouping. Each declaration and caller pair counts once across
both renderings and assurance levels. Revision `62c9b294` deferred every
pair. The summaries include failures during binding, body execution
and row transfer. These results depend on installed functions and
supplied callers and leave initial catalog coverage unchanged.

| Function outputs | Functions | Accepted | Rejected |
| --- | ---: | ---: | ---: |
| SQL with declared results | 80 | 880 | 1,360 |
| PL/pgSQL | 18 | 187 | 295 |
| SQL with anonymous RECORD | 7 | 56 | 93 |
| Total | 105 | 1,123 | 1,748 |

Fifteen further controls check error priority, projections, output
labels, positions and callers that must stay unresolved. The replay
compares native rows as a multiset for queries without ORDER BY.
