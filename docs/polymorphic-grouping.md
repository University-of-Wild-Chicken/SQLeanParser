# GROUP BY and HAVING over polymorphic function results

An installed SQL or PL/pgSQL function in FROM can supply the row
descriptor for flat grouping. For example, install this function.

```sql
CREATE FUNCTION f(a anyelement) RETURNS anyelement
LANGUAGE SQL AS 'SELECT $1';
```

Give the checker a caller in the schema document.

```json
{"tables":[],"routineNamedCall":"SELECT a AS k FROM public.f(1) WITH ORDINALITY AS t(a,k) GROUP BY k"}
```

Here `GROUP BY k` groups by the input ordinality. The projected `a`
remains ungrouped and PostgreSQL rejects the caller with `42803`.
Changing the tail to `GROUP BY 1 ORDER BY k` groups and sorts by
the projected value. `ORDER BY` prefers the output label. With
`GROUP BY 1 HAVING k IS NULL`, the predicate again refers to the
input ordinality and triggers `42803`.

## What the checker establishes

The [Lean contract](../SQLean/RoutineContract/RangeGrouping.lean)
uses one namespace and one target list for the [projection](polymorphic-projection.md),
[ordering](polymorphic-order.md), grouping and
[DISTINCT ON](polymorphic-distinct-on.md). It supports empty grouping,
parenthesized lists, repeated keys, ALL and DISTINCT on flat lists,
and HAVING without GROUP BY. A bare grouping name falls back to
output labels only if the input has no column by that name. A whole
anonymous record remains distinct from its fields, even with one field.

The `rangeGrouping` report records the stage, any SQLSTATE and the
zero-based key index for a binding failure. Once the lists bind, the
report also includes the full width and zero-based target references
for each list. Hidden targets are appended in first-use order.
For the example above, `groupTargets` is `[1]` and the width is two.

1. Resolve the projection and [WHERE](polymorphic-filters.md).
   Check HAVING in the input namespace before binding ORDER BY,
   GROUP BY and DISTINCT ON, in that order.
2. Check DISTINCT requirements and bind [page bounds](polymorphic-pagination.md).
   Check all visible and hidden expressions and HAVING for ungrouped
   variables. A grouped expression protects the entire matching subtree.
   Grouping by `a IS NULL` permits that test but leaves `a` ungrouped.
3. Enforce the combined 1,664-target limit before executing page bounds
   or demanding a body result. An empty grouping set or HAVING may
   change demand. Competing body failures stay unsupported when the
   checker cannot establish whether the planner or executor enters
   the body.

`Result.correct` characterizes acceptance by existence of a common
binding satisfying the grouping, ordering and width requirements.
`Certificate.agree` proves uniqueness of the stage, failing position
and SQLSTATE. `BoundLists.ref_in_bounds` proves that every key references
an existing target. These results assume the modeled stock operators
and compatible collations. [Aggregate targets](polymorphic-aggregates.md) have a separate
rule for the same input namespace. The checker leaves ROLLUP, CUBE,
explicit GROUPING SETS and unresolved compound expression identities
outside this contract. Row values and the ordering of ties remain external.

## PostgreSQL 16.15 comparison

The [native gate](../scripts/check_polymorphic_grouping_cli.py) checks
original and canonical declarations at both assurance levels. It pins
the calls and native observations, including field descriptions and
returned rows. Each declaration and caller pair counts once. The
prior checkpoint deferred every pair. The functions comprise 100
upstream declarations and five added SQL record examples.

| Function group | Functions | Accepted | Rejected |
| --- | ---: | ---: | ---: |
| SQL with declared results | 80 | 400 | 1,440 |
| PL/pgSQL | 18 | 89 | 312 |
| SQL with anonymous RECORD | 7 | 28 | 120 |
| Total | 105 | 517 | 1,872 |

These installed-function calls are separate from initial-catalog
statement coverage. Additional controls exercise repeated labels,
demand under immutable and volatile routines, grouping over duplicate
and NULL values, error precedence, and hidden targets at the width
limit. See the [Lean examples](../Tests/RangeGrouping.lean).
