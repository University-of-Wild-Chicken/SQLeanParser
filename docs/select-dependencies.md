# Required relations during SELECT analysis

The `sqlean-pg16-select-dependencies-v0.1` profile can rule out a SELECT
when a required relation is absent. It runs after the existing declarative
contracts defer. Consider this input with an explicit `{"tables":[]}`
snapshot.

```sql
SELECT * FROM unnest((SELECT array_agg(x ORDER BY x) FROM t));
```

The aggregate subquery needs a range entry for `t`. Its absence rules out
successful analysis independently of the array type or the selected
overload of `unnest`. The result is `invalid` at the contract tier and
`rejected` at the checked tier. Both reports give
`select.missing_relation` and `staticContract.missingRelation = ["t"]`.

A direct cast of an unknown string literal can require a lookup too.

```sql
SELECT 1 WHERE false AND 'public.t'::pg_catalog.regclass IS NULL;
```

PostgreSQL transforms both operands during analysis. With the stock
`regclass` type and input function, the cast needs the relation even if
the predicate can never be true. The report gives `select.missing_regclass`
and the path `["public","t"]`. An earlier PostgreSQL error can determine
the SQLSTATE in either example.

## What the snapshot means

The compact profile accepts a table list with an optional empty
`rawModeVariables` list. The tables, their named key indexes and the
PostgreSQL 16.15 stock names must cover every relation that could supply
the name in the requested schema or on the effective path. This includes
temporary objects, views, sequences and foreign tables. The lookup assumes
a standalone statement, stable bindings and no intervening hooks or
ephemeral named relations. A represented name leaves further checks to
the other profiles. Omitting the schema file selects separate initial
catalog semantics.

Literal checks additionally assume that the cast name resolves to
`pg_catalog.regclass` with the stock input function. For example, a user
enum called `alt.regclass` can accept the label `t` without any such
relation when `alt` precedes `pg_catalog`. Supply a
[type catalog](catalog-casts.md) to model that case. The compact rule
only follows ordinary lowercase unquoted identifiers, optionally with
one schema component. Numeric OID strings, quoted names, computed text,
array casts and implicit routine conversions need other input rules.

## Lean judgments

The [independent specification](../SQLean/SelectContract/Dependencies.lean)
defines mandatory analysis steps between typed query, SELECT, range and
expression nodes. A `Bound` derivation supplies local bindings and a
derivation for each mandatory child. A successful ordinary table read
supplies the range proof. Every nominal projection certificate entails
the corresponding query derivation, including array and parameter inputs.

The [checker](../SQLean/SelectContract/DependencyLookup.lean) follows these
edges through set branches, joined and derived ranges, lateral subqueries,
function arguments, projections and selected predicates. It never enters
a WITH scope or unwraps a database qualifier. Ordinary source lookup uses
the empty CTE environment. For the literal rule the proof inverts
`NominalContract.InputValid` to recover the actual relation identity
and its searched namespace. Each returned refutation rules out a binding
derivation for every catalog satisfying the reported premises. Failure to
find a witness preserves the previous result.

## PostgreSQL 16.15 comparison

The [replay gate](../scripts/check_select_dependencies_cli.py) checks 211
selected upstream queries under the explicit empty table snapshot. Of
those, 78 gained a range refutation and 88 gained a literal refutation.
At that checkpoint the other 45 retained their prior reports. The later
[SELECT inputs profile](select-inputs.md) resolves eight WITH cases among
those 45. The [recursive dependencies](required-calls.md) resolve
three more. [Recursive collation and write requirements](select-requirements.md)
resolve another three. The gate checks the remaining 31, replays 34 with
`--before-select-requirements`, 37 with `--before-required-calls` and all 45 with
`--before-inputs`. All 166 original conversions were
previously unsupported at the declarative tier. The checked tier had
already rejected 163 on other grounds and deferred three.

The gate checks original and canonical SQL at both tiers. Extended-protocol
Parse on a private PostgreSQL instance rejected 163 with `42P01` and
three with `42883`. The server never executes those queries. Additional
controls introduce the missing table, shadow the cast type, supply a
named key index and exercise CTE and incomplete-catalog boundaries.
