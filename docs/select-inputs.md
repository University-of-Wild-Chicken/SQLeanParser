# SELECT inputs in WITH scopes and function calls

The `sqlean-pg16-select-inputs-v0.1` profile refutes a missing relation
when analysis requires a physical table binding or a `regclass` input.
It follows a declarative deferral. With an explicit `{"tables":[]}`
snapshot, these queries all require a catalog entry for `t`.

```sql
WITH x AS (SELECT 1) SELECT count(*) FROM t LEFT JOIN x ON true;
WITH t AS (SELECT 1) SELECT 't'::regclass;
WITH RECURSIVE d AS (DELETE FROM t USING a), a AS (SELECT 1) SELECT 1;
SELECT setval('t', 1);
```

The CLI reports `invalid` at the contract tier and `rejected` at the checked
tier. The four diagnostics are `select.missing_with_relation`,
`select.missing_with_regclass`, `select.missing_with_target` and
`select.missing_call_relation`, respectively. The report gives
`staticContract.missingRelation` and the external conditions of the
refutation. It makes no claim about the first PostgreSQL error.

## Required assumptions

The compact snapshot uses the [standalone relation assumptions](select-dependencies.md).
Every possible relation in the requested schema or on the effective path
must be represented by the tables, named key indexes or stock names.
This includes temporary objects, foreign tables, sequences, partitions and
views. Analysis assumes stable lookup without hooks or ephemeral named
relations. A represented name prevents a refutation by this lookup.
Omitting the schema file selects separate initial catalog semantics.

The cast rule requires the stock `pg_catalog.regclass` type and input
function. Function calls additionally require that the reported stock
routine be the sole visible candidate at the written name and arity,
with no alternative conversion or call notation. This is a condition
on the environment. A table list alone cannot establish it.

For example, adding a visible `public.setval(text, int)` makes the last
example analyzable without a relation named `t`. Its qualified form
`pg_catalog.setval('t', 1)` still requires the relation. Supplying a
routine registry disables this compact profile.

## Lean judgments

The [specification](../SQLean/SelectContract/ScopedInputs.lean) extends
the required analysis steps with a set of possible CTE captures. Every
definition, including an unused one, contributes a required query.
All sibling names are possible captures throughout the WITH clause, even
for forward references. Overlength CTE names also suppress unqualified
misses because PostgreSQL may clip them. A schema qualification bypasses
CTE capture. String input to `regclass` also uses the physical catalog.
For data-modifying CTEs, a proof of `WithContract.ValidIn` supplies each
binding's body derivation and hence a physical target for every INSERT,
UPDATE or DELETE.

The [checker](../SQLean/SelectContract/ScopedLookup.lean) follows the
mandatory edges through selected sources, projections, subqueries and
predicates. Each witness excludes the corresponding analysis derivation
for every environment satisfying its premises. A failed search leaves
the prior result in place. This is a necessary condition on successful
analysis and does not infer the query's result type.

For a positional call with an unknown string as its first argument, the
checker requires exactly one stock candidate at the supplied arity and
first input OID 2205. It considers explicit `pg_catalog` qualification,
a directly written set-returning range function with named output
columns, or an independently typed integer or boolean literal as the
second argument. The report includes the routine path, procedure OID,
argument OIDs and call context. The unqualified scalar call
`nextval('missing')` remains unsupported. Numeric OID strings, computed
text, mixed-case inputs and explicit user schemas also stay outside this
rule.

## PostgreSQL 16.15 comparison

The [replay gate](../scripts/check_scoped_inputs_cli.py) pins 178 selected
upstream statements with the empty table snapshot. It checks 79 new call
refutations, four writable CTE targets, three physical reads and one cast.
Of the 91 former controls, three gained [recursive decisions](required-calls.md)
and three gained [collation or write refutations](select-requirements.md).
The gate retains exact checks on 85, replays 88 with `--before-select-requirements`
and checks all 91 with `--before-required-calls`. The eight WITH cases also
appear among the original [dependency controls](select-dependencies.md)
and count only once. The checked tier had already rejected 83 on other
grounds and deferred the four writable CTEs.

Both spellings of each of the 87 changed statements go through both CLI
assurance tiers and extended-protocol Parse on a private PostgreSQL
16.15 server. PostgreSQL reports `42P01` for 86 and `42P19` for one
recursive CTE. The server never receives Bind or Execute for those
statements. The gate independently checks each selected signature in
`pg_proc`, exercises a competing overload and rechecks controls after
creating their missing table. Its `--baseline` option verifies the prior
declarative deferrals and original checked reports.
