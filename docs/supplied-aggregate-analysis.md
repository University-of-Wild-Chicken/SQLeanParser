# Grouping, aggregate levels and built-in signatures with supplied tables

A supplied table list describes the visible tables and their columns.
For calls to selected built-ins, this profile also assumes the stock
PostgreSQL 16.15 candidates at the written arity, without competing visible
overloads. The [checker](../SQLean/SuppliedAnalysis.lean) reports these
conditions with the result. Its inputs are `tables` and optionally
`rawModeVariables` set to an empty list. A schema containing a routine
registry requires separate lookup evidence.

## Which query owns an expression

For a table `src(x integer NOT NULL, y integer NOT NULL)`, the first
query below returns a nullable integer and a non-null integer mask.
The second can read a grouping key from its parent. In the third,
the local `v.x` hides the grouped outer `x`. PostgreSQL rejects it
with `42803`.

```sql
SELECT x, GROUPING(x) FROM src GROUP BY ROLLUP(x);
SELECT (SELECT GROUPING(x)) FROM src GROUP BY CUBE(x);
SELECT (SELECT GROUPING(x) FROM (VALUES (1)) v(x)) FROM src GROUP BY x;
```

The [grouping rules](../SQLean/GroupingContract.lean) retain one typed
source per query level. `FrameValidIn.source` requires a source derivation
in the supplied catalog. A key omitted by a grouping set can yield NULL.
A system attribute such as `ctid` can hide an outer key or take precedence
over an alias. The checker defers these bindings and ambiguous alias
references, including conflicts with implicit output names.
The mask itself is a non-null integer. A scalar subquery can yield NULL
when it returns no rows.

The [aggregate rules](../SQLean/OrderedAggregateContract.lean) locate the
nearest variable in the arguments and FILTER. A subquery's WHERE condition
does not determine aggregate ownership. Ordered-set direct arguments
must respect the level selected by the sorted arguments.
`LinkIn.source` connects the inner source to the supplied tables.
For example, changing `src.x` from integer to bigint changes the result
below from an array of bigint to an array of numeric.

```sql
SELECT ARRAY(SELECT SUM(x) FROM src) FROM (VALUES (1)) z(a);
```

[Projections over aggregates](../SQLean/AggregateProjection.lean)
resolve keys and aggregate inputs against the original source, then
type the final expressions against the grouped columns. The closed
entry points in all three modules specialize the table list to `[]`.

## Function calls

The positional lookup uses the [pg_proc inventory](../SQLean/InitialCatalog/FunctionInventory.lean).
The [inventory check](../scripts/check_initial_functions_cli.py) counts
all candidates before excluding unsupported types and routine kinds.
The checker requires a single matching signature after considering
defaults and variadic arguments. It then checks argument coercions and
the projected columns, including OUT fields, aliases and ordinality.
`Binding.onlyCandidate` proves that every candidate at that name and
arity has the reported procedure OID and set-returning flag.

For example, `SELECT pg_current_wal_lsn()` has type `pg_lsn` in the
stock namespace. If `public` precedes `pg_catalog` on the search path,
a user function of the same name and arity can return integer instead.
The unqualified result depends on the stated namespace assumption.
Failure to find a stock candidate cannot rule out a user routine.

## Reproduction

The [native comparison](../scripts/check_supplied_analysis_cli.py) pins
305 previously deferred source queries by location and SQL digest.
PostgreSQL describes 301 and rejects four, two with `42803` and two with
`42809`. Of the 301, 264 use 94 built-in procedure OIDs. The other 37
use grouping or aggregate projections, including five EXPLAIN statements.
The comparison checks both SQL spellings and both assurance tiers.
It uses Parse and Describe without executing the upstream queries.
It also checks eleven queries on each of two table descriptors, thirteen
unresolved bindings on each, five function lookup boundaries, a
shadowing example and a separate registry control.

```sh
python3 scripts/check_supplied_analysis_cli.py --local-bin "$PG_BIN"
python3 scripts/check_supplied_analysis_cli.py --local-bin "$PG_BIN" --baseline --binary "$PRIOR"
```
