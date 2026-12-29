# Polymorphic SQL bodies with arrays and ranges

A SQL body can read an array before a particular caller's rank, lower
bounds or element type are known. Consider this example.

```sql
CREATE FUNCTION unnest2(anyarray) RETURNS SETOF anyelement AS $$
  SELECT $1[i][j]
  FROM generate_subscripts($1, 1) g1(i),
       generate_subscripts($1, 2) g2(j)
$$ LANGUAGE sql IMMUTABLE;
```

The two generators select a row for each pair of indices on the first
two axes. The result depends on the actual array rank.

| Input | Unordered output |
| --- | --- |
| A NULL array, an empty array or a vector | No rows |
| `'[2:3][-1:0]={{1,NULL},{4,4}}'::int[]` | 1, NULL, 4, 4 |
| `ARRAY[[[8,9]],[[6,7]]]` | Two NULLs |

The third input has two possible index pairs. Each two-index read of a
three-dimensional array yields NULL. Incorrectly flattening this array
would produce four non-NULL values.

## The body decision

With `{"tables":[]}` the contract tier returns `valid` and the executable
tier returns `checked`. Both report the same `polymorphicContainers` object.
For the definition above this is

```json
{
  "scope": "all-admissible-frames",
  "inputs": ["anyarray"],
  "outputs": ["anyelement"],
  "operations": [["matrix", 1]],
  "scanDimensions": 2,
  "setReturning": true,
  "procedure": false,
  "strict": false
}
```

Input positions start at one and count IN, INOUT and packed VARIADIC
slots. A zero `scanDimensions` denotes a SELECT without a generator.
The nested `invocationAssurance` retains the unresolved caller and the
entire previous conditional contract. Supplying an actual argument
vector selects the existing concrete checker. Registration and specific
calls under the initial database retain their separate judgments.

The [Lean certificate](../SQLean/RoutineContract/SQLPolymorphicContainers.lean)
checks the quoted SELECT against both the declaration and its original
polymorphic obligation. It admits the following cases.

* A single row may include scalar array constructors, one-index reads,
  range and multirange endpoints, a range embedded as a multirange or
  the hull of a multirange. It can include input cells and text
  literals alongside these operations. SQL NULL, empty ranges and
  missing bounds stay distinct. An unbounded endpoint becomes a NULL
  cell even when it appears inside a non-NULL array.
* A set-returning SELECT may read a cell using one or two generated
  indices. The generators must use the same numbered array input and
  the exact axes in order. For each axis the checker accepts
  `generate_subscripts` or a unit-step `generate_series` from
  `array_lower` to `array_upper`. The query has no predicates, limit
  or sorting. The result is an unordered collection with multiplicities.

`Storage.generatedPair` relates actual SQL coordinates to row-major
storage. `Storage.missing`, `Storage.complete` and `Storage.partialRank`
cover missing axes, exact rank and excess axes. `constructed` relates
each array position to the corresponding source expression, including
NULL cells. `Single.typed` proves existence and uniqueness of the
single row. `Scan.typed` proves the column type and row count for every
permutation of the generated rows. `Certificate.resultTypes` connects
both cases to the caller's symbolic result descriptor for each legal
binding. `Frame.hasNull` and `Certificate.entry` connect actual input
cells to strict function entry. A procedure always enters the body.

The rule assumes an installed routine, successful argument resolution,
coercion, packing and SQL entry type checks, stock operators, compatible
collations and representable sizes and bounds. The modeled families
have scalar elements with array types and linked, normalized stock
ranges and multiranges when present. For example, an integer array
cannot bind as the element of a result requiring an array of that type.
PostgreSQL can reject this caller with `42704` before entry.
Rank-sensitive append and concatenation, element output hooks, arithmetic,
aggregates and caller-defined record descriptors remain outside this rule.
An append can raise `22000` on a two-dimensional argument.

## PostgreSQL 16.15 comparison

The [comparison gate](../scripts/check_sql_polymorphic_containers_cli.py)
lists the 31 zero-based source indices in `CONTAINERS`, including
repeated declarations. Of these, 28 produce a single row and three
generate a set of subscripts. It checks both assurance levels, source
and canonical SQL digests, typed trees, operation tokens, the unresolved
caller and the original initial-profile reports. On each spelling the
native comparison checks 163 successful calls by output type OID and
wire cells, and three refused callers by SQLSTATE. Fifteen controls
cover unsupported syntax and contexts, the constructor boundary and
an explicitly supplied invocation.

```sh
python3 scripts/check_sql_polymorphic_containers_cli.py --local-bin /path/to/postgresql-16.15/bin
```

Add `--baseline --binary /path/to/prior` to verify the previous
unsupported results. The [full SQL replay](sql-declaration-exclusions.md)
checks all 434 source occurrences under the same table assumptions.
These 31 decisions, the [21 projections](sql-polymorphic-projection.md),
[22 operator profiles](sql-polymorphic-operators.md) and
[16 further bodies](sql-polymorphic-frames.md) account for all 90
polymorphic bodies. Their specific caller obligations are preserved.
