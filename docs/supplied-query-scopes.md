# Query scopes with a supplied table list

A query can describe a row through a named table, a derived relation, a
`VALUES` list or an anonymous `ROW` constructor. A table list is enough to
check the following query when it contains a visible `ss(x bigint)`.

```sql
SELECT q.x
FROM (VALUES (1)) a(b),
     LATERAL (SELECT x FROM ss WHERE ss.x = a.b) q;
```

The subquery reads `a.b` from its left sibling and returns `ss.x`. Changing
the supplied `x` type from `bigint` to `integer` changes the public output
descriptor. Nested scalar subqueries and outer joins may make a column
nullable even when the table marks it `NOT NULL`.

The [scope rules](../SQLean/LateralContract/Spec.lean) use one catalog at
every depth. The `namedSource_iff` theorem requires an independent ordinary
table derivation for each named source. The preceding inputs to a join and
the enclosing query levels are separate parameters. A non-lateral derived
table cannot see its siblings. RIGHT and FULL joins disallow a reference
from a lateral right operand to the left input. An unqualified column uses
the nearest visible declaration.

Some queries need no stored relation. For example, with `{"tables":[]}`
the following query returns an integer and a Boolean.

```sql
WITH pair(r) AS (SELECT ROW(1, true))
SELECT (r).* FROM pair;
```

The [record rules](../SQLean/RecordContract.lean) derive the field list from
the constructor or range that produced the record. PostgreSQL clips output
aliases to 63 UTF-8 bytes. In plain projections the checker clips the
top-level labels at a character boundary. When a nested identifier needs
clipping, this derivation defers because the resulting name can collide
with another declaration.

The [supplied-scope checker](../SQLean/SuppliedScopes.lean) applies to
SELECT and EXPLAIN after ordinary checking defers. The schema contains
`tables` and may contain an empty `rawModeVariables` array. A separate
function registry needs its own lookup rules. The contract assumes the
selected built-in signatures, operators and casts retain their stock
meaning. A lexical refutation can establish a forbidden lateral reference,
excess aliases, duplicate range alias, same-level LIMIT or OFFSET reference,
or an unqualified star without a local source. It cannot use the initial
catalog to rule out a function, table or field. In particular, a missing
record field may resolve through PostgreSQL's function notation.

The [PostgreSQL comparison](../scripts/check_supplied_scopes_cli.py) checks
46 upstream statements and 42 scope probes. Four more cases vary the table
descriptor, and four check long ASCII and multibyte aliases. It checks both
spellings and both assurance levels. PostgreSQL Parse and Describe supply
the SQLSTATE or ordered result names and types. The test never executes the
queries. Five controls protect unresolved inputs, including two nested
aliases whose first 63 bytes are identical. A sixth checks a
[missing table in a lateral subquery](select-dependencies.md) under
complete relation coverage.
