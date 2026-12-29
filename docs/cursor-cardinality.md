# Cursor row counts and scan direction

A saved [SQL cursor](cursor-contract.md) includes its declaration. That
query can determine whether an absolute move is legal even when the client
does not know how many rows the portal holds.

Consider a forward-only cursor at the end of its result.

```sql
DECLARE c NO SCROLL CURSOR FOR SELECT 1 AS i UNION SELECT 1 AS i;
MOVE ALL FROM c;
FETCH ABSOLUTE 4 FROM c;
```

The union has two input rows. Without comparing their values, the
checker infers one or two rows after duplicate elimination. The end marker is at row 2 or 3.
The request for row 4 can only go forward. It succeeds without returning
a row and leaves the cursor at the end. From that same end marker,
`FETCH ABSOLUTE 2 FROM c` needs a backward scan and fails with 55000.
The bound alone leaves row 3 unresolved. With a supplied `rowCount` of 1
the checker can also decide that request.

## Derivation

The [cardinality model](../SQLean/CursorContract/Spec.lean) translates
the typed query to a tree of row counts. `Rows.lower`, `Rows.upper` and
`Rows.exact` prove the count bounds for every observation satisfying
the multiplicity rules. The [cursor specification](../SQLean/CursorContract/Spec.lean)
connects those rules to the scan direction through `above_query` and
`end_rewind`. Saved counts, positions and position limits must agree with
the bounds. The client may omit all three measurements and use the
position label `unknown`.

* A filter can discard every input row. Ordinary grouping or DISTINCT
  retains at least one group from a nonempty input. An ungrouped aggregate
  produces one group even on empty input, before HAVING.
* UNION ALL adds counts. UNION adds duplicate elimination. INTERSECT
  respects a known bound on either side. EXCEPT uses its left input.
* A cross join multiplies counts. An inner join can discard matches.
  An outer join additionally allows one unmatched row per input row.
* OFFSET is applied before LIMIT. FETCH WITH TIES can include extra rows
  from the last peer group. A positive fetch count alone supplies no
  upper bound in that case.
* Unmeasured tables, grouping sets, set-returning targets and unsupported
  expressions can leave the size open. At a traversal depth of 64, a
  child becomes unknown. Enclosing clauses may still provide a bound.

The rules assume a successfully executed query and the same live portal
as the saved declaration. They do not predict the actual row values.
[Aggregate operands](../SQLean/CursorContract/Checker.lean) can also feed
an unmodified UNION, INTERSECT or EXCEPT, including ALL. The checker
retains pending input literals for set coercion and checks grouping
equality and collations for SELECT DISTINCT on a typed aggregate output.
These additional descriptor rules use an empty parameter environment.

## PostgreSQL 16.15 replay

The [native gate](../scripts/check_cursor_cardinality_cli.py) checks
36 declarations and 382 previously deferred FETCH and MOVE cases on
the original and canonical SQL. It compares result descriptors, the
current row and the remaining row count. The 37 refusals comprise 28
backward scans, three incompatible widths, three incompatible types and
three bad input literals. Six further requests each have success and
failure witnesses on different table contents. Four inconsistent saved
states are rejected separately. The [Lean tests](../Tests/CursorCardinality.lean)
exercise the bounds directly.
