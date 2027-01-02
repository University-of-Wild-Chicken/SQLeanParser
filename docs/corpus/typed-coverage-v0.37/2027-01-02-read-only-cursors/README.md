# Read-only cursor declarations

Two queries were deferred in an active read-only session at the
[opening checkpoint](../2027-01-02-cursor-openings/README.md).
One [orders an integer table and fetches with ties](../../../../fixtures/statement_families/sources/postgres/src/test/regress/sql/limit.sql#L74).
The other [joins two tables by a common key](../../../../fixtures/statement_families/sources/postgres/src/test/regress/sql/portals.sql#L486).
Both now open in a read-only transaction and retain the descriptor,
position and lifetime of the corresponding writable opening.

The [Lean rules](../../../../SQLean/CursorContract/Spec.lean) admit a
single JOIN USING whose sides are tables, and the bare FETCH WITH TIES
wrapper around a checked query. The join proof requires an empty
locking list and restricts both sources. The pagination proof requires
both levels to be free of locking clauses. Expressions in the projection,
ordering, filters, grouping and pagination still pass the query-free
expression check. The rules also cover the combination of those forms.

## Comparison

The [driver](../../../../scripts/check_regression_cursors_cli.py)
compares the two preceding executables with the current one and
checks both source and canonical SQL on PostgreSQL 16.15. With the
same nine tables, an empty public routine registry and an active
read-only session, all 55 declarations now have a decision.

| Result | Count |
| --- | ---: |
| Opened | 52 |
| FOR SHARE in a read-only transaction | 1 |
| SELECT INTO in a cursor | 1 |
| Routine absent from the closed registry | 1 |

The [session report](regression-cursors.json) also records 16 variations
on these queries. PostgreSQL rejected twelve locking variations with
`25006`. None can obtain a read-only opening from the new rules.
Among four successful variations the combined join and pagination
case opens. The other three need subqueries or JOIN ON and stay
undecided. An explicit lock on a single table still produces a
read-only rejection.

The [572-statement replay](nonselect.json) omits session state.
The two revised requirements admit more sessions. Both statements
already had a conditional opening, so the counts remain 521 decisions
with tables alone and 565 with the empty public registry.

The [verification record](verification.json) identifies the parser
and proof inputs. All 31 local integration checks passed. After
cleanup, 21 checks passed again and both generated reports matched
the earlier run byte for byte.
