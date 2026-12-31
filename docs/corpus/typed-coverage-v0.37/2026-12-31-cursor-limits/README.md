# Missing routine in a cursor LIMIT

The declaration at
[portals.sql line 563](../../../../fixtures/statement_families/sources/postgres/src/test/regress/sql/portals.sql#L563)
uses the function defined two lines above it.

```sql
DECLARE c CURSOR FOR SELECT * FROM int8_tbl LIMIT nochange(3);
```

With an explicitly empty public routine registry the checker can rule
out opening this cursor even when the session state is absent. With
only a table list, the function might exist. A separate PostgreSQL
control installs the original function and opens the cursor in a
transaction.

## The guarantee

The [Lean exclusion](../../../../SQLean/SuppliedCursorCall.lean)
requires a valid cursor declaration over a visible ordinary public
table, a well-typed star projection and an unqualified LIMIT call
with a nonnegative integer literal in int4 range. The empty registry,
stock lookup rules and absence of a built-in signature exclude this
call. The proof rules out all four cursor query derivations.
`Exclusion.noTransition` quantifies over the cursor state, profile,
parameters and proposed result.

The API returns `cursor.missing_routine` for the catalog-level
exclusion. It leaves the first SQLSTATE open when transaction or
portal evidence is absent. The [driver](../../../../scripts/check_regression_cursors_cli.py)
checks the following native cases as an ordinary role with SELECT
on the table. The duplicate case already has a cursor named `c`.

| Session | Empty registry | Original function installed |
| --- | --- | --- |
| Active, unused name | 42883 | 00000 |
| Idle | 42883 | 25P01 |
| Active, duplicate name | 42883 | 42P03 |
| Failed transaction | 25P02 | 25P02 |

The [CLI report](regression-cursors.json) also checks the original
and canonical spellings, two more absent LIMIT calls, and boundaries
for qualified, registered, built-in and parameterized calls. It
preserves the previous explicit session reports. The
[Lean guards](../../../../Tests/CursorLimit.lean) check the same
assumptions at the API boundary.

## Which inputs changed

The [non-SELECT comparison](nonselect.json) covers 572 distinct
source statements mentioning one of nine supplied tables. Each
statement starts independently. Position 385 is the only change,
in the second row below. It corresponds to position 37 in the
55-declaration cursor replay. Both positions are zero-based.

| Catalog | Prior decisions | Valid | Invalid | Deferred | Decisions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Tables | 468 | 379 | 89 | 104 | 468 |
| Tables and empty public routine registry | 511 | 392 | 120 | 60 | 512 |

Of the 60 deferred inputs in the second row, 53 have exact
[cursor opening requirements](../../../../SQLean/CursorContract/Requirements.lean).
The [verification record](verification.json) joins those 53 entries by
SQL digest and source location to the explicit session results under
`pendingCursorContexts`. With no existing portals, all 53 open in a
read-write transaction. In an idle session only the three WITH HOLD
declarations open. The other 50 receive `25P01`. These results depend
on session facts and do not increase the 512 decisions.

The remaining seven are six constraint changes at positions 30–35
and a view at 75. See the separate
[UNIQUE](../2026-12-31-unique-constraints/README.md),
[CHECK](../2026-12-31-alter-checks/README.md) and
[registered type](../2026-12-31-structured-views/README.md) checks
for the additional evidence these operations can use. The
[empty table comparison](supplied-statements.json) covers a separate
population of 37,385 inputs.
