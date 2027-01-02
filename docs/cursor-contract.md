# PostgreSQL SQL cursors

`sqlean-pg16-cursor-v0.1` checks DECLARE, FETCH, MOVE and CLOSE against
one backend session. It derives the declared SELECT result, checks the
session's existing cursor declarations against the supplied catalog, and
returns the successor inventory. FETCH returns the original descriptor,
including collations. DECLARE, MOVE and CLOSE return zero fields. The grammar
gate registers separate DeclareCursorStmt, FetchStmt and ClosePortalStmt
witnesses. [Specification](../SQLean/CursorContract/Spec.lean) ·
[Proof-producing checker](../SQLean/CursorContract/Checker.lean)

Pass the following metadata through `--schema` with `--assurance contract`
or `--assurance checked`. The phase is `active` inside a transaction,
`idle` between transactions, or `failed` after a transaction error.

```json
{"tables":[],"cursorState":{"transaction":"active","readOnly":false,"cursors":[]}}
```

For `DECLARE c SCROLL CURSOR FOR SELECT 1 AS id`, the report's
`outputCursorState` can become the next input's `cursorState`. A subsequent
`FETCH NEXT FROM c` returns one integer field named `id`. A saved declaration
includes the original SQL and parameter declarations, column descriptors,
collations, scrollability, commit status and cursor position. Numbered
parameters in DECLARE use `--param-types`. Catalog and parameter declarations
must remain stable across reuse.

The grammar covers BINARY, ASENSITIVE, INSENSITIVE, SCROLL, NO SCROLL,
WITH/WITHOUT HOLD, all FETCH directions and signed PostgreSQL integer counts.
Conflicting options fail. Holdable cursors may be opened by a standalone
command. An ordinary cursor requires an active transaction. The Lean
`finishTransaction` helper drops ordinary cursors and preserves newly
holdable ones on successful commit. Rollback drops new cursors and retains
held cursors from earlier commits. Callers supply the next transaction
settings and lifetime observations between CLI calls.

Without an explicit scrolling option, PostgreSQL can decide scrollability
from the plan. The registry may supply an observed `pg_cursors.is_scrollable`
value. Unknown positions after finite moves preserve uncertainty about how
many rows existed. Forward-only cursors can perform the forward paths of
some absolute or signed movements. Backward scans need a scrollable cursor.
Zero-count refetch can require a backward scan when currently on a row.
The checker reports `unsupported` for position-dependent cases with
insufficient evidence. A supplied position must reflect the same live portal.

### Session phase and embedded query descriptors

The [session checker](../SQLean/CursorContract/Session.lean) can use a
validated primary `sessionSettings` image or a consistent `transactionControl`
state when the caller supplies neither `cursorState` nor `cursorPortals`.
A failed transaction gives `25P02` even for CLOSE ALL or conflicting cursor
options. A live session can close all cursors without naming them. In an
explicitly idle session an otherwise valid non-holdable declaration gives
`25P01`. An omitted phase leaves that prerequisite open. Named lookups can
still require the registry.

For example, `DECLARE c SCROLL CURSOR FOR SELECT count(*)` declares one
bigint field in an active transaction. Query evidence now includes grouped
aggregates using numbered parameters. With an empty parameter environment
the checker can also reuse the embedded SELECT descriptor, including
supported window functions, set-returning projections and correlated
queries. The [native comparison](../scripts/check_cursor_session_cli.py)
checks query descriptors, session errors and movement with bounded results.

### Named cursor effects

With only tables supplied, FETCH, MOVE and CLOSE of a named cursor
now have [conditional effects](cursor-scan-effects.md). A positive
effect proves what happens given a matching ready portal and the
required position and scrollability. Only a concrete registry can
supply the resulting cursor state.

### Conditional declarations

With a nonempty table snapshot and no session input, the
`sqlean-pg16-cursor-opening-v0.1` profile checks a parameter-free
DECLARE and its embedded query. The snapshot may also contain an
empty `rawModeVariables` list and an explicitly empty public routine
registry. An unresolved helper or a supplied session cannot be
discarded to get an opening.

For example, given a table `items(id integer)`,
`DECLARE d NO SCROLL CURSOR FOR SELECT id FROM items` has no result
columns of its own. Its `staticContract` describes the one-column portal,
requires an unused name `d` and an active transaction, and admits a
read-only session. Its `cursorEffect` starts before the first row and
preserves the other portals in order. A `WITH HOLD` declaration may
also run on its own. A successful commit keeps that portal, while a
rollback removes a portal created in the aborted transaction.

The [Lean plan](../SQLean/CursorContract/Opening.lean) constructs a
certificate for each matching session. [`Plan.report_exact`](../SQLean/CursorContract/OpeningJson.lean)
proves both directions between the reported requirements and the
existence of a certificate in a live, well-formed state. A positive
judgment is conditional. It includes no `outputCursorState`. If
`readOnlyAdmitted` is false, the read-only case can still be undecided,
for example when a join takes a subquery as an input. Use
`cursorState` to check a particular session.

### Installed SQL function in LIMIT

For the [upstream cursor](../fixtures/statement_families/sources/postgres/src/test/regress/sql/portals.sql#L563),
the LIMIT expression is `nochange(3)`. With the table snapshot alone,
routine resolution is open. An empty public routine registry excludes
the call. To supply the helper for the conditional opening, include
this registry alongside the tables.

```json
{
  "routineRegistry": {
    "searchPath": ["public"],
    "definitions": [
      "CREATE FUNCTION public.nochange(int) RETURNS int AS 'select $1 limit 1' LANGUAGE sql STABLE"
    ]
  }
}
```

The [registered LIMIT proof](../SQLean/SuppliedCursorLimit.lean)
checks the definition and its quoted body, the registered function
chosen for the integer argument, and the single value returned by
`SELECT $1 LIMIT 1`. The `registeredLimit` field preserves the original
canonical declaration and identifies a second declaration with the
proven literal limit. The opening requirements and portal descriptor
are checked on that second declaration. Existing cursor state or
partial session information still takes precedence. This rule cannot
open a concrete cursor in a supplied session or determine the
scrollability chosen by a plan.

### Session requirements

Without `cursorState`, a [Lean derivation](../SQLean/CursorContract/Requirements.lean)
can produce a `cursor-transition` object under `staticContract`. For a
well-formed, nonfailed session, `Exact.iff_transition` proves that its premises
are necessary and sufficient for a transition. The forward direction also
constructs the result descriptor. The caller still needs the session to
derive an actual successor state. Conflicting scrolling or sensitivity options
exclude a transition for every session and give `42P11`. A cursor declaration
with SELECT INTO gives `42601` after the option conflict check.

A [missing query source](cursor-dependencies.md) can also exclude a
declaration in every portal state. This check needs a complete projection
of possible relation names. FETCH and CLOSE still depend on portal names.

For example, FETCH FIRST needs a scrollable portal from a current row or
the end, even if the portal was empty. It moves forward from the start.
The same rule applies to MOVE FIRST and ABSOLUTE 1. An absolute position
greater than one can require more information about the current row number.
The [requirements checks](../scripts/check_cursor_requirements_cli.py)
compare 94 grammar pairs against PostgreSQL 16.15 using absent, scrollable
and forward-only portals. They include 724 observations of the original
and canonical commands plus separate boundary cases.

### Using a live portal inventory

`CLOSE ALL` succeeds for every well-formed live cursor state. The
[Lean proof](../SQLean/CursorContract/Portals.lean) constructs its full
certificate and proves the transaction flags stay the same and the cursor
list becomes empty. A table list alone therefore suffices under the live
session assumption. An explicit failed transaction still rejects it.

If the client knows which cursors are open, it can supply the following
smaller inventory. Read `name` and `is_scrollable` from `pg_cursors` in
the same backend. Include all ready named SQL cursors. Here `active` means
the session is in a transaction block.

```json
{"tables":[],"cursorPortals":{"active":true,"readOnly":false,"cursors":[{"name":"c","scrollable":false}]}}
```

In this session `FETCH NEXT c` can proceed. `FETCH PRIOR c` fails with
`55000`. `FETCH FIRST c` depends on position. The checker keeps that
request open until the caller supplies more evidence. A successful FETCH
names the portal whose output columns it returns in `staticContract`.
The report omits unknown column details. To obtain an exact successor
and descriptor, supply `cursorState`, which takes precedence.

The [partial inventory replay](../scripts/check_cursor_portals_cli.py)
tests 90 pairs under three inventories. All 270 previously deferred.
PostgreSQL accepts 124, rejects 60 duplicate declarations, reports 59
missing names and refuses 19 backward scans. The remaining eight have
both passing and failing starting positions. Each observation uses a
fresh cursor because closing or repositioning a portal can survive
rollback to a savepoint.

### Exact positions and upper bounds

Positive ABSOLUTE targets use the one-based row number. The position before
the first row is zero. The position after the last row is one plus the row
count, including for an empty cursor. A forward-only cursor can fetch an
absolute target strictly greater than its position. Requesting the current
row again would scan backward. The [Lean rules](../SQLean/CursorContract/Spec.lean)
prove this threshold for the supported counts using the rewind and backward
scan conditions in [PostgreSQL 16.15](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/tcop/pquery.c).
They also prove that movements stay within the endpoints and that strictly
increasing positive absolute targets can proceed without scrolling even
when the result size is unknown.

For example, after the first row of `VALUES (1),(2)`, `FETCH ABSOLUTE 2`
moves forward. Repeating it on a NO SCROLL cursor raises `55000`. So does
`FETCH 0` while on either row. The checker can derive the count for scalar
VALUES, simple projections over VALUES and scalar SELECTs without FROM,
including constant Boolean filters and literal LIMIT and OFFSET. This
assumes successful execution. A supported aggregate without GROUP BY
has one implicit group even if WHERE removes every row. A constant HAVING
can remove that group. UNION ALL adds two known leaf counts before applying
outer pagination. The [cursor cardinality rules](cursor-cardinality.md) also bound
grouping, DISTINCT, set operations, joins and nested pages. A set-returning
projection can still leave the count unknown.

A literal LIMIT gives an upper bound even on an unmeasured table. LIMIT 0
gives an empty result. WITH TIES supplies no such bound. On a NO SCROLL
cursor with LIMIT 2, an absolute move to row 4 goes forward from every
possible position and leaves the cursor after the last row. Row 3 also
lies ahead if the cursor is currently on a row.

The optional fields below refer to the same live portal as the saved SQL.

* `rowCount` records an observed result size, which must agree with the
  inferred count if one is available.
* `rowNumber` can accompany `position: "onRow"` and counts from one.
  It permits an absolute scan decision even without a row count.
* `positionLimit` means the position lies between one and the given upper
  bound, inclusive. After `MOVE NEXT` from the start of an unmeasured
  result, the bound is one. The cursor could be on the first row or after
  the end of an empty result. Either allows `FETCH ABSOLUTE 2`. Only the
  latter allows `FETCH 0` on a forward-only cursor, so that request stays
  conditional.

The [native comparison](../scripts/check_cursor_ordinals_cli.py) checks
284 forward-only movements, 68 sequential commands on scrollable cursors
and 51 requests with position bounds on ordinary tables. Each runs in
both spellings. Separate controls exercise observed sizes, inconsistent
entries and requests that still depend on an unknown position.

### Execution assumptions

The SELECT contract determines child query coverage. Read-only transactions
use simple query forms where row-lock effects are visible. A single
JOIN USING between two plain tables introduces no expression in its
key list. FETCH WITH TIES can wrap an ordered query, including that
join, when neither level has a locking clause. Both forms retain the
checks on projection, sorting, filters, grouping and pagination.
The [Lean rules](../SQLean/CursorContract/Spec.lean) exclude nested
queries in these positions. A hidden lock can matter even when
the outer SELECT has no locking clause.

Top-level locking clauses on one ordinary table require a read-write
transaction. A source-free SELECT can carry a locking clause without marking
a relation. Complex locking targets, unnamed protocol portals, cursors
opened by stored programs, savepoint rollback effects, planner rewrites,
privilege checks, concurrent locks, runtime data errors and materialization
at commit remain outside the profile. The session inventory is complete for
ready, named SQL cursors. Command sequences assume successful execution.

PostgreSQL 16.15 checks cover native descriptors, rows and `pg_cursors`
flags on original/canonical SQL, holdable cursor lifetimes, protocol
parameters, and 16 SQLSTATE comparisons. The concrete-source gate tests all
131 pinned cursor-family statements. Typed syntax round-trips all 50 DECLARE,
50 FETCH/MOVE and 31 CLOSE statements. Five of the DECLARE queries use
a set-returning FROM source, ROWS FROM, FETCH WITH TIES, TABLESAMPLE or
SELECT INTO. [Native gate](../scripts/check_cursor_cli.py) ·
[Lean regressions](../Tests/CursorContract.lean)
