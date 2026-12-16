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

### Session requirements

Without `cursorState`, a [Lean derivation](../SQLean/CursorContract/Requirements.lean)
can produce a `cursor-transition` object under `staticContract`. For a
well-formed, nonfailed session, `Exact.iff_transition` proves that its premises
are necessary and sufficient for a transition. The forward direction also
constructs the result descriptor. The caller still needs the session to
derive an actual successor state. Conflicting scrolling or sensitivity options
exclude a transition for every session and give `42P11`. A cursor declaration
with SELECT INTO gives `42601` after the option conflict check.

For example, FETCH FIRST needs a scrollable portal from a current row or
the end, even if the portal was empty. It moves forward from the start.
The same rule applies to MOVE FIRST and ABSOLUTE 1. An absolute position
greater than one can require more information about the current row number.
The [requirements checks](../scripts/check_cursor_requirements_cli.py)
compare 94 grammar pairs against PostgreSQL 16.15 using absent, scrollable
and forward-only portals. They include 724 observations of the original
and canonical commands plus separate boundary cases.

### Execution assumptions

The SELECT contract determines child query coverage. Read-only transactions
use simple query forms where row-lock effects are visible. Top-level
locking clauses on a single resolved ordinary table require a read-write
transaction. A source-free SELECT can carry a locking clause without marking
a relation. Complex locking targets, unnamed protocol portals, cursors
opened by stored programs, savepoint rollback effects, planner rewrites,
privilege checks, concurrent locks, runtime data errors and materialization
at commit remain outside the profile. The session inventory is complete for
ready, named SQL cursors. Command sequences assume successful execution.

PostgreSQL 16.15 checks cover native descriptors, rows and `pg_cursors`
flags on original/canonical SQL, holdable cursor lifetimes, protocol
parameters, and 16 SQLSTATE comparisons. The concrete-source gate tests all
131 pinned cursor-family statements. Typed syntax round-trips 45 of 50 DECLARE,
all 50 FETCH/MOVE and all 31 CLOSE statements. The five DECLARE queries use
a set-returning FROM source, ROWS FROM, FETCH WITH TIES, TABLESAMPLE or
SELECT INTO. [Native gate](../scripts/check_cursor_cli.py) ·
[Lean regressions](../Tests/CursorContract.lean)
