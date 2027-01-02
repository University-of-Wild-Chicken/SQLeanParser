# Conditional cursor openings

The [opening plan](../../../../SQLean/CursorContract/Opening.lean)
takes a proven query definition and builds a concrete successor for
each admissible session. The name must be vacant and the session
must be live. An ordinary cursor needs a transaction. A read-only
session needs a query admitted by the read-only rule. The
[public contract](../../../cursor-contract.md#conditional-declarations)
records these requirements and the portal descriptor without
inventing session state.

## Same statements, same table catalog

The [comparison](nonselect.json) selects PostgreSQL-accepted statements
whose raw node is not SelectStmt and whose SQL text mentions a name
in the [nine-table inventory](../../../../scripts/check_regression_tables_cli.py).
Each statement starts from the same snapshot. Both runs omit cursor
state and check original SQL against its pinned canonical spelling.
The counts include conditional judgments.

| Routine metadata | Prior decisions | Current positive | Current invalid | Still unsupported |
| --- | ---: | ---: | ---: | ---: |
| Omitted | 468 | 432 | 89 | 51 |
| Empty public registry | 512 | 445 | 120 | 7 |

Only 53 DECLARE statements changed in each replay. Each gains a
conditional opening. Of the 55 declarations, one SELECT INTO remains
invalid and one LIMIT call to `nochange` requires routine lookup. The
[earlier exclusion](../2026-12-31-cursor-limits/README.md) still
applies when the routine registry is explicitly empty.

## Session checks

The [driver](../../../../scripts/check_regression_cursors_cli.py)
checks all 55 original and canonical declarations on PostgreSQL 16.15.
The [record](regression-cursors.json) pins the earlier static
requirements and compares both assurance levels and the typed CLI.
The 436 native checks include 330 phase observations and 106 attempts
to reuse existing names. The duplicate tests first open 35 distinct
portals and confirm that the entire set survives each failed attempt.

| Session for the 53 possible openings | Native result |
| --- | --- |
| Active, writable | 53 successful openings |
| Idle | Three WITH HOLD successes and 50 transaction errors (`25P01`) |
| Active, read-only | 52 successes and one FOR SHARE rejection (`25006`) |
| Name in use | All 53 fail with `42P03` in both spellings |

At this checkpoint Lean admits 50 of the 52 read-only successes.
The [WITH TIES](../../../../fixtures/statement_families/sources/postgres/src/test/regress/sql/limit.sql#L74)
and [JOIN USING](../../../../fixtures/statement_families/sources/postgres/src/test/regress/sql/portals.sql#L486)
queries remain unsupported in that session. Neither is classified
as a PostgreSQL rejection.

The [verification record](verification.json) binds the prior and
current executables, the checked Lean inputs and 55 passing local
integration checks. The three reruns used the corrected ordering of
the earlier JSON fields and the current binary's SQL and PL/pgSQL
reports. After cleanup, 23 checks passed again. All four reports they
produced matched byte for byte.
