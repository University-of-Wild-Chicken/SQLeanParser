# Installed functions in EXPLAIN and DECLARE

## PL/pgSQL during planning

The [join regressions](../../../../fixtures/factor_sources/sources/postgres/src/test/regress/sql/join.sql#L1535)
define a one-argument immutable function and use it in ten EXPLAIN
statements. All ten queries, including the outer joins and the
LATERAL and subquery variants, have a plan descriptor with the
registered identity body. All ten previously deferred with that
same input.

The [certificate](../../../../SQLean/SuppliedIdentityPlan.lean) checks
the actual PL/pgSQL definition, a single visible binding, the integer
argument and an alias-preserving descriptor for the child query.
The body must return its sole named integer parameter directly.
The checker accepts plain EXPLAIN with suitable options and excludes
ANALYZE. The descriptor says nothing about the chosen plan or the
values of volatile targets.

The [native comparison](installed-identity-explain.json) covers
100 EXPLAIN attempts and the [prior replay](identity-before.json)
pins the earlier reports. Replacing the body with `RETURN i/0`
preserves the signature. PostgreSQL still describes each statement
but planning fails with `22012`. The checker withholds a certificate
in that case. All 42 controls preserve their previous reports.
[Driver](../../../../scripts/check_installed_identity_explain_cli.py)

## SQL in a cursor limit

The [portal regression](../../../../fixtures/statement_families/sources/postgres/src/test/regress/sql/portals.sql#L561)
defines a stable SQL helper before `DECLARE c CURSOR FOR SELECT *
FROM int8_tbl LIMIT nochange(3)`. A [registered binding](../../../cursor-contract.md#installed-sql-function-in-limit)
can now establish that limit. The [proof](../../../../SQLean/SuppliedCursorLimit.lean)
retains the grammar and typed parses of the supplied definition and
its quoted SQL, resolves the call, and constructs a conditional cursor
opening using the returned literal. It separately rules out a stock
cursor certificate for the original unresolved call.

The [driver](../../../../scripts/check_supplied_cursor_limit_cli.py)
checks this upstream declaration and four variants, including zero,
the largest int4 and a renamed helper. All five gain conditional
openings. Each is compared with its literal form. The
[before](limit-before.json) and [after](supplied-cursor-limit.json)
reports include 33 retained controls, 18 generated variants and 20
native fetches. These checks leave real cursor state and transaction
information authoritative. A concrete opening with the installed
helper in an explicitly supplied session still needs a separate rule.

## Scope

Both comparisons require installed definitions. Omitting the routine
registry still defers these calls. Closing the public registry with
no definitions still rules them out. The [572-statement replay](nonselect.json)
therefore retains 521 and 565 decisions respectively. The
[session comparison](regression-cursors.json) keeps the original
55-declaration cohorts separate from the additional installed case.

The [verification record](verification.json) binds the executables,
Lean sources and 41 local integration checks. All passed. The 26
post-cleanup checks also passed with all seven regenerated reports
identical.
