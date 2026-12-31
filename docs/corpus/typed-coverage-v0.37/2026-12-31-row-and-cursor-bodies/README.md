# SQL row results and PL/pgSQL cursor assignments on PostgreSQL 16.15

These replays distinguish three questions. Can a routine be registered
in the supplied catalog? Does the body satisfy its static contract?
What happens when PostgreSQL executes a particular call?

## Named table rows in SQL functions

PostgreSQL's `join.sql` defines `mki8` and `mki4` with casts from ROW
constructors to `int8_tbl` and `int4_tbl`. These bodies already had
derivations with [the nine tables](../2026-12-29-installed-targets/pending-tables.json)
alone. Adding an empty user routine registry used to lose both decisions.

The [catalog check](../../../../SQLean/RoutineContract/SQLRowCatalog.lean)
now reuses the [constructor proof](../../../../SQLean/RoutineContract/SQLRowConstructor.lean)
when the supplied metadata agrees. With a language catalog, it resolves
the declared result type and compares the relation's actual row type OID,
field order, field names and scalar type OIDs. A namespace projection
must make the type visible under the expected name. The body judgment
does not install a function or certify a `registerSql=true` successor.

The [SQL driver](supplied-sql-rows.json) tests 14 distinct definitions in
both source and printed form. PostgreSQL accepted nine and reported
`42846` on five. The driver checks field positions in failures and the
declared result OID and returned fields on successful calls. Repeating
these definitions across selected catalog configurations gives 44
contexts. Two prior successes remain valid, 24 more now pass, ten are
rejected and eight deliberately conflicting or unsupported environments
stay open. These are repeated contexts for the same programs.

## A single cursor column assigned to an integer

The [cursor rule](../../../../SQLean/PLpgSQL/Spec.lean) allows FETCH to
assign one bigint column to one writable, nullable integer variable.
This uses PostgreSQL's assignment cast. The proof for the conversion
identifies the values outside the signed 32-bit range. An empty fetch
can write NULL. The rule leaves other widths, multiple destinations
and SELECT INTO to their own checks.

The [PL/pgSQL replay](regression-plpgsql.json) includes 15 upstream
functions and 18 controls. The two newly covered upstream functions
use parameterized cursors over `count(*)`. On empty tables both return
zero. With seeded input, `namedparmcursor_test8` returns two and
`namedparmcursor_test9` returns three. A separate control succeeds
with the maximum integer on empty input and raises `22003` at FETCH
after rows are added. Assignment eligibility alone cannot establish
that a future count fits.

| Upstream functions | Results |
| --- | --- |
| Registration on PostgreSQL | 13 accepted, two syntax errors |
| Static body decisions | 12 valid, three invalid |
| First invocation after successful registration | Ten successes, division by zero, a cursor state error and an ambiguous column |

The driver compares registration rows against the live server in a
full language catalog and checks that registration defers without it.
Both configurations agree on the bodies. Ten additional control bodies
now have decisions. Four controls still defer. Native registration
attempts and first calls include both spellings and three seeded pairs.

## Related regression checks

For a direct `count(m.*)` with a supplied routine registry, the public
parser now keeps the explicit whole-row binding when the registry checker
can prove it. The [stock call](../../../../scripts/check_visible_stock_row_calls_cli.py)
and [projection](../../../../scripts/check_visible_row_projections_cli.py)
drivers check the selected aggregate and the whole-row input.

The [signature replay](../../../../scripts/check_sql_signature_obligations_cli.py)
checks 194 declarations. The printed body of `unnest2` now retains
the original comma between range functions. The other 193 printed
declarations match the earlier inventory. The
[signature controls](../../../../scripts/check_sql_signature_actions_cli.py)
also test two functions that require a missing type named `metric`.
Registration in the fresh catalog fails with `42704`. Separate transactions
give the type a domain or composite definition and exercise the resulting
body checks.

## Population checks

The [non-SELECT inventory](nonselect.json) repeats the same 572 inputs.
With tables and an empty routine registry the two SQL functions reduce
deferrals from 149 to 147. With tables alone the count stays at 168.
The separate PL/pgSQL body decisions leave those top-level counts
unchanged. The [empty-table replay](supplied-statements.json) preserves
all 37,385 earlier decisions.

[Local verification](verification.json) records the tested files,
executables and reports. The [workflow](../../../../.github/workflows/ci.yml)
runs the paired SQL and PL/pgSQL checks against the pinned server.
