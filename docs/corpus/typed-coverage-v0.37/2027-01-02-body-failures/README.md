# SQL wrapper failures and PL/pgSQL first use

## Two stages of SQL body validation

The two [upstream wrappers](../../../../fixtures/statement_families/sources/postgres/src/test/regress/sql/rangefuncs.sql#L764)
pass a row of `int8_tbl` to an installed helper. One uses OFFSET 0.
The [earlier comparison](../2027-01-02-routine-bodies/README.md)
already certified both callers with the original helper installed.
The [new proof](../../../../SQLean/SuppliedRowWrapper.lean) separates
lookup of the argument type from assignment to the result column.

| Installed helper | Outcome for each caller |
| --- | --- |
| Accepts `int8_tbl` and returns its bigint field | Valid |
| Accepts `int4_tbl` and returns an integer | `42883` during lookup |
| Accepts `int8_tbl` and returns the projected field as text | `42P13` during result assignment |

The latter four query and registry pairs are new decisions. They use
the actual upstream caller text with deliberately different installed
helpers. The table name participates in binding. A different table
with identical fields still has a distinct row type. The validator
checks the helper's declared result even when the field itself has
the type the wrapper wants.

The [prior](wrapper-before.json) and [current](missing-routine-calls.json)
reports also cover five generated failures. The earlier 21 controls
gain two rejections, one for an identical layout under a different
name and one for an incompatible Boolean result. The extended set
has 14 cases including the four upstream calls above. Three more
rejections test a positional parameter, a renamed field projection,
and simultaneous input and output errors. The last one raises
`42883` first. The remaining seven keep their prior reports. The
[driver](../../../../scripts/check_missing_routine_calls_cli.py)
replays both SQL spellings and checks the exact historical reports
after accounting for the new decisions.

## First use after PL/pgSQL registration

All 69 [earlier controls](../2027-01-02-routine-bodies/pl-controls.json)
still register. The [new first-use comparison](pl-controls.json)
records the same SQL and canonical inputs. The
[driver](../../../../scripts/check_initial_pl_bodies_cli.py) checks
the two spellings with the public parser and then creates and invokes
the functions on PostgreSQL. An installed trigger is fired for the
specified INSERT event.

| First use in this control set | Before | After |
| --- | ---: | ---: |
| Valid | 21 | 23 |
| Invalid | 23 | 31 |
| Deferred | 25 | 15 |

The [first-use rules](../../../../SQLean/PLpgSQL/Initial.lean) respect
statement order. An early RETURN and a handler returning a nonzero-divisor
quotient succeed. Four paths fail with `42883`, three with `22012`
and one with `P0001`. A plain RAISE EXCEPTION creates a new error.
A NOTICE followed by bare RAISE preserves the original error. A
failed array_append call can precede assignment to another local.
A division by zero earlier in the trigger prevents that call entirely.

The ten additions concern generated controls. The earlier
[572 non-SELECT statements](nonselect.json) keep their results.

## Verification

All 80 integration checks passed, including the 16,940 installed-routine
cases and the 21,247-case static replay. After cleanup, all 14 repeat
checks passed. All 11 repeated JSON reports matched byte for byte.
The [verification record](verification.json) identifies both parser builds,
Lean trust inventory and check sources. The final scan found no Lean
intermediates.
