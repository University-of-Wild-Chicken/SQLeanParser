# Bigint results in PL/pgSQL FETCH and SELECT INTO

A successful body check establishes that PostgreSQL can assign the
result to the target variable. A particular execution can still fail
when a value is outside the variable's range.

The [assignment rule](../../../../SQLean/PLpgSQL/Spec.lean) covers
one or two bigint columns in a single-row FETCH or a non-STRICT
SELECT INTO. It uses a supplied relation catalog and a scalar routine
result. Each variable must be a distinct, writable, nullable smallint
or integer local, without aliases. The [checker](../../../../SQLean/PLpgSQL/Checker.lean)
preserves the original one-column integer FETCH rule. Both a missing
row and a SQL NULL write NULL. The [Lean examples](../../../../Tests/PLCursorTargets.lean)
check signed boundaries, width, duplicate targets and the requirement
that a miss be safe.

## Static results

The [driver](../../../../scripts/check_regression_plpgsql_cli.py)
repeats the [previous 15 upstream statements and 18 controls](../2026-12-31-plpgsql-registration/README.md)
and adds seven controls. It compares original and printed SQL under
two catalog configurations, one with an empty public routine registry
and one with additional language state. The [previous parser](assignment-before.json)
and the [new parser](regression-plpgsql.json) agree on all 40
registrations. The table counts body judgments once per program.

| Programs | Prior valid | Prior invalid | Prior deferred | Now valid | Now invalid | Now deferred |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 15 upstream definitions | 12 | 3 | 0 | 12 | 3 | 0 |
| 25 controls | 11 | 3 | 11 | 21 | 3 | 1 |

Three earlier controls gain decisions. One assigns a count to a
smallint, one fetches two counts and one uses SELECT INTO. All seven
added controls also gain decisions. The control with a NOT NULL
target still needs evidence that the query returns a non-null row.
The [shared catalog replay](nonselect.json) retains the judgments
for all 572 upstream non-SELECT inputs.

## PostgreSQL execution

The driver checks the integer assignment casts in pg_cast. For each
of the bootstrap owner and an ordinary role, it compares 88 native
registration attempts and 80 calls across both spellings, including
seeded inputs. It also checks 160 typed reports, 320 direct assurance
reports and 50 catalog boundary cases.

A smallint accepts −32768 and 32767. The adjacent values raise
`22003`. A second target can overflow after a successful first
conversion. With no matching row, the nullable target receives NULL
and the NOT NULL control raises `22004` on the empty test table.
The supplied table descriptors alone do not establish its contents.

## Verification

All 95 integration checks passed, including the 16,940 installed-routine
cases and the 21,247-case static replay. After cleanup, all 19 repeat
checks passed. All 13 repeated JSON reports matched byte for byte.
The [verification record](verification.json) identifies both parser builds,
Lean trust inventory and check sources. The final scan found no Lean
intermediates.
