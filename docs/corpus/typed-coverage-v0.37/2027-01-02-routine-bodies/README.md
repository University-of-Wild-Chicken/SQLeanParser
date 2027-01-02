# SQL wrappers and PL/pgSQL first failures

## Calling a registered SQL function

The [upstream helper](../../../../fixtures/statement_families/sources/postgres/src/test/regress/sql/rangefuncs.sql#L764)
projects the bigint field `q2` from an `int8_tbl` row. The next two
wrappers call it with the same row, with and without OFFSET 0.
The [Lean certificate](../../../../SQLean/SuppliedRowWrapper.lean)
checks the single registered definition, nominal input identity,
bound field, result and competing names. It proves that the sole
registry member is the chosen helper.

The [35-context replay](missing-routine-calls.json) now has three
positives, eleven rejections and 21 deferrals. The only changes from
the [prior executable](wrapper-prior.json) are the two wrapper bodies
with the installed helper. With no registry the caller still needs
a binding. An explicitly empty public registry still rules out
the call. See the [profile](../../../routine-body-contract.md#calling-a-registered-projection-from-a-sql-wrapper)
for the required input.

The [driver](../../../../scripts/check_missing_routine_calls_cli.py)
also checks 21 variations. A positional argument returns 43 in the
native test and a renamed projection of `q1` returns 19. PostgreSQL
rejects a distinct row type with matching columns (`42883`) and a
boolean output (`42P13`). Those two cases retain their earlier
deferrals. The positive rule cannot supply a rejection for them.

## PL/pgSQL first use

The [first-use comparison](pl-controls.json) keeps the statement,
canonical SQL, registration and prior and current body fingerprints
for each control. All 69 functions register. The
[driver](../../../../scripts/check_initial_pl_bodies_cli.py) checks
the public typed report and both assurance levels against the same
original and canonical definitions. Each spelling is then created
and invoked or fired on PostgreSQL 16.15.

| Controls | Newly successful | New errors | Previous decisions preserved | Still deferred |
| --- | ---: | ---: | ---: | ---: |
| 27 protected calls | 0 | 11 | 4 | 12 |
| 42 trigger paths | 11 | 11 | 7 | 13 |

The [handler proof](../../../../SQLean/PLpgSQL/Initial.lean) selects
the first matching arm. In five new cases the missing function error
`42883` escapes. In six others the selected arm divides by zero
and raises `22012`. A later arm of that block cannot intercept
the new error. Nested protections and unknown prefixes stay open.

The trigger cases use a [specific INSERT firing](../../../routine-body-contract.md#metadata-on-the-first-insert-firing).
The new failures are incompatible calls to `array_append` on a
text array. Explicit text conversions, formatting and returns that
avoid the failing expression account for the new successes. The
checker stops on the first selected failure or return. A missing
proof about an earlier operation blocks a later verdict.

## Populations

The wrapper gains use an installed helper. The PL/pgSQL variants
are targeted controls. Neither increases the number of distinct
SQL strings in the upstream corpus. The [non-SELECT comparison](nonselect.json)
continues to give 521 decisions with nine supplied tables and 565
with the additional empty public routine registry, each out of 572.

All 54 [local integration checks](verification.json) passed. After
removing the Lean intermediates, 15 checks passed again with all
five regenerated reports identical. The upstream body replay kept
the judgments on 434 SQL definitions and 585 PL/pgSQL definitions,
accounting for the fresh backend PID and temporary path in the
two psql templates.
