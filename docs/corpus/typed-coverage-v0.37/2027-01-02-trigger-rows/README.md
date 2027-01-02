# PL/pgSQL first use and row-dependent trigger failures

## Registration and first use

The [first-use replay](pl-controls.json) checks the same 27 protected
calls and 42 INSERT triggers as the
[previous stage](../2027-01-02-body-failures/pl-controls.json).
PostgreSQL 16.15 accepts all 69 registrations. The [driver](../../../../scripts/check_initial_pl_bodies_cli.py)
then executes the functions or fires their triggers. It compares
original and printed SQL, including SQLSTATE and successful return
values. Each case starts with the specified fresh catalog and inputs.

| First use | Before | After |
| --- | ---: | ---: |
| Valid | 23 | 27 |
| Invalid | 31 | 42 |
| Deferred | 15 | 0 |

The [first-use rules](../../../../SQLean/PLpgSQL/Initial.lean)
settle six protected calls and nine trigger firings. The handler
cases include another protected block inside the handler, rethrow
to an outer handler, division using the length of SQLSTATE, and
function lookup before argument evaluation. In `missing(1/0)`,
binding the call fails with `42883` before the division can run.

A declaration of `tg_op text` shadows the special variable and starts
as NULL. The predicate `tg_op = 'INSERT'` therefore skips its arm.
Another trigger reads `NEW.i` from the specified fresh INSERT, where
the value is 2. The checker also distinguishes a missing function,
schema, type or record field. The 69 decisions apply to these
generated first uses under the reported conditions. Other invocation
inputs can change the results.

## Supplying a different NEW image

The [firing rule](../../../../SQLean/PLpgSQL/TriggerTransfer.lean)
uses the actual trigger binding and supplied images. Consider a local
`a text[]` and the branch below.

```sql
IF new.i = 1 THEN
  a := array_append(a, new);
END IF;
RETURN NEW;
```

For an INSERT with `i = 1` the whole row has the composite type
`probe`. The stock function cannot append it to a text array. Lookup
fails with `42883` before the assignment. With 2 or NULL the trigger
returns NEW. Reversing the test to `<>` reaches the error for 2.
Missing images or a mismatched binding cannot establish this firing.
Creation, whole-body binding and an individual firing have separate
statuses.

The [firing driver](../../../../scripts/check_plpgsql_row_append_cli.py)
retrieves the live binding and table descriptor before INSERT. It
checks 20 native firings, 34 typed forms and 68 direct assurance
results. The [prior](row-before.json) and [current](plpgsql-row-append.json)
reports differ on the two reached failures. The
[572 non-SELECT inputs](nonselect.json) retain their judgments.

## Verification

All 81 integration checks passed, including the 16,940 installed-routine
cases and the 21,247-case static replay. After cleanup, all 16 repeat
checks passed. All 12 repeated JSON reports matched byte for byte.
The [verification record](verification.json) identifies both parser builds,
Lean trust inventory and check sources. The final scan found no Lean
intermediates.
