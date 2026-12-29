# SET and RESET with a compact catalog

`SET session_replication_role = replica` changes a restricted parameter.
A superuser login that switched to an ordinary role can receive `42501`.
A role with SET on this parameter can make the change. With only
`{"tables":[]}`, the parser describes the assignment under the stated
permission requirement. Supplying `sessionSettings` lets the checker
verify the effective role, the entry and its metadata, then calculate
the actual session images or give the error.

## Scope

The [focused replay](../scripts/check_parameter_effects_cli.py) checks
89 distinct upstream statements that previously deferred with
`guc_catalog` in this compact configuration. Of these, 66 have a
conditional assignment or reset effect. Six additional plain RESET
statements previously deferred with `guc_name`. Each now describes how
to restore the reset value. Two use different spellings of
`RESET session_replication_role`.

| Settings | Statements | Required facts |
| --- | ---: | --- |
| Custom placeholders | 26 | Well-formed name, unreserved prefix and no registered extension setting |
| PL/pgSQL | 17 | The language module has registered its five settings. Changing `variable_conflict` requires SET privilege |
| Restricted core settings | 16 | Stock types and check hooks, effective superuser or SET privilege on the parameter |
| Named and POSIX time zones | 7 | Standard files and POSIX rules with the recorded canonical displays |
| Plain RESET outside the original cohort | 6 | Session reset image and effective permission on the parameter |

In the 659-statement compact setting cohort the expected result is 620
valid, 16 invalid and 23 deferred. The remaining cases involve
transaction state, host and catalog lookups, missing settings, reserved
or malformed custom names, and SHOW. A supplied snapshot can settle
questions that the compact input leaves open.

## Meaning of the action

The compact report has no concrete successor. Its `externalConditions`
identify the assumptions behind `staticContract.action`. A display
assignment records the resulting value. A restore takes the session
reset image. An identifier for a library name uses the session keyword
list and `quote_all_identifiers`. This operation changes a setting without
loading the library. For example, `SET LOCAL session_preload_libraries
TO 'path-to-preload-libraries'` changes the active display to
`"path-to-preload-libraries"` and leaves the commit image unchanged.

The [Lean specification](../SQLean/SessionGucContract/Spec.lean)
uses `Stock.permitted_authorizes` to connect restricted metadata to
the concrete privilege check. `Stock.Checked.transfer` describes
the output on matching live sessions. `Stock.Checked.fresh_step`
handles the first scalar SET or RESET on a closed, absent, unreserved
name by reducing it to a write against an empty placeholder. On
rollback, the name can survive with an empty display.
The [certificate equivalences](../SQLean/SessionGucContract/Stock.lean)
`Checked.iff_success` and `Checked.fresh_iff_success` relate these cases
to the action's error field. A registered extension with its own
permissions or hooks needs its own setting facts.

## PostgreSQL 16.15 replay

The test pins the source, canonical rendering and typed AST before
executing statements. For each of the 72 source and canonical pairs,
it opens fresh backends for commit and rollback and compares the
immediate and final displays to the supplied session contract.
This gives 288 upstream executions. Another 23 controls cover
permissions, incomplete and negative observations, invalid values,
unrecognized zones, multiple arguments, quoting and LOCAL scope.
The executable and declarative CLI tiers are checked on all 95 pairs.

Run with psycopg 3 and the PostgreSQL 16.15 binaries in `PG_BIN`.
The test starts its own temporary cluster. Add `--baseline` with the
earlier binary to require the original 89 and six separate deferrals.

```sh
python3 scripts/check_parameter_effects_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/parameter-effects.json
```
