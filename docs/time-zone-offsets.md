# Decimal time zone offsets

PostgreSQL accepts a signed number of hours in both `SET TIME ZONE` and
`SET TimeZone TO`. The [offset reader](../SQLean/TimeZoneOffset.lean) also
handles numbers passed as strings. No inventory of geographic zones is
needed for this input class.

```sql
SET TIME ZONE '1.13';
```

The session action under `{"tables":[]}` is

```json
{"kind":"display","value":"<+01:07:47>-01:07:47"}
```

This is one second below the exact decimal product. PostgreSQL converts
the input to a binary64 value, multiplies by 3,600 in binary64 and then
truncates toward zero. The checker represents the two intermediate numbers
as rational pairs and uses nearest-even rounding at each step. The first
sign in the resulting text gives the local offset east of UTC. The POSIX
displacement after the brackets has the opposite sign. The zero offset
always uses `<+00>-00`. The largest accepted magnitude is 167:59:59.
A result of 168 hours or more gives SQLSTATE 22023.

The same input in a persistent setting has a different effect.

```sql
ALTER ROLE CURRENT_USER SET TIME ZONE '01.13';
```

The registered key is `TimeZone`. The stored string is `01.13`. The
[role contract](../SQLean/RoleContract/Settings.lean) proves that the
special syntax and ordinary literal assignment have the same successor
for a classified number. `LOCAL` and `DEFAULT` in the special syntax
remove the default. Editing a saved setting leaves the live session alone.
A session `SET LOCAL` is visible in the current transaction and expires
at commit. Rollback restores the earlier image.

## Scope and proofs

The conversion assumes the stock PostgreSQL 16.15 hook, ordinary C
decimal parsing and binary64 nearest-even arithmetic. Decimal exponents
have up to four written digits and magnitude at most 100. The input can
have up to 100 fractional digits and 128 digits after leading zeroes are
removed, with magnitude at most 500,000 hours before conversion. These
limits keep the conversion in the normal range for nonzero values and
avoid signed integer overflow. Larger inputs, named zones, POSIX
specifications, hexadecimal floats and intervals get no decimal
derivation. The existing session inventory and interval rules apply
separately.

`Magnitude.normalized`, `nearest` and `even` give the significand range,
rounding error bound and tie rule. `Magnitude.truncated` bounds the final
whole seconds. `check_valid`, `check_rejected` and `fields` establish the
hour boundary and exact decomposition. The session contract's
`Stock.Checked.iff_success` applies to the resulting action under the
stock entry conditions. `SettingsUpdate.zone_iff` relates the two
persistent syntaxes.

## Replay

The [PostgreSQL comparison](../scripts/check_time_zone_offsets_cli.py)
requires all 1,160 cases to defer on the previous binary. It compares
original and canonical SQL and checks both assurance levels on selected
cases. The compact run includes five unmodified upstream statements.
The session projection checks current, commit and rollback images.
The 61 persistent edits run under six role projections, including the
full catalog and the symbolic current-role action.

| Supplied context | Accepted | Rejected with 22023 |
| --- | ---: | ---: |
| Empty table list | 570 | 12 |
| Session settings | 210 | 2 |
| Role settings | 282 | 84 |

Fourteen additional controls keep missing evidence and out-of-profile
inputs open. The [Lean examples](../Tests/TimeZoneOffsets.lean) include
both sides of a one-second boundary, exponent notation, negative zero
and saved spelling.
