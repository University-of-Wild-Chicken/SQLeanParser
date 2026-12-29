# Numeric role defaults in PostgreSQL 16.15

```sql
ALTER ROLE CURRENT_ROLE SET work_mem TO '10MB';
ALTER USER CURRENT_USER SET sort_mem TO '10 MB';
```

Both commands validate a future session's memory limit. With an explicit
`{"tables":[]}` and a writable session the second command produces this
`roleAction`.

```json
{"kind":"ownSettings","change":{"write":{"name":"work_mem","value":"10 MB"}}}
```

PostgreSQL stores the spelling of the flattened SQL value. The space
survives in the role default. The session keeps its current memory limit.
The aliases `sort_mem` and `vacuum_mem` write or reset the registered keys
`work_mem` and `maintenance_work_mem`, respectively.

## Validation and evidence

The [numeric reader](../SQLean/RoleContract/Numbers.lean) covers the 64
visible stock numeric USERSET names on the pinned server. It shares
[bounds and rounding](../SQLean/NumericSetting.lean) with the [session contract](../SQLean/SessionGucContract/Spec.lean)
and handles the additional parameters in PostgreSQL's persistent setting
test mode. This assumes 8 kB blocks, prefetch support, nearest-even
rounding and stock hooks.

* PostgreSQL first tries an integer with base detection. For example,
  `010` means eight. A decimal point or exponent can switch the reader
  to decimal input. For an integer parameter `.5MB` is accepted while
  `+.5MB` fails with `22023` because the initial integer scan consumes
  no digits and leaves the pointer at the plus sign.
* Memory input rounds first to the next smaller unit and then to the
  catalog unit. For `backend_flush_after`, `2052kB` is exactly 256.5
  blocks and rounds to 256. The extra kilobyte in `2053kB` puts it
  beyond the 256-block maximum.
* A nonzero `vacuum_buffer_usage_limit` must reach 128 kB. A
  `temp_buffers` role default can change after the current session uses
  temporary tables. Applying a session change has different prerequisites.

The reader handles bounded decimal input with up to six fractional
digits and a scaled mantissa of at most twelve digits. Hexadecimal
forms, larger magnitudes outside the reader, time conversions that
need finer rounding and numeric `FROM CURRENT` without a value remain
open. The catalog and permission checks take precedence over value errors.

`roundedBlocks_error` bounds each conversion error by half a unit for
any positive block size. `roundedBlocks_even` proves that ties round to
an even quotient. `Numbers.allowed_iff` states the range and vacuum-ring conditions.
`Numbers.check_iff` relates a successful decision to the selected domain
and reader. In the [role relation](../SQLean/RoleContract/Settings.lean),
`SettingsUpdate.numeric_iff` characterizes the successor for a classified
input. An invalid literal excludes a successful transition. A complete
catalog yields a successor with all unrelated rows preserved. A partial
catalog can yield a [write action](../SQLean/RoleContract/OwnerActions.lean)
when authority and the target are known.

## Native comparison

The [paired check](../scripts/check_role_numeric_settings_cli.py) reads
the server's bounds and tests 331 commands in six contexts. They cover
the implicit actor, session, three ownership projections and a complete
catalog. Six additional commands exercise a database owner setting
defaults for all roles. Both original and canonical commands are checked
in disposable transactions, with their catalog effects compared after
each command.

| Context | Accepted | Rejected with 22023 |
| --- | ---: | ---: |
| Six role contexts | 1,044 | 942 |
| Database owner | 3 | 3 |
| Total | 1,047 | 945 |

All 1,992 command and context pairs were deferred at the preceding
checkpoint. Of the accepted edits, 1,041 changed the catalog and six
repeated an existing value. The [Lean examples](../Tests/RoleNumericSettings.lean)
also exercise aliases, boundary rounding, rejected inputs and deferrals.
