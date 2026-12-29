# Persistent enum values and resets in PostgreSQL 16.15

A role can change its own defaults for future sessions. With a writable
session and `{"tables":[]}`, the following edit needs no role name or
previous row.

```sql
ALTER USER CURRENT_ROLE SET "INTERVALSTYLE" TO 'SQL_STANDARD';
```

The public checker returns this `roleAction`.

```json
{"kind":"ownSettings","change":{"write":{"name":"IntervalStyle","value":"SQL_STANDARD"}}}
```

The name matches the registered GUC. The catalog stores the literal
spelling, even for hidden aliases. For example, `SET client_min_messages
TO 'DeBuG'` on a role stores `DeBuG`, while the session display for that
alias is `debug2`.

## Static contract

The [shared enum reader](../SQLean/GucContract/Spec.lean) checks exact
case-insensitive labels and the aliases accepted by the setting. For
example, `backslash_quote` accepts `YeS` and rejects the abbreviation
`y`. Role and database privileges are resolved before reporting a bad
value with SQLSTATE `22023`.

The [settings relation](../SQLean/RoleContract/Settings.lean) covers all
16 visible non-extension USERSET enum keys outside transaction-specific
settings on the pinned server with LZ4 support. `SettingsUpdate.enum_iff`
characterizes both validity and the resulting settings for every classified
enum literal. `invalidLiteral.excludes` rules out a successful update for
a malformed Boolean or enum literal. Full role snapshots must use canonical
names and valid enum spellings. The [owner projection](../SQLean/RoleContract/OwnerActions.lean)
constructs a write that works on any agreeing settings row.

Individual `RESET` and `SET TO DEFAULT` remove a key and drop the row if
it becomes empty. There are 139 covered keys, comprising 43
[Booleans](role-boolean-settings.md), `application_name` and 95 additional
keys, including the 16 enums. For example, `RESET work_mem` needs no
memory-size parser. An ordinary actor's `RESET ALL` still needs a row
whose keys are all known to be user-settable. The active transaction
parameters `transaction_read_only`, `transaction_deferrable` and
`transaction_isolation` stay outside these rules. A request for
`FROM CURRENT` on an enum also needs more evidence.

## Native comparison

The [paired gate](../scripts/check_role_enum_settings_cli.py) enumerates
the PostgreSQL 16.15 keys and all 59 visible labels. It seeds actual
settings in a disposable database and verifies each catalog change on a
rollback. The 297 single-edit commands per context cover 190 resets or
defaults, 59 visible enum literals, 28 aliases and 20 invalid spellings.

| Context | Accepted | Rejected |
| --- | ---: | ---: |
| Current actor, session, three ownership projections and complete catalog | 1,662 | 120 |
| RESET ALL with the full row | 1 | 0 |
| Database owner setting defaults for all roles | 4 | 4 |
| Total | 1,667 | 124 |

The previous parser deferred all 1,791 command and context pairs. The gate
compares the original and canonical SQL, the stored defaults and unchanged
session settings. Separate controls cover missing databases, insufficient
privilege and missing evidence. [Lean tests](../Tests/RoleEnumSettings.lean)
also check canonical keys and malformed entries.

The gate also checks 13 previously deferred session commands using
`backslash_quote` without a session inventory. Eleven are valid, including
the six hidden Boolean spellings, and two fail with `22023`. Both
assurance levels agree with PostgreSQL on each spelling. These commands
are counted separately from the 1,791 persistent edits above.
