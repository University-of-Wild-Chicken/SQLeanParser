# Client encoding in PostgreSQL 16.15

For a session in a UTF8 database with stock conversions, these statements
accept the same encoding alias. Their effects differ.

```sql
SET NAMES 'Windows-932';
ALTER USER CURRENT_ROLE SET client_encoding TO 'Windows-932';
```

The first command displays `SJIS`. The second stores
`client_encoding=Windows-932` in the current role's defaults for future
sessions. It leaves the active encoding alone. Both statements can be
checked with `{"tables":[]}` under the reported assumptions.

## Resolution and errors

The [Lean check](../SQLean/ClientEncoding.lean) clips the input to 63 UTF8
bytes at a character boundary before consulting the
[PostgreSQL names and conversion pairs](../SQLean/PostgresEncoding.lean).
The output of `SET NAMES` uses the canonical name. The stored literal
retains any characters beyond the byte limit.

* An unknown name fails with `22023`.
* SQL_ASCII and UTF8 need no conversion. Every other recognized name
  requires default conversion procedures in both directions.
  MULE_INTERNAL has no such pair with UTF8 and fails with `0A000`.
* A supplied `server_encoding` other than UTF8 does not establish this
  conversion profile. Additional or shadowing conversions, other server
  encodings and validation of the bytes sent by a client need separate
  evidence.

`ClientEncoding.check_iff` characterizes successful negotiation.
`unknown_iff` and `unavailable_iff` distinguish the failures.
[Session checks](../SQLean/SessionGucContract/Spec.lean) project a stock
action or update the supplied current, commit and rollback images.
[Role checks](../SQLean/RoleContract/Settings.lean) apply the permission
and database checks before reporting an invalid setting. The theorems
`SettingsUpdate.names_iff` and `SettingsUpdate.encoding_iff` identify the
stored row for both spellings. A persistent `FROM CURRENT` still needs
evidence of the active setting.

For the initial catalog, `ALTER ROLE … SET NAMES` now reports the general
role profile `sqlean-pg16-role-ddl-v0.1` under the UTF8 database and stock
conversion assumptions. The other initial default settings in the
[utility replay](../scripts/check_initial_utility_inputs_cli.py) retain
`sqlean-pg16-initial-role-defaults-v0.1`.

## Native comparison

The [paired replay](../scripts/check_client_encoding_cli.py) compares the
previous and current parser with the same PostgreSQL 16.15 observations.
It exercises 42 encoding names, 45 other spellings and five malformed
inputs. The session replay observes the current value, a rollback of the
original statement and a commit of its canonical form. The role replay
checks the full catalog or applies the symbolic action to the same initial
catalog. It also checks that permissions, missing databases and unknown
actors retain precedence.

| Context | Valid | Unknown name | Conversion unavailable |
| --- | ---: | ---: | ---: |
| Session with a stock or supplied entry | 338 | 10 | 4 |
| Role with six catalog projections and database owner cases | 1,033 | 61 | 13 |
| Total | 1,371 | 71 | 17 |

The [Lean examples](../Tests/ClientEncoding.lean) cover the alias table,
multibyte clipping and preservation of the original string.
