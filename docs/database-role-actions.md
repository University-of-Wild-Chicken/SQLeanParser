# PostgreSQL 16.15 database-specific role defaults

## Personal settings

The checker can use the connected name in the existing `currentDatabase`
field, for example `{"tables":[],"currentDatabase":"shop"}`.

```sql
ALTER USER CURRENT_ROLE IN DATABASE shop SET NAMES DEFAULT;
```

The [personal action](../SQLean/RoleContract/DatabaseActions.lean)
describes the update without needing a role name.

```json
{"kind":"ownSettings","database":"shop","change":"clearEncoding"}
```

Apply the action to the current user's settings row for `shop`. Remove
`client_encoding` and delete an empty row. Other parameters, the
user's database-independent row and the current encoding are preserved.
This operation can leave the catalog unchanged when the key is absent.
The checker must derive the same action at both privilege levels.
The database name establishes only that this particular database
exists. A different name can still exist.

Adding [sessionSettings](session-actions.md) identifies the actor and
observed superuser flags. A superuser can also edit known roles or ALL.
An ordinary role can edit its own modeled USERSET parameters, even
when the implicit target is a predefined role. A read-only transaction
fails before the catalog update. Without a session snapshot, the profile
assumes a writable standalone command.

## Database-wide settings

```sql
ALTER ROLE ALL IN DATABASE shop SET enable_indexscan TO off;
```

PostgreSQL first looks up `shop`. A closed absence gives `3D000`.
An ordinary role needs ownership of this database, directly or through
inherited privileges. A role with only SET access to the owner receives
`42501`, even if it has CREATEDB. Omitting IN DATABASE still requires
a superuser for ALL.

* A [full catalog](role-ddl.md) supplies the database owner through
  `roleCatalog.settings.databaseInfo`. The direct owner can act
  without a membership graph. To check inheritance, supply
  `roleCatalog.memberships`. The two sources must agree on the
  connected database's owner. The successor includes all settings rows.
* An [ownership inventory](owner-role-actions.md) supplies the
  `pg_database` row and the owner's effective `inherited` flag.
  The symbolic action sets `role` to null. A missing row in an open
  inventory leaves ownership unresolved, even for the connected
  database. Use one ownership registration on its own.
* A connected name by itself cannot prove ownership. RESET ALL
  by an ordinary owner can still require the stored parameter contexts.
  FROM CURRENT requires effective values.

[SettingScope](../SQLean/RoleContract/Spec.lean) indexes permission
by database. In every aligned completion with an ordinary actor,
`authority_iff` proves that the observed ownership test is necessary
and sufficient for ALL on the selected database. The proof uses
effective USAGE and a consistent membership graph. Rejections exclude
every successful role transition under the observations. Successful
symbolic actions construct a transition for every agreeing catalog.
Concurrent DDL, external hooks and commit remain outside the contract.

## Verification

The [native comparison](../scripts/check_database_role_actions_cli.py)
uses a private cluster, one database named `witness_1`, a direct owner,
one-hop and two-hop inheritors, a SET-only grantee, a predefined role
and the bootstrap superuser. It compares source and canonical spellings
in rollback-only transactions and verifies successful settings changes
against `pg_db_role_setting`. The [Lean examples](../Tests/DatabaseActions.lean)
exercise the permission boundaries. The preceding parser `4d4fb847`
deferred all counted cases with these same inputs.

| Statement and context pairs | Valid | Invalid | Changed |
| --- | ---: | ---: | ---: |
| Generated cases 526, 531, 536 and 538 with session and connected name | 4 | 0 | 4 |
| Connected name without the actor | 96 | 0 | 66 |
| Additional session settings and connected name | 116 | 0 | 82 |
| Three ownership registrations | 144 | 576 | 108 |
| Full catalogs | 54 | 196 | 42 |
| Total | 414 | 772 | 302 |

Each context counts both spellings once. The rejected cases comprise
452 insufficient privileges and 320 missing databases. The four
generated cases use more information than the session-only comparison.
They leave the empty-table-list count unchanged.
