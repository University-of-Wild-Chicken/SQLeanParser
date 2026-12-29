# Role changes from an ownership inventory

The [role checker](../SQLean/RoleContract/OwnerActions.lean) reuses the
actor, session user and observed superuser flags in `objectOwners`,
`renameState.owners` or `catalogObjects.inventory.owners`. Supply one
legal registration with `"tables":[]`. Closed keys are catalog specific.
For example, closing `["pg_authid","client"]` leaves the existence
of a **database** called `client` unresolved.

The [session projection](session-actions.md) can also supply positive role facts. The self-edit checks apply to all three ownership formats. A non-superuser can set or clear their own password. Changing their own Boolean role attributes or connection limit requires privileges they lack.

## Reading a decision

Consider an actor changing a personal setting.

```sql
ALTER ROLE CURRENT_USER IN DATABASE shop SET NAMES DEFAULT;
```

With current user `clerk` connected to `shop`, the action is

```json
{"kind":"settings","role":"clerk","database":"shop","change":"clearEncoding"}
```

This removes `client_encoding` from the matching settings row. Other
settings in that row are preserved, and an empty row is removed.
The active session's current encoding stays the same.

A successful `roleAction` describes how to update a complete catalog
consistent with the projection. A null role denotes ALL and a null
database denotes the database-independent row. A settings `write`
stores the supplied spelling, or removes the key for a null value.
`clearAll` removes the row. A `flags` action overwrites only the listed
flags. `connectionLimit` sets a signed limit. `clearPassword` sets
`passwordFree` to true and `setPassword` sets it to false. Neither
action carries credential bytes. A `create` action inserts a fresh identity with
the reported initial flags and PostgreSQL defaults. The checker reports
`catalogUnchanged` and returns the input as `outputCatalog` only for
a proved no-op. The other actions may leave an already matching catalog
unchanged, which depends on the missing values.

## Scope and proof

* Superusers can set or reset [43 Boolean settings](role-boolean-settings.md) and
  `application_name`, clear the encoding with SET NAMES, or RESET ALL.
  An ordinary user can change their own settings in the same subset
  except RESET ALL, which requires the contexts of all stored entries.
  An ordinary user's database-independent ALTER ROLE ALL is rejected.
  An ordinary [database owner](database-role-actions.md) can change
  defaults for ALL within the owned database.
* An explicit database must be the connected database or a reported
  `pg_database` row. A closed but absent database gives `3D000` after
  scope resolution.
* Superuser-issued ALTER supports Boolean options that leave the
  SUPERUSER flag alone, a single CONNECTION LIMIT, or a single
  [password option](session-actions.md#password-presence-and-planner-defaults).
  ALTER GROUP with one member resolving to the group itself rejects
  ADD with `0LP01`. DROP of that self-membership is a no-op.
* A superuser can create a plain ROLE, USER or GROUP when the
  `pg_authid` name is closed and absent. An existing name gives
  `42710`. DROP of an absent name fails with `42704` or succeeds
  unchanged under IF EXISTS. An active current or session role
  cannot be dropped (`55006`). Other deletions still need dependency
  evidence.

`Checked` carries a `Sound` proof. For every agreeing well-formed role
state with complete membership and settings catalogs, a successful
effect supplies a [Transition](../SQLean/RoleContract/Spec.lean).
A rejection excludes such a transition. The proof uses positive
role and database rows, closed absences and the observed current and
session identities. `Completion.clearSelf` derives absence of any direct
self-edge from graph validity. `Completion.exactGraph` shows that the
graph projection already agrees with the original role state, including
settable-role order. These proofs concern role transitions. Diagnostic
priority and SQLSTATEs are also tested against PostgreSQL. Hooks,
concurrency and commit remain external.

## PostgreSQL 16.15 comparison

The [paired gate](../scripts/check_owner_actions_cli.py) accepts
`--local-bin` and `--binary`. With `--baseline` it requires every counted
pair to have been unsupported. Each pair compares the source and
canonical spelling, typed AST, declarative report and native behavior
in rollback-only transactions. The gate applies successful actions to
the hidden flags, connection limits, password-null flags when visible,
settings and membership edges. It compares the result to the native
successor. It also checks executable replies by outcome and action
kind under each registration.

| Cases across three inventory formats | Valid | Invalid | Changed |
| --- | ---: | ---: | ---: |
| Existing unresolved role commands | 60 | 6 | 9 |
| Explicitly closed absent database | 0 | 12 | 0 |
| Seeded settings and membership, superuser | 228 | 21 | 150 |
| Ordinary role | 72 | 30 | 48 |
| Total | 360 | 69 | 207 |

The 429 pairs use 143 command and inventory combinations before
the three registration variants. The first row overlaps the
[owner lookup](role-ddl.md#reusing-an-object-ownership-inventory)
and [partial privilege](partial-privileges.md) replays. The second
row adds database facts unavailable in those projections. These
counts do not represent changes to bare table-list coverage.
