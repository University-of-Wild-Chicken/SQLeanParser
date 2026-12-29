# PostgreSQL 16.15 role changes from partial session information

## Actions on the current user

With `{"tables":[]}`, the checker can validate certain commands
without knowing the actor's name or privileges. For example,

```sql
ALTER USER CURRENT_ROLE SET NAMES DEFAULT;
```

produces the following `roleAction`.

```json
{"kind":"ownSettings","change":"clearEncoding"}
```

To apply the action, resolve the current user at command entry and
remove `client_encoding` from that user's database-independent settings.
Keep the remaining parameters and delete a row that becomes empty.
The current session's encoding stays the same. If no such row exists,
this can leave the catalog unchanged. The symbolic response omits
`catalogUnchanged` and `outputCatalog` until the prior values are known.

Both CURRENT_ROLE and CURRENT_USER identify that actor. SESSION_USER
can denote someone else. Quoted identifiers such as `"current_user"`
name particular roles. Reference syntax matters for predefined roles.
When pg_monitor is current, the command above succeeds. A written
pg_monitor target gives `42939`.

* SET NAMES with no value and SET NAMES DEFAULT both clear the entry.
  Explicit encodings require separate checks.
* SET, SET TO DEFAULT and RESET on [43 Boolean settings](role-boolean-settings.md)
  and application_name can use the [write action](owner-role-actions.md).
  FROM CURRENT needs a value. RESET ALL can require additional evidence
  about stored settings. IN DATABASE needs a database lookup.
* PASSWORD NULL and the empty string yield `{"kind":"clearOwnPassword"}`.
  A supported nonempty literal yields `{"kind":"setOwnPassword"}`.
  Both actions describe only password presence.

These rules assume a writable session, the standard PostgreSQL user
settings and no external utility or credential hooks. An observed
read-only transaction is checked [before role lookup](../SQLean/UtilityAccess.lean).

## With an observed session

A consistent `sessionSettings` snapshot supplies the actor, session
identity and observed superuser flags. This allows the checker to
instantiate the [role actions](owner-role-actions.md) with concrete names.
For example, a superuser may alter a known user's connection limit.
The membership graph cannot give an ordinary actor ADMIN on itself.
This yields `42501` for self-directed Boolean attribute changes and
connection limits, even when the actor has CREATEROLE. Duplicate options
and invalid limits retain their earlier errors.

An omitted session role supplies no negative evidence.
An optional complete `schemaState` can prove that a role is absent.
Under a superuser this can authorize an insertion, prove that DROP IF
EXISTS does nothing or establish `42704`. It can also resolve a missing
role in GRANT and REVOKE. A role name supplies no database evidence.
A supplied full `roleCatalog` keeps precedence over this projection.

## Evidence

[SelfSound](../SQLean/RoleContract/SessionActions.lean) quantifies over
all current identities, actor entries and prior settings in complete
catalogs. Both privilege branches must produce the same setting action.
The result is a [role transition](../SQLean/RoleContract/Spec.lean)
for every matching input. The session proof transports positive role
observations and any proved absence to the ownership checker.
`noDatabase` excludes database-specific decisions from the session
projection. [Completion.noSelfAdmin](../SQLean/RoleContract/OwnerActions.lean)
uses equality with the effective graph projection to exclude a
self-administered change. Rejections exclude successful transitions.
The [Lean examples](../Tests/SessionActions.lean) cover aliases, default
values, unspecified names and authorization boundaries.

The [paired native gate](../scripts/check_session_actions_cli.py)
checks SQLSTATEs, settings, role flags, password absence, connection
limits and memberships in rollback-only transactions. Each case counts
the source and canonical spellings together. With `--baseline` and
`--binary` pointing to parser `1da6a2eb`, all 865 cases were deferred.
Numbers count command and context combinations, including repeated
commands with different actors or catalogs.

| Inputs | Valid | Invalid | Changed catalog |
| --- | ---: | ---: | ---: |
| Generated commands with an empty table list | 5 | 0 | 0 |
| Generated commands with session settings and role names | 20 | 29 | 3 |
| Table list and empty raw variables, four hidden catalogs | 128 | 0 | 60 |
| Session settings, four actors | 176 | 129 | 97 |
| Three ownership registrations for each of three ordinary actors | 18 | 360 | 0 |
| Total | 347 | 518 | 160 |

The first two rows overlap in statement text. The first row reduced
the [role prerequisite replay](role-ddl.md) from 451 to 446 deferrals
with only a table list. The second row counts the 49 resolved cases
out of 53 previously open nonliteral commands with the supplied
session and role names. The other four require database existence. The [database-specific comparison](database-role-actions.md) supplies the connected name and resolves all four.
Additional controls check a full pg_monitor catalog, explicitly written
reserved names, missing facts, invalid snapshots and read-only priority.

## Password presence and planner defaults

For a single PASSWORD or ENCRYPTED PASSWORD option, the
[declaration proofs](../SQLean/RoleContract/Spec.lean) show that
`selfPassword` applies under either privilege level. `setPassword` covers
an observed superuser acting on a known ordinary role name. A named
self-target needs evidence of the actor's identity. The flag
`passwordFree` is false for a stored password and true for absence. The effect never includes the literal. The SQL text,
AST and rendering still contain it. Possible encoded verifiers remain
outside the contract, as do external password policy hooks.

For planner defaults, [planner_of_key](../SQLean/RoleContract/Settings.lean)
embeds the three previously supported keys into the stock planner set.
The literal keeps its input spelling in `pg_db_role_setting`. The key
uses the canonical lowercase name. RESET and SET TO DEFAULT remove that
entry. Neither operation changes the running session. FROM CURRENT
requires one of the three effective values carried in the role settings
snapshot. An ordinary user's RESET ALL still needs evidence about every
stored entry.

The [paired gate](../scripts/check_role_attribute_actions_cli.py)
selects 18 additional planner switches from PostgreSQL 16.15
`pg_settings` and uses disposable NOLOGIN roles. It compares each
original and canonical spelling in a separate rollback. With
`--baseline --binary` pointing to the preceding build, all 857
command and context combinations were deferred.

| Case | Valid | Invalid | Changed projection |
| --- | ---: | ---: | ---: |
| Password presence, five partial catalog formats | 568 | 0 | 284 |
| Planner defaults with table list, session or full catalog | 271 | 18 | 217 |

The full-catalog planner cases include an ordinary user's RESET ALL
and one invalid Boolean per new key. The invalid value `'o'` gives
`22023`. The [Lean tests](../Tests/RoleAttributeActions.lean) also
check read-only sessions, distinct identities, unsupported verifiers
and missing current values. The two generated literal pairs in the
[role cohort](role-ddl.md) remain Parse-only on PostgreSQL. Their
symbolic transitions left 444 deferrals with only a table list.
The proofs for [CREATE GROUP](role-creation.md) and [DROP ROLE](role-removal.md)
now cover two more cases, leaving 442 deferrals.
