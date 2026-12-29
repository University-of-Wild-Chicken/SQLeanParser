# Conditional owner grants and revocations

Consider an owner adding CREATE on two schemas.

```sql
GRANT CREATE ON SCHEMA sts_sch1, sts_sch2 TO regress_stats_user1;
```

PostgreSQL resolves both schema names before checking the grantee.
If the second schema and the role are both missing, the command fails
with `3F000`. If both schemas exist and the role is missing, the error
is `42704`. On success each schema receives its own CREATE grant. A
prior grant option survives the ordinary GRANT.

## Static contract

The compact input `{"tables":[]}` leaves the schema names, ownership,
roles and ACLs open. For this command the report has status `valid`
for a **conditional effect** and resolution `conditional-owner-acl`.
The `privilegeState` obligation remains. There is no concrete output
catalog or assertion that either schema exists. The action records the
missing-target and missing-grantee SQLSTATEs, the grantor and the
following two slots.

```json
[
  {"name":"sts_sch1","privilege":"create","grantee":"regress_stats_user1"},
  {"name":"sts_sch2","privilege":"create","grantee":"regress_stats_user1"}
]
```

A null grantee denotes PUBLIC. ALL expands according to the target
class. The four possible operations are ordinary grant, grant with
option, revoke the privilege, and revoke only its option. Each acts
on existing expanded ACLs. Unrelated grants remain in place.

The [Lean action](../SQLean/PrivilegeContract/DirectActions.lean) covers
one named recipient or PUBLIC on a nonempty list of databases, ordinary
schemas, tablespaces, foreign data wrappers, foreign servers, or the
trusted languages SQL and PL/pgSQL. The current user must own every
resolved target. Every grant on the selected objects must come directly
from that owner. CASCADE then has no downstream grants to remove.
An explicit grantor, multiple recipients, reserved schema names, or
grant options for PUBLIC fall outside this action.

`Action.iff_success` relates the evaluator to `PrivilegeContract.Valid`
in both directions. For every matching completion, the full successor
is determined by the slot edits. The completion requires a well-formed
state and direct ownership on successful lookup. The interpretation
of failed lookups as absence requires complete catalog information.
Supplying `privilegeState` invokes the concrete checker first. A missing
object in a partial projection still needs `closedPrivilegeNames` to
justify an absence diagnostic.

## PostgreSQL 16.15 replay

The [test](../scripts/check_direct_acl_actions_cli.py) pins 66 of the
95 upstream statements that previously deferred with `acl.state`.
It covers 26 schema commands, 12 each for foreign servers and wrappers,
10 database commands, five language commands and one tablespace command.
These produce 83 privilege slots across 37 objects. The other 29
statements remain outside this compact action.

Each row counts the same 66 statements once. Every original and
canonical spelling runs independently inside a transaction that rolls
back. For successes, the test compares the complete expanded ACL
against both the compact action and the supplied-state checker.

| Fixture | Success | Missing schema | Missing database | Other missing object or grantee |
| --- | ---: | ---: | ---: | ---: |
| Only the public schema and SQL language from the target set | 3 | 25 | 10 | 28 |
| All targets, named recipients absent | 13 | 0 | 0 | 53 |
| All targets and recipients | 66 | 0 | 0 | 0 |
| Existing grants, grant options and unrelated grants | 66 | 0 | 0 | 0 |

Additional controls switch the effective owner, remove only a grant
option, exercise a missing second schema, and add a delegated grant.
In the delegated case PostgreSQL rejects RESTRICT with `2BP01` and
accepts CASCADE. The supplied direct-owner checker defers both cases.

Run from the repository root with psycopg 3 and a PostgreSQL 16.15
binary directory. The test creates a disposable cluster. Pass
`--baseline` with the preceding executable to verify the earlier
deferrals against the same database observations.

```sh
python3 scripts/check_direct_acl_actions_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/direct-acl-actions.json
```
