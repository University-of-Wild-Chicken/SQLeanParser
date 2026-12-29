# Local replication transitions

The compact PostgreSQL 16.15 contract can check publication and subscription
commands against an explicit, reproducible local inventory. For example,
`ALTER PUBLICATION p ADD TABLES IN SCHEMA public` returns `42710` when the
displayed publication already includes `public`. Supplying an empty
`replicationState.publications` in a complete inventory instead returns
`42704` because the target is absent. An application should supply its own
inventory when either the ownership or membership differs.

## Which catalog is checked

The [Lean rules](../SQLean/ReplicationContract/Transitions.lean) apply to
`{"tables":[]}`, optionally with an empty `rawModeVariables` array. The
[existing declaration and missing-table checks](replication-prerequisites.md)
take precedence. The new fallback requires default fuel and excludes extra
metadata, populated table lists and supplied replication inventories.
Omitting the schema altogether keeps the separate initial-catalog rules.

Every statement starts independently as bootstrap superuser `sqlean_test`
in `postgres` with effective search path `pg_catalog, public` and current
schema `public`. The report lists the complete schema inventory, including
a literal schema named `"CURRENT_SCHEMA"`. Unquoted `CURRENT_SCHEMA`
resolves to `public`.

| Command | Initial local state |
| --- | --- |
| CREATE PUBLICATION or SUBSCRIPTION | Empty publication and subscription inventories |
| ALTER PUBLICATION | Owned target on `public` and `pub_test1`, all four DML actions enabled and partition-root publishing off |
| ALTER or DROP SUBSCRIPTION | Owned disabled target with publications `testpub1`, `testpub2`, `remote`, connection `dbname=offline`, no slot, zero skip and origin positions, and default settings |

The assumptions exclude workers, synchronization, event triggers and
concurrent changes. Disconnected CREATE may store a slot name locally.
This gives no evidence of a remote slot, remote publication, successful
transport or worker activation. A disabled target cannot refresh, and
enabling a slotless target fails locally. Requests that require publisher
contact remain outside these rules.

## Reading the result

`staticContract` retains the catalog-independent prerequisites.
`replicationTransition` contains `schemas`, `before`, `after`,
`connectionChanged` and `sqlstate`. Success uses a null SQLSTATE. A changed
connection is visible even when every projected field stays the same.
Static evidence omits connection values. The typed input and SQL replay
records still carry the original SQL, including a synthetic test password
in one upstream regression case.

A Lean receipt binds the chosen starting inventory to the command and
checks well-formedness on both sides. Ordinary edits use the existing
[transition certificate](../SQLean/ReplicationContract/Spec.lean).
Single-setting edits on the inactive subscription additionally model
`disable_on_error`, `password_required`, `run_as_owner`, `streaming`,
`origin` and `synchronous_commit`. The last setting is carried separately
from the legacy supplied-state format. System-table and invalid-port
exclusions reuse the initial-catalog rules. The theorem
`refused_unchanged` proves that a failed step preserves the local state
and the synchronous-commit setting.

## Verification

[The replay](../scripts/check_replication_transitions_cli.py) pins the
source SQL, canonical SQL, typed commands, previous prerequisite reports
and native observations. Counts below refer to distinct commands in the
previously deferred cohort. Both spellings are checked separately.

| Population | Valid | Invalid |
| --- | ---: | ---: |
| 64 upstream publication statements | 50 | 14 |
| 50 upstream subscription statements | 41 | 9 |
| 18 generated grammar cases | 9 | 9 |

Of the 91 successful upstream edits, 82 change the projected catalog or
stored connection and nine preserve it. The 23 failures comprise eight
missing schemas, three duplicate memberships, three missing memberships,
two invalid publication-list removals, five inactive or slotless state
conflicts, one system-table exclusion and one invalid port.

The replay uses a disposable PostgreSQL 16.15 server on a private Unix
socket. Each edit runs in a forced rollback transaction. The gate reads
both local catalogs, schema memberships, replication origins, settings
and slot and worker absence. The invalid port requires top-level
execution and uses a second isolated server with an empty client socket
directory. No publisher is contacted.

```sh
python3 scripts/check_replication_transitions_cli.py --local-bin /usr/lib/postgresql/16/bin
```
