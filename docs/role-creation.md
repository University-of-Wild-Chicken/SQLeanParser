# Conditional role creation in PostgreSQL 16

With `{"tables":[]}`, a command such as

```sql
CREATE USER reader NOINHERIT CREATEDB;
```

has a conditional effect. A new user starts with LOGIN and INHERIT.
NOINHERIT removes the latter. The new role has CREATEDB and LOGIN,
no password, no expiry and the default connection limit of −1.
The name must be free. The creator must have CREATEROLE and CREATEDB
or be a superuser. The report carries these conditions in `roleEffect`
and retains the lookup obligations under `rolePrerequisites`. It supplies
no `outputCatalog` because the actor and existing roles are unknown.

The [Lean proof](../SQLean/RoleContract/Creation.lean) covers Boolean
options and omitted options for CREATE ROLE, USER and GROUP. For every
admissible plan, `possible_iff` characterizes when the role transition
exists, `exact_effect` fixes its successor and `registers` gives the new
flags and password absence. The [certificate](../SQLean/RoleContract/CreationJson.lean)
also requires a well-formed witness with a current actor. The witness
proves that the prerequisites can hold. It supplies no facts about the
caller's actual privileges.

For a non-superuser creator, the model needs the membership graph and
the effective `createrole_self_grant` setting to compute the successor.
The bootstrap role grants ADMIN to the creator with INHERIT and SET
disabled. A self-grant of INHERIT or SET records the creator as a
separate grantor. Creating a superuser requires a superuser. Granting
CREATEDB, REPLICATION or BYPASSRLS requires each corresponding positive
attribute unless the creator is a superuser.

A reserved `pg_` name excludes creation. A supplied complete name
inventory in `schemaState` also rules out creating a duplicate or
dropping an absent name without IF EXISTS. The [missing-name proof](../SQLean/RoleContract/Spec.lean)
uses well-formedness to connect role entries to that inventory.
`role.no_transition` leaves the first SQLSTATE open. For instance an
ordinary actor may fail the permission check before PostgreSQL checks
the name. A vacant name alone supplies no authority. Guarded drops
and declarations with other attributes retain the existing checks.
When the caller supplies the full role catalog the ordinary transition
checker determines the concrete outcome.

The [native comparison](../scripts/check_role_creation_effects_cli.py)
replays both spellings of 224 upstream creation commands with four
actors in isolated PostgreSQL 16.15 transactions. It checks effective
flags, defaults, membership grantors, duplicate creation and rollback.
The compact judgments include 220 conditional creations and four
reserved names. The [role removal proof](role-removal.md) subsequently covered 258
single-name drops in the same profile. With the initial database's complete role names, the
comparison excludes 230 unguarded drops and keeps 28 IF EXISTS commands
open. Each drop runs with a superuser and an ordinary role.
