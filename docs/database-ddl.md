# PostgreSQL database DDL

The `sqlean-pg16-database-ddl-v0.1` profile checks standalone database commands against a cluster role and database snapshot. Its certificate relates the typed statement and the supplied before/after role, database and persistent setting catalogs.

- CREATE DATABASE supports a fresh name, a named OWNER, a TEMPLATE, IS_TEMPLATE, ALLOW_CONNECTIONS and CONNECTION LIMIT. The default source is template1. The default owner is the current role. The new database has default ACLs, permits connections, starts with unlimited connections and is an ordinary database unless the command overrides those attributes.
- ALTER DATABASE supports the three connection/template attributes, RENAME TO, OWNER TO, SET TABLESPACE, REFRESH COLLATION VERSION and the three persistent Boolean settings described in [the role contract](role-ddl.md). Database settings use the same typed SettingsUpdate as ALTER ROLE ALL IN DATABASE. The caller can modify them as the database owner, through effective inherited ownership, or as a superuser.
- DROP DATABASE supports IF EXISTS. FORCE can receive a certificate for an already idle, clear database. Terminating live sessions needs a separate operational model.

Both CREATE and rename require the current role's CREATEDB attribute or superuser authority. Creating on behalf of another role requires the ability to SET ROLE to that owner. Copying a database outside the template set also requires ownership of the source. An explicitly supplied membership graph accounts for indirect ownership through inherited privileges. Renaming or dropping the current database and disallowing its connections are rejected. Changing the owner of the current database or transferring a database with explicit ACL entries remains unsupported. Repeating the existing owner leaves the catalog unchanged.

## Catalog input

Use the existing schemaState and roleCatalog described in [role DDL](role-ddl.md). Add `databaseInfo` to `roleCatalog.settings`. Its entry names must agree with the settings layer's database list. For example, one entry for a C-locale UTF-8 database could be represented as follows.

```json
{
  "current": "postgres",
  "entries": [{
    "name": "postgres",
    "owner": "root",
    "isTemplate": false,
    "allowConnections": true,
    "connectionLimit": -1,
    "defaultAcl": true,
    "layout": {
      "encoding": "UTF8",
      "tablespace": "pg_default",
      "provider": "c",
      "collate": "C",
      "ctype": "C",
      "icuLocale": null,
      "icuRules": null,
      "collationVersion": null,
      "actualVersion": null
    },
    "quiet": true,
    "dropReady": true,
    "cloneReady": true
  }]
}
```

The database inventory records a projection of pg_database. defaultAcl describes whether datacl is null. The layout records the database encoding, default tablespace, provider, collate/ctype names, ICU locale and rules, the stored collation version and the corresponding current library version. The clone rule checks a stored template version against that library version and derives the clone's version. New settings rows and database-level privileges are not copied from the source. A rename moves all recorded database-specific settings to the new name. A drop removes them. Role rename also changes the displayed owner in every registered database.

quiet attests that the target has no *other* backends or prepared transactions. dropReady attests the absence of replication slots, subscriptions and external blockers. cloneReady attests that the template files, tablespace, locale, provider and encoding can be copied with the stock PostgreSQL 16 defaults. The checker uses these observations as supplied facts. The CLI returns unsupported when a required clearance is unavailable. The output includes positive role dependency clearances only where they remain justified. Acquiring ownership clears a role's prior claim that it has no dependencies. Deleting a database by itself does not establish that its former owner is globally free of dependencies.

The profile describes a standalone committed catalog operation. Files, table contents, OIDs, transaction IDs, disk capacity, hooks, concurrent sessions, physical replication, and concurrent operating-system changes are outside the state projection. PostgreSQL runs CREATE DATABASE and DROP DATABASE outside transaction blocks. The native gate sends these commands separately in a disposable cluster. It reads pg_database, pg_db_role_setting, role membership and privilege catalogs and compares original and rendered sources. See [PostgreSQL 16.15 dbcommands.c](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/commands/dbcommands.c).


Explicit encoding and libc locale options receive a clone certificate when they match the template. The checker accepts the WAL_LOG and FILE_COPY strategies under the supplied clone clearance. REFRESH COLLATION VERSION compares the stored version with the supplied current library version and updates the catalog entry.

For `ALTER DATABASE archive SET TABLESPACE fast`, the top-level schema JSON can supply a destination observation such as `"databaseMove": {"database":"archive","destination":"fast","present":true,"createAllowed":true,"occupied":false}`. Occupancy describes whether the target database already has relations in that tablespace. The native gate moves populated databases and checks the default tablespace and data afterward. The transition retains the source encoding, locale, owner and settings. [Native database replay](../scripts/check_database_ddl_cli.py)

## Database option conversion and error order

The [option decoder](../SQLean/DatabaseContract/Spec.lean) maps the
typed statement to the command used in a database transition. PostgreSQL
requires an integer token for CONNECTION LIMIT. A decimal literal, quoted
number or magnitude above 2,147,483,647 yields `42601`, including a
negative literal whose unsigned token already exceeded that bound.
A representable limit below -1 yields `22023`. Duplicate options take
precedence over that lower-bound check. Numeric Boolean flags accept
integer tokens 0 and 1. Quoted digits are string inputs and fail the
Boolean conversion.

A singleton numeric ALTER DATABASE TABLESPACE option uses the resulting
destination name for `databaseMove`. An observation naming a different
database or destination leaves the move unresolved. CREATE DATABASE
resolves a named owner before checking CREATEDB. ALTER DATABASE
OWNER TO resolves the requested role before looking up the database.
With a missing role and a missing database this yields `42704`.
Diagnostics also distinguish a missing database (`3D000`), duplicate
database name (`42P04`) and insufficient privilege (`42501`).

The [generated database replay](../scripts/check_database_production_pairs_cli.py)
checks both assurance tiers and both SQL spellings against PostgreSQL
16.15. The private cluster supplies a current superuser or a role without
CREATEDB or ownership, a complete database inventory, stock template
layouts and separate destination observations. Successful commands
compare committed `pg_database` and `pg_db_role_setting` projections along
with roles and privileges.

| Supplied inventory | Generated valid | Generated invalid | Controls valid | Controls invalid |
|---|---:|---:|---:|---:|
| Target absent | 6 | 54 | 3 | 41 |
| Target present | 20 | 40 | 13 | 31 |
| Target present, unprivileged actor | 1 | 59 | 0 | 44 |

Each row covers the same 60 generated pairs and 44 controls.

## Table-only input

With only a validated table list and optional empty `rawModeVariables`,
33 generated pairs fail the early option checks. The database
[prerequisite rules](../SQLean/DatabaseContract/Prerequisites.lean)
exclude one more. Renaming a database to its own name requires that name
to be both present and fresh. The first PostgreSQL error depends on the
catalog and actor. The 26 remaining pairs carry a
`database-prerequisites` contract and stay unsupported. The controls
have 20 early errors, two declaration errors and 22 open results. The
declaration errors cover a move into the stock `pg_global` tablespace
and a move mixed with database attributes. The profile assumes the
built-in global tablespace retains that name.

The report identifies the operation after option decoding, the target,
the requested owner or template and the destination of a move. The Lean
theorem `Report.required` relates that operation to necessary conditions
for a certificate, including an absent target for a skipped guarded drop
or a matching move site for a change of tablespace. No role, template or
target absence follows from an empty table list.

Four extra positive replays supply the missing named owner and three
fresh destinations named `witness_1`, `1.25` and `true`. The directories
belong to the disposable PostgreSQL cluster. Across the original and
extra inventories each of the 26 open generated pairs succeeds at least
once and fails at least once, in both original and canonical SQL.
