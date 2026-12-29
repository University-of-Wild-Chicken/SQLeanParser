# Extension installation, updates and membership

With an empty table list, the [stock package projection](package-file-actions.md)
can check reviewed install and update paths under explicit conditions
on the server and the scripts. The full-state rules below apply when
the caller provides `extensionState`.

`sqlean-pg16-extension-v0.1` checks `CREATE EXTENSION [IF NOT EXISTS]`, `ALTER EXTENSION ... UPDATE [TO version]` and `ALTER EXTENSION ... ADD/DROP` for schemas, ordinary or partitioned tables, views, materialized views, foreign tables and sequences. Supply the database-local inventory under `extensionState` in the JSON file passed to `--schema`. A successful `--assurance contract` result includes `outputExtensionState`.

For installation and update, the input carries effective version-specific control parameters, the default version and the exact source of each install or update script. The checker certifies a direct install or a single direct update when its script contains only ASCII spaces, tabs, newlines or carriage returns. It checks the chosen version and namespace, fixed-schema constraints, installed prerequisites, ownership and the superuser or trusted-extension privilege rules. The successor records the owner, namespace, version, relocatability, required extensions and installation comment. The CREATE IF NOT EXISTS branch and the update-to-current-version branch follow the server's different checks and ordering. Scripts with SQL statements, indirect update paths, recursive installation and implicit creation of a missing fixed schema require additional rules.

For membership, the input supplies stable PostgreSQL object addresses, physical column numbers and ACLs, existing memberships, configuration table OIDs and initial privileges. The checker resolves each name under the effective search path and requires ownership of the extension and target. ADD copies the object's ACLs, including column grants, into its initial privileges. DROP removes the extension membership, its initial privileges and any configuration-table registration. The relation and its current grants remain available after the membership is removed. The profile bounds member edits to user objects with OIDs at least 16384. The namespace that contains an extension cannot become its member.

The extension projection assumes complete inventories of installed extensions, version data for registered packages, and resolution for the names in `closedObjects`. The snapshot supplies effective role and namespace privileges. Server files must match the supplied script bytes and controls. Object OID allocation during installation, changes to other database catalog projections, concurrent catalog changes, hooks and event trigger execution are outside this judgment.

The native replay creates a private copy of the PostgreSQL installation layout and provisions three fixture packages and a configuration-table package there. It checks SQLSTATEs and compares committed `pg_extension`, `pg_depend` and `pg_init_privs` projections. PostgreSQL's installed PL/pgSQL extension provides a separate check of the guarded-create and update-to-current-version paths. See [the native gate](../scripts/check_extensions_cli.py) and [PostgreSQL 16 extension commands](https://www.postgresql.org/docs/16/sql-alterextension.html).

## Table-only extension checks

With only a validated table list and optional empty `rawModeVariables`,
the [extension prerequisites](../SQLean/ExtensionContract/Prerequisites.lean)
exclude unguarded creates with repeated options and updates with more
than one target version. An installed extension can skip option checks
on a guarded create. The report keeps the written schemas, versions and
cascade count, and identifies a membership target when present.

The [registration replay](../scripts/check_utility_registration_pairs_cli.py)
checks 26 generated pairs. Two declarations fail in every registered
case. Their first SQLSTATE varies with installation state. Each of the
24 open declarations has a native success and failure in different
inventories. The 86 registered comparisons include an absent package,
a private package with empty scripts, updates and added or removed
members. Four additional controls exercise repeated options on guarded
and unguarded creates.
