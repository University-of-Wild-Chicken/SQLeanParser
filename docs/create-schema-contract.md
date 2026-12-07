# PostgreSQL CREATE SCHEMA

The PostgreSQL frontend and `StatementContract.parsePostgreSQL` support standalone `CREATE SCHEMA` declarations with an explicit name, an `AUTHORIZATION` role, or both. All three forms accept `IF NOT EXISTS`. A declaration without an explicit name uses the resolved role's catalog name. Without an authorization clause, the owner is the current user. The SQLite parser rejects these statements.

The typed AST preserves the distinction between a named role, `CURRENT_ROLE`, `CURRENT_USER`, `SESSION_USER`, and `PUBLIC`. The parser handles PostgreSQL UTF-8 identifier folding, quoting, clipping and Unicode escapes. PostgreSQL treats the exact role name `public` specially even if quoted. It rejects the role name `none` in its grammar action. A quoted uppercase name such as `"CURRENT_USER"` denotes a catalog role.

## Environment and successor

Supply a namespace and role snapshot in the `schemaState` property of the existing `--schema` JSON. For example, this snapshot permits `CREATE SCHEMA ledger AUTHORIZATION analyst`.

```json
{
  "tables": [],
  "schemaState": {
    "roles": ["login", "app", "analyst"],
    "sessionUser": "login",
    "currentUser": "app",
    "databaseCreate": true,
    "settableRoles": ["analyst"],
    "namespaces": [{"name": "existing", "owner": "login"}]
  }
}
```

`databaseCreate` is the effective CREATE privilege of the current user on this database. `settableRoles` supplies the roles the current user can become, incorporating transitive SET memberships and superuser rights where applicable. The current user can always assign ownership to itself. The target owner need not have database CREATE. `roles` and `namespaces` supply the complete visible role and namespace inventories for this check. Omitted metadata produces `unsupported`.

The independent `SchemaContract.Transition` relation requires the authorization role to exist, database CREATE, permission to become that owner, an ordinary representable name, and a suitable prior namespace state. PostgreSQL reserves the case-sensitive prefix `pg_` with `allow_system_table_mods=off`. A fresh name creates exactly one namespace with the resolved owner. For an occupied name, `IF NOT EXISTS` preserves all entries and their owners. The database and role permission checks still apply to a skipped statement. Both transitions derive an empty result descriptor. The CLI reports `schemaCreated` and `outputNamespaces` under the `sqlean-pg16-create-schema-v0.1` profile at both contract and checked tiers.

The model assumes standalone execution outside extension installation with an accurate catalog snapshot. It models names and ownership. OIDs, default object ACLs, event triggers and transaction outcome are outside the standalone namespace relation.

## Embedded schema elements

The public typed parser preserves the source order of embedded CREATE SEQUENCE, TABLE, VIEW, INDEX, TRIGGER and GRANT commands. PostgreSQL checks their target namespaces before scheduling them by object kind. Commands within a kind retain their source order. For example, a view can read a table declared later in the same schema statement. IF NOT EXISTS with any embedded command fails with SQLSTATE `0A000`. An explicitly qualified creation target in another schema fails with `42P15`. [PostgreSQL utility transformation](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/parser/parse_utilcmd.c#L3853)

The `sqlean-pg16-schema-elements-v0.1` contract starts at the new namespace and checks each supported child's successor. It reports the new relations, table and view columns, indexes, and sequence settings. Supply `tableNamespace` when name lookup needs the outer session search path. Trigger and privilege effects, dependencies outside the supplied schema, and several storage and constraint forms can return `unsupported`. [Successor and order rules](../SQLean/SchemaElementContract/Spec.lean)

## Evidence

The native gate compares all 50 original CREATE SCHEMA fixtures and the 49 generated inputs that render successfully. PostgreSQL rejects the remaining generated input during raw parsing. The standalone checks compare namespace owners, effective privileges, role resolution, reserved names and conditional skips. The multi-command gate compares child execution order, owners, columns, indexes and sequence parameters against a private PostgreSQL 16 database. [Namespace and authorization checks](../scripts/check_create_schema_cli.py) · [Embedded schema checks](../scripts/check_schema_elements_cli.py)

```bash
python3 scripts/check_create_schema_cli.py --local-bin /path/to/postgresql/16/bin
python3 scripts/check_schema_elements_cli.py --local-bin /path/to/postgresql/16/bin
```

PostgreSQL's parser defines the four productions and role keywords in the pinned grammar. The backend resolves the authorization role and checks database CREATE, ability to assume ownership, system namespace restrictions and existing namespaces. [Pinned grammar](../fixtures/postgresql_grammar/source/src/backend/parser/gram.y) · [CreateSchemaCommand](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/commands/schemacmds.c)
