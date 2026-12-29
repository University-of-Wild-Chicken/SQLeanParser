# ALTER DEFAULT PRIVILEGES

The `sqlean-pg16-default-privileges-v0.1` profile checks the PostgreSQL 16 template catalog for future tables, sequences, routines, types and schemas. The parser accepts `FOR ROLE|USER`, `IN SCHEMA`, multiple owners, schemas and grantees, PUBLIC, ALL, explicit privileges, grant options and both revoke behaviors. Stored grantors are the template owners. Permission to alter another owner's template follows effective inheritance. PostgreSQL checks that specified namespaces exist and permits changing defaults there even when the actor cannot create an object in them.

For a [symbolic action](default-privilege-actions.md), a table list can
suffice when only the current role is involved. A standalone `schemaState`
adds role and schema names. For a concrete successor, supply `schemaState`, `roleCatalog` with its membership graph and a `defaultPrivilegeState` member of the schema JSON file.

```json
{"database":"appdb","externalObjectClear":["reader"],"rows":[
  {"key":{"owner":"writer","schema":"app","kind":"sequences"},
   "acl":[{"grantee":"reader","privilege":"usage","grantable":false}]}
]}
```

The rows represent the complete database-local `pg_default_acl` inventory. Kind labels are `tables`, `sequences`, `routines`, `types` and `schemas`. A null schema denotes a global template. A null grantee denotes PUBLIC. A global row starts from the built-in ACL, including PUBLIC EXECUTE on routines and PUBLIC USAGE on types. A per-schema row starts empty. The contract removes a row when its ACL returns to that baseline, and preserves an explicit empty global row after privileges are revoked from all default holders. Each changed template and its explicitly named grantees participate in the role dependency projection.

`externalObjectClear` lists roles known free of dependencies on objects outside the current database's default ACL rows, including dependencies in other databases. The membership graph supplies its own dependency facts. Existing objects retain their ACLs. The successor `outputCatalog` includes the changed registry and role clearances. Where a statement also supplies `--sequence-state`, its ordinary sequence-default clearances must agree with the registry. The result emits the updated `outputSequenceState`. Sequence creation checks the resulting clearance and preserves the role dependency just established by its new object. When both the template and expanded `privilegeState` registries are present, CREATE SEQUENCE derives the new object's ACL. It combines the owner's global template (or built-in defaults) with schema grants, preserving grant options and PUBLIC grants. The result includes the new object in `outputPrivilegeState`. Later template revokes preserve privileges already installed on that sequence and retain the resulting grantee dependencies.

The profile describes stable, ordinary, owner-issued PostgreSQL catalogs and successful autocommit. Hooks, event triggers, concurrent operations, locks and execution resources are external. Source/renderer replays inspect expanded ACL entries, row existence, shared role dependencies and privileges on actual new sequences using a private PostgreSQL 16 cluster.
