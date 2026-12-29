# PostgreSQL bulk ownership

The PostgreSQL parser accepts `REASSIGN OWNED BY role [, ...] TO role` and `DROP OWNED BY role [, ...] [RESTRICT | CASCADE]`. The typed AST keeps role lists, special role references and drop behavior. PostgreSQL defaults to RESTRICT. CASCADE and RESTRICT can also be ordinary role names at positions inside the role list. The two statements have public checked and declarative reports under `sqlean-pg16-bulk-ownership-v0.1`. [PostgreSQL grammar](../fixtures/postgresql_grammar/source/src/backend/parser/gram.y) · [Lean declaration](../SQLean/OwnershipContract/Spec.lean)

Pass a `--schema` document with `tables` and an `ownershipState` field. For example, this input models one schema owned by a worker.

```json
{
  "tables": [],
  "ownershipState": {
    "database": "postgres",
    "currentUser": "root",
    "sessionUser": "root",
    "roles": ["root", "worker"],
    "superuser": true,
    "inherited": ["root", "worker"],
    "pinned": ["root"],
    "clearRoles": ["worker"],
    "objects": [
      {"id": {"kind": "schema", "schema": null, "name": "app"}, "owner": "worker", "columns": []}
    ],
    "acl": []
  }
}
```

Each successful report includes the successor `outputOwnershipState` and an empty statement result. The registry represents user schemas and ordinary standalone tables in the connected database, together with shared databases and tablespaces. Each object records its owner. Table objects also record their columns and containing schema. Object and column ACL rows use the expanded grantor, grantee, privilege and grant-option representation from the object privilege contract. The example uses an empty explicit ACL projection. Native comparisons expand the effective default ACL when a catalog ACL is null. [Public API](../SQLean/StatementContract.lean) · [ACL types](../SQLean/PrivilegeContract/Spec.lean)

The session supplies the effective privileges of the current role, including inherited memberships as reported by `pg_has_role(..., 'USAGE')`. Both commands require these privileges for every source. A transfer requires them for the recipient as well. Source roles must exist and be unpinned. PostgreSQL rejects PUBLIC and an unknown role with 42704, insufficient effective privileges with 42501, and a pinned source with 2BP01. [PostgreSQL role checks](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/commands/user.c)

REASSIGN changes object ownership and replaces the old owner in grantor and grantee slots of the transferred object's ACLs. Grants that coincide after substitution merge their grant options. A grant to the old owner on someone else's object survives. Ordinary table transfers support a non-superuser who meets the role checks. Transfers of other object classes require a superuser in this profile because PostgreSQL can perform additional class-specific authority checks. [PostgreSQL ownership dispatch](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/catalog/pg_shdepend.c) · [ACL ownership substitution](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/utils/adt/acl.c)

DROP removes local objects owned by the selected roles. RESTRICT rejects a selected schema with a surviving table. CASCADE also removes that table. Shared databases and tablespaces survive. Owner-authorized grants to a selected grantee on surviving objects are revoked. A non-superuser can receive warnings and retain ACL rows when PostgreSQL cannot revoke a privilege through that user. The checker returns unsupported for this authority case and for affected outgoing grant chains. [Dependency and ACL handling](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/catalog/pg_shdepend.c)

For every role in `clearRoles`, the caller attests that this inventory covers the operation's affected ownership, grant and dependency rows. The projection omits role-grantor dependencies, policies, default ACLs, other object classes, foreign and inherited tables, and dependents beyond schema containment and automatic implementation objects. Objects in other databases stay outside the local deletion set. Locks, event triggers, concurrent changes and successful commit are external. A missing clearance yields `ownership.dependencies`.

The native gate compares both spellings of each command to PostgreSQL 16, including real `pg_class`, `pg_attribute`, `pg_namespace`, `pg_database` and `pg_tablespace` rows and their expanded ACLs. It also reparses the unchanged statements from the pinned engine regressions. [Native comparison](../scripts/check_ownership_cli.py) · [Lean tests](../Tests/Ownership.lean)

## Table-only ownership checks

The `bulk-ownership-prerequisites` report retains source role order,
repeated roles, the recipient and CASCADE. Its
[necessary conditions](../SQLean/OwnershipContract/Prerequisites.lean)
require authorization, unpinned sources and dependency clearance.
REASSIGN also checks recipient privileges and object classes. DROP
requires containment and ACL checks for the surviving objects.

The [registration replay](../scripts/check_utility_registration_pairs_cli.py)
covers nine generated pairs in 19 registered comparisons. The fixtures
separate a local owner, a pinned bootstrap role and a session acting as
its own recipient. All nine remain open with only table metadata. Each
has both a success and a failure under the registered inventories.
