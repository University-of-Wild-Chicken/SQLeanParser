# Privileges on closed schemas, languages and default ACLs

The [scope checker](../SQLean/PrivilegeContract/Scope.lean) accepts a
`privilegeScope` alongside one [ownership inventory](partial-privileges.md)
and `"tables":[]`. It uses the same typed GRANT or REVOKE command as the
[expanded ACL checker](object-privileges.md).

A name such as `warehouse` can be known while the list of tables in
`warehouse` remains open. To check

```sql
GRANT SELECT ON ALL TABLES IN SCHEMA warehouse TO sales;
```

supply the `pg_namespace` row, effective schema access, the actor and
recipient roles and every `pg_class` row in that schema. For example,
the following fragment identifies table 42000 and sequence 42001.
Both have a physically NULL relation ACL.

```json
{
  "privilegeScope": {
    "relationSchemas": [["warehouse", [42000, 42001]]],
    "languages": [],
    "defaults": [["pg_class", 42000], ["pg_class", 42001]]
  }
}
```

When the actor owns the table, the result materializes its default ACL
and adds SELECT for `sales`. The sequence keeps its NULL ACL. A later
`REVOKE SELECT` needs [attribute facts](owner-acl-transitions.md) too,
since the command can remove column grants.

## What the inventory establishes

* Each entry in `relationSchemas` lists every `pg_class` OID in the
  named schema, including indexes. This vector must match the registered
  rows up to order. An empty vector closes an empty schema. Omission
  leaves its contents open. ALL TABLES selects ordinary, partitioned and
  foreign tables, views and materialized views. ALL SEQUENCES selects
  sequences. An index and a composite type's relation stay untouched.
* Each pair in `languages` records a `pg_language` OID and its
  `lanpltrusted` bit. When the first language is untrusted, PostgreSQL
  rejects the operation with `42809` after resolving the targets,
  recipients and privilege mask. An absent trust bit leaves the
  operation open.
* Each pair in `defaults` identifies a physically NULL ACL by catalog
  and OID. This observation supports `pg_class`, `pg_type`,
  `pg_foreign_server` and `pg_language`. Every physical default grants
  the owner the object's ordinary rights. Trusted languages and types
  also grant PUBLIC USAGE. An observed empty ACL contains no grants.
  A missing ACL without the corresponding fact remains unknown.
  A matching `relationAclColumns` row can also supply the physical
  default bit for a relation.
* Use complete expanded grants on every object with a stored ACL.
  Use `relationAclColumns` for edited attributes, including live
  system attributes, and for owner revocations that visit them.
  Each registered role's membership and effective permissions must
  describe the current actor.

On success, replace the ownership inventory's object list with
`outputObjectOwners` and the scope with `outputPrivilegeScope`. If present,
use `outputRelationAclColumns` as the next attribute inventory. A column
grant alone keeps the relation's physical default intact. An object-level
write consumes its default marker even if the effective grants are
unchanged.

For example, a non-owner can have ordinary USAGE on a trusted language
through PUBLIC but lack every grant option. A GRANT can then succeed
with a warning and store the existing default ACL. Without ordinary
access, PostgreSQL returns `42501`. The
[authority checker](privilege-authority.md) explains the membership
and implicit data-role facts needed to rule out access.

## Evidence and limits

`expand_exact` proves the selected relation set agrees with every
catalog agreeing on the closed schemas. `NoAccess.first` and
`FieldFailure.first` establish uniform refutations for every possible
first row in a schema scan. `Warning.noGrant` excludes every grantable
entry held by the actor in any agreeing membership completion.
`Checked.successor` relates the re-read ACLs to a valid owner edit or a
permitted operation with no effective edits.

The owner transition covers grants issued directly by that owner.
The non-owner path covers access denials and warning-only operations
on a single nonrelation object. The checker defers competing issuers,
mixed scan failures with uncertain order, missing facts and operations
requiring unobserved attributes. Warning text, security hooks, other
catalog effects and concurrent changes are outside this judgment.

## PostgreSQL 16.15 comparison

The [paired replay](../scripts/check_privilege_scope_cli.py) compares
source and canonical spellings with PostgreSQL under `objectOwners`,
`renameState` and `catalogObjects`. It checks both the SQLSTATE and
the successor catalog, including physical defaults and column grants.

| Command and inventory combinations | Valid | Invalid | Changed ACLs |
| --- | ---: | ---: | ---: |
| Earlier owner and reader cases with added facts | 60 | 141 | 60 |
| Multiple tables and sequences with default or seeded grants | 270 | 72 | 249 |
| Empty schema | 18 | 0 | 0 |
| Schema scan without relation authority | 0 | 30 | 0 |
| Languages, types and foreign servers | 90 | 126 | 75 |
| Total | 438 | 369 | 384 |

These 807 cases count 269 commands in their test contexts under three
registration formats. Each source and canonical pair counts once per
format. The previous binary deferred all 807 with these inputs. The
first row revisits 12 owner and 55 reader cases from the earlier
partial comparison. With the [column authority checker](column-authority.md),
eight of those reader cases now yield `42501` even after removing
the scope facts. The other 59 cases still defer without those facts.
Eight owner column cases already supported with attribute data alone
are excluded. Separate controls exercise malformed or incomplete
facts, lookup order and a chain of ten writes using the previous CLI
result as the next input.
