# Extension membership and partial object addresses

The [dependency checker](../SQLean/CatalogObjectContract/Dependencies.lean) accepts
`objectDependencies` alongside one [owner or rename inventory](address-lookup.md)
with explicit closed names and `"tables":[]`. It uses the parsed catalog object
command, including the type spelling, routine identity and extension name.

For example, suppose the owner inventory resolves `f()` to `pg_proc` OID
42000 and `tools` to `pg_extension` OID 42001. The following fragment reports
that the function belongs to no extension.

```json
{
  "objectDependencies": {
    "links": [
      {"address":{"catalog":"pg_proc","oid":42000,"subId":0},"extension":null}
    ]
  }
}
```

With sufficient ownership, `ALTER EXTENSION tools ADD FUNCTION f()` produces
this change.

```json
{
  "memberAddress": {"catalog":"pg_proc","oid":42000,"subId":0},
  "membershipChange": {"extension":42001,"initialPrivileges":"copyCurrentAcl"}
}
```

Apply the change to the addressed row only. Copy the current privileges into
the initial privileges on ADD. On DROP the new extension is null and
`initialPrivileges` is `clear`. The current ACL stays unchanged in both
directions. No prior ACL values or description list are synthesized.

## Evidence and limits

* Each link records an address and an explicit nullable extension OID.
  Omitting the link leaves membership unknown. An ADD to an occupied
  address or a DROP from the wrong extension yields `55000`. The extension
  and its owner are checked before the member.
* For an OID below 16384, supply `emptyPrivileges` indicating whether
  both ACL vectors are empty. Only the closed, superuser-authorized base
  type case with a null ACL and empty vectors is covered here.
* Optional `casts` and `transforms` use the same endpoint and OID rows
  as `catalogObjects`. Only an observed pair or an explicitly closed
  pair in `closedCasts` or `closedTransforms` can settle the pair lookup.
  An earlier endpoint lookup can fail independently.
* With `objectOwners`, optional `members` gives the complete
  `renameState.members` inventory of the registered parent objects. This
  allows trigger, rule, policy and constraint comments without relation
  rename metadata. Omission leaves attached objects unknown. A
  `renameState` already supplies the members and cannot supply them twice.
* Relation and schema membership still need [extension-specific facts](extension-ddl.md).
  A full `catalogObjects` inventory supports complete successor lists.

For each legal catalog agreeing on the relevant registered rows, the
Lean proof constructs a full certificate with the stated address and
description or membership change. A refusal excludes such a certificate.
The proof allows the underlying ACLs on user objects, descriptions and
unreported dependency links to vary.

## PostgreSQL 16.15 comparison

The [paired replay](../scripts/check_object_dependencies_cli.py) starts
from 193 cases deferred by the earlier address comparison. The additional
facts resolve 120 extension changes, 62 cast or transform comments and
11 comments on attached objects. It also checks the 120 reverse commands,
11 absent members and eight operations before and after changing a
function's privileges. Each operation is rolled back and compared on both
the original and canonical spellings. Across 332 supplied contexts, the
previous parser deferred all 332. PostgreSQL accepted 173, reported
`42704` for 35 and `55000` for 124. Controls check missing facts,
conflicting registrations and extension permission precedence.
