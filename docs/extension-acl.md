# Extension placement and schema privileges

The [extension placement rule](../SQLean/ExtensionContract/Placement.lean)
checks CREATE on the destination before extension ownership, dependency
cycles and a same-schema shortcut. A role can own the extension and
still lack CREATE. The effective roles in `extensionState.ownedRoles`
must include roles whose privileges are available without SET ROLE.

For each schema registered in `extensionState.objects`, `acl: []`
represents a NULL `pg_namespace.nspacl`. The owner has CREATE by
default. An ACL row with `subId: 0` carries the observed
`nspacl::text[]` items. An empty items list revokes even the owner's
ordinary privileges. Initial extension privileges do not determine
current access.

The [ACL reader](../SQLean/ExtensionContract/NamespaceAcl.lean) checks
the schema mask, separates quoted identifiers containing equals signs,
slashes and doubled quotes, and distinguishes a role named
`PUBLIC` from the empty grantee. For example, `=C/owner` allows
everyone to create objects. A USAGE grant alone does not. A missing
schema row or unrecognized ACL leaves the CREATE bit unknown for a
non-superuser.

`permits_iff` characterizes effective CREATE by a matching grant.
`compatible` supplies a consistent pair of CREATE and membership facts.
`Checked.sound` requires the same decision under every compatible choice
and any subsequent physical move. When a different schema could require
dependency scans, supply the full [physical registration](alter-object-schema-dependencies.md).

The [PostgreSQL comparison](../scripts/check_extension_acl_cli.py)
checks ten ACL variants under two actors across four destinations.
Of 80 previously deferred contexts, 12 succeed without edits, 56
return `42501` and 12 return `55000`. Original and canonical forms
are compared, including a snapshot after each success. The
[earlier placement comparison](../scripts/check_extension_placement_cli.py)
now decides 105 of 108 cases, including five newly established privilege
errors. The other three need a physical move.
