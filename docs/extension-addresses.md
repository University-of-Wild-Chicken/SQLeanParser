# Extension ownership and object descriptions

The [address checker](../SQLean/ExtensionContract/Addresses.lean) can
reuse an [extension inventory](extension-ddl.md) for object commands.
Supply `extensionState` with `"tables":[]` and optionally
`"rawModeVariables":[]`. This lookup requires a single consistent
inventory. A table list alone leaves installation and authority open.

## Membership and extension descriptions

PostgreSQL looks up the extension and checks ownership before looking up
the target of an ADD or DROP. In `ALTER EXTENSION tools ADD FUNCTION f()`,
an absent extension gives `42704`. If it is installed and the current
role cannot act as its owner, the result is `42501`. Neither decision
requires the function signature, OID or existing membership. Lean proves
that these errors hold for every matching full object registration.

For an authorized owner the member lookup can still be open.
`ALTER EXTENSION tools ADD DOMAIN int[]` fails because the array type
cannot be a domain. This structural refusal leaves the first SQLSTATE
open. For actual changes to nonrelation membership, supply
[dependency facts](object-dependencies.md) or a full `catalogObjects`
inventory.

A successful `COMMENT ON EXTENSION tools IS 'updated'` returns
`extensionName`, `commentCatalog`, `descriptionChange` and a complete
`outputExtensionState` with the new comment in `installed`. An empty
string and SQL NULL both clear the comment. The checker leaves the
physical extension OID to the full catalog. Lean proves that a second
write supersedes the first and that the update preserves every extension's
name and ownership decision.

## Relation and schema comments

For a name in `closedObjects`, the extension inventory must include all
matching relations and schemas, their owners, schema visibility and every
live user attribute with its physical number. For example, after dropping
the first column of a two-column table `public.t`, the remaining column
`x` can still have attribute number 2. The action for
`COMMENT ON COLUMN public.t.x IS NULL` then deletes the description at
`commentAddress` with catalog `pg_class`, the table OID and `subId` 2.
A missing system attribute remains conditional because a relation ACL
inventory can omit system columns.

The checker returns a single `descriptionChange`. It cannot infer whether
that description already had the requested value. Lean proves the write
for any list of prior comments with matching actor rights. It also excludes
a write when the database, namespace, object kind, attribute or authorization
checks fail. Use [commentState](object-comments.md) for complete description
lists and role, database or tablespace comments.

## PostgreSQL 16.15 verification

The [paired replay](../scripts/check_extension_addresses_cli.py) compares
75 comment commands and 108 membership commands in six combinations of
installation state and role. The fixtures include a shadowed relation, an
inherited owner, a dropped column and an inaccessible schema. Each setting
uses the original and canonical SQL. Nonempty writes independently confirm
the physical address of deletions even when there was no prior description.

Of 1,098 cases previously deferred by parser `62c9b294`, PostgreSQL and
the checker agree on 135 successes and 863 rejections. The 100 remaining
membership changes require further facts. Eight separate controls keep
ambiguous or incomplete inputs conditional.
