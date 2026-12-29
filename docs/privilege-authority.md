# Non-owner GRANT and REVOKE

The [authority checker](../SQLean/PrivilegeContract/Authority.lean) uses
the [ownership inventory](partial-privileges.md) for an ordinary actor
who neither owns nor inherits the owner of the object. It distinguishes
ordinary access from permission to grant a particular privilege.

Suppose the owner grants SELECT with grant option to the role
`sales`. A clerk inherits `sales` and has no other grant options.
The clerk executes

```sql
GRANT SELECT, UPDATE ON stock TO customer;
```

PostgreSQL stores a SELECT grant issued by `sales`. UPDATE is omitted.
The result lists `sales` as `effectiveGrantor` and the one request in
`permittedEdits`. If the clerk holds only ordinary SELECT, the same
command succeeds with a warning and no change. If the clerk has no
privileges on the table, PostgreSQL rejects the command with `42501`.

## Deciding authority

Supply one of `objectOwners`, `renameState` or `catalogObjects` together
with `"tables":[]`. Every target must resolve to the same physical object.
The checker visits grantor, targets, recipients and mask before it
examines authority. The [column checker](column-authority.md)
handles column-only commands by a non-owner. The
[owner checker](owner-acl-transitions.md) handles direct owner edits.

* For a schema, `usableSchemas` and the actor's `createSchemas` report
  effective USAGE and CREATE. For a foreign data wrapper, `useWrappers`
  reports USAGE. These lists can establish lack of access even if the
  ACL is omitted.
* For a relation, a separately grantable type, a domain or a foreign
  server, ordinary access can come from PUBLIC or any role marked
  `inherited` for this actor. The ACL must be expanded. On a relation,
  a matching `relationAclColumns` entry can instead certify the physical
  default ACL. To exclude implicit relation access, supply both
  `pg_read_all_data` and `pg_write_all_data` role rows, or show an
  ordinary schema on which the actor lacks USAGE. Either data role
  would confer that USAGE. `Completion.no_data_role` proves the
  exclusion for every membership assignment respecting that rule.
  The `inherited` flag is effective role USAGE, including indirect
  membership. A missing role stays open when every observed ordinary
  schema is usable. The [additional replay](symbolic-privileges.md)
  exercises both the exclusion and its controls.
* PostgreSQL checks absence of authority before it considers
  `WITH GRANT OPTION` for PUBLIC. That combination gives `42501` with
  no access and `0LP01` with ordinary access.

## Grantor and successor

A positive decision requires an explicit object ACL of direct owner
grants. For each requested privilege the checker finds all roles whose
grant option the actor inherits. Across the whole request there can be
at most one such role. With none, the current actor remains the grantor
and the effective edit list is empty. Otherwise the checker retains
precisely the edits that role can issue. It reports the expanded ACLs
in `outputObjectOwners` and preserves any supplied
`outputRelationAclColumns`. Requests can be repeated even when the
corresponding ACL slot occurs only once.

The checker leaves competing grantors, new grant options and writes
requiring updates to effective schema or wrapper rights open. A
revocation that could visit column grants requires an attribute
inventory with empty column ACLs. Warning text, security hooks and
concurrent changes are external to the judgment.

`access_exact` proves the effective access result for every agreeing
completion. `Denied.excludes` rules out a permitted edit on rejection.
`Transition.authorized` proves that every retained edit has a grant
option for its issuer. `Transition.successor` relates the reselected
object to the restricted edit sequence, and `Transition.no_option`
proves equality of the whole input and output when no edit is allowed.

## PostgreSQL 16.15 replay

The [native comparison](../scripts/check_privilege_authority_cli.py)
pairs original and canonical input under the three registrations. The
23 catalogs contribute 272 commands before the registration variants,
or 816 command and registration pairs. Every pair was previously
deferred. PostgreSQL accepts 501, including 78 with changed ACLs, and
rejects 204 with `42501` and 111 with `0LP01`. The comparison checks
the successor ACLs including grantor identities, column ACLs and the
unchanged flag. Separate controls exercise omitted facts, error priority
and a split grant-option mask. The
[existing ownership replay](partial-privileges.md) has its own counts.
