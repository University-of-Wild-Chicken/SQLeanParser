# Column privileges for a non-owner

The [column checker](../SQLean/PrivilegeContract/ColumnAuthority.lean)
decides single-target column GRANT and REVOKE statements from a complete
[attribute list](owner-acl-transitions.md) and the actor's
[authority facts](privilege-authority.md). For example, suppose a clerk
inherits the roles `readers` and `editors`. The owner gave `readers`
SELECT on `sku` with grant option, and `editors` UPDATE on `cost` with
grant option. The clerk executes

```sql
GRANT SELECT (sku), UPDATE (cost) ON stock TO staff;
```

PostgreSQL records `readers` as grantor for `sku` and `editors` for
`cost`. The reply includes
`"columnGrantors":[["sku","readers"],["cost","editors"]]` and two
entries in `permittedEdits`. The grant on `sku` provides no authority to
delegate SELECT on `cost`.

## Input and successor

Supply `"tables":[]`, one of `objectOwners`, `renameState` or
`catalogObjects`, and `relationAclColumns`. For each registered
relation include every live attribute, the expanded column grants
and the physical default flag for the relation ACL. Include effective
membership for each role named in the ACLs. A known grant can suffice
for access. To infer lack of access, supply effective membership in
both `pg_read_all_data` and `pg_write_all_data` or a regular schema
where the actor lacks USAGE. Both predefined roles would give that
USAGE.

On success, replace the attribute list with `outputRelationAclColumns`.
The object rows in `outputObjectOwners` stay unchanged, including a
physical NULL relation ACL. If the input also includes a
[privilege scope](privilege-scope.md), the output preserves it.
The selected grantor for a column that permits no edits is the actor.
A warning-only response can leave every ACL unchanged.

## Choosing a grantor

* Count each requested privilege once for a given attribute, even with
  duplicate column names or recipients. Each candidate's score counts
  directly held grant options on the whole table or on that attribute.
  The actor wins ties against inherited roles. Ties for first place
  between other roles require their search order and remain open.
* An actor without any grantable requested privilege still needs some
  access to that column. SELECT, INSERT, UPDATE and REFERENCES count,
  including PUBLIC grants and effective data-role permissions. A
  table-level DELETE grant alone does not count. PostgreSQL reports
  `42501` if access fails. An accessible column with no applicable
  grant option can succeed without edits.
* For a new grant option the server checks circularity using the
  column ACL alone. An independent column option granted directly by
  the owner to a different issuer survives the check. If removing
  the recipient's options leaves no possible column option for that
  privilege, the server rejects the grant with `0LP01`. This can happen
  even when the issuer holds that option on the entire relation. If the
  actor is the issuer, the membership facts also rule out help from
  remaining options held solely by unrelated roles.
* A revocation can clear a grant option if no grant by the recipient
  depends on it for that attribute. Commands requiring a search
  through dependent grants remain open, as do mixed table and column
  writes, uncertain error ordering and accepted grants of new options
  to several recipients. The checker models ACL entries and SQLSTATEs.
  Warning text, concurrent effects and security hooks are external.

## Proofs and PostgreSQL 16.15 replay

`Plan.maximum` bounds every eligible role's score in each agreeing
completion. `Plan.authority` proves that every permitted edit has a
matching grant option held by its issuer. `Plan.retained` proves the
converse for each requested privilege and selected issuer.
`Decision.refusal` excludes complete access on an authority failure.
`Checked.successor` connects successful public results to a legal
successor with the projected ACL and unchanged object rows.

The [native comparison](../scripts/check_column_authority_cli.py)
replays both source and canonical spellings and verifies SQLSTATEs,
relation ACLs, expanded column ACLs and effective grantors. The
293 commands in their test contexts are each checked under three
registration formats. All 879 combinations were deferred on parser
`bee3e460`. The 24 original reader cases revisit eight earlier
commands with attribute data and no `privilegeScope`.

| Inputs | Valid | Invalid | Changed ACLs |
| --- | ---: | ---: | ---: |
| Original reader controls | 0 | 24 | 0 |
| No grants or table DELETE alone | 0 | 138 | 0 |
| Column, PUBLIC or relation grants | 114 | 93 | 39 |
| Read-all and write-all roles | 114 | 24 | 0 |
| Split issuers, actor ties and larger masks | 141 | 66 | 69 |
| Previously delegated grants | 27 | 42 | 9 |
| Sequence and view | 36 | 39 | 18 |
| Additional scope supplied | 18 | 3 | 12 |
| Total | 450 | 429 | 147 |

Additional controls cover malformed inventories, omitted memberships,
dependent revocations and unresolved ties. A six-statement chain feeds
each successor to the next command and compares it with PostgreSQL.
[Lean guards](../Tests/ColumnAuthority.lean) also test error precedence,
duplicate and mixed masks and missing authority on one column.
