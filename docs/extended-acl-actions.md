# Conditional routine, large object and parameter grants

Consider granting two privileges on one large object.

```sql
GRANT SELECT, UPDATE ON LARGE OBJECT 1004 TO regress_priv_user2;
```

With `{"tables":[]}`, the checker returns a `conditional-owner-edit`.
Its `effect` names OID 1004 and lists one slot per requested privilege
for the named recipient. The operation adds each missing privilege and
preserves any existing grant option. The effect applies only after
successful binding and authorization. In a fresh database the same
command fails with `42704` because the object is missing.

## Scope and evidence

The [Lean checker](../SQLean/ExtendedPrivilegeContract/Actions.lean)
uses the compact rule when the caller supplies an empty table list
and optionally an empty `rawModeVariables` list. The report retains
the original target syntax, grantees and inventory obligations.
The [supplied-state checker](object-privileges.md) takes precedence
when the user provides the catalogs.

* Routine targets retain ordered input types. An omitted argument list
  needs a unique visible match of the requested kind. Schema targets
  require every matching routine. A null routine ACL starts with EXECUTE
  for both the owner and PUBLIC.
* Large object targets carry the converted 32-bit OIDs. Their owner
  defaults to SELECT and UPDATE privileges.
* Parameter names are folded to lower case before alias lookup. REVOKE
  skips absent parameter ACLs. GRANT requires a registered parameter or
  valid custom name. A result equal to the bootstrap owner's default
  removes the stored row.

A completion supplies the effective search path, role and type bindings,
target identities, parameter registrations and existing grants. The actor
must be the owner or a superuser acting as owner. Existing grants must be
direct owner grants. The execution environment must remain stable. Both
inventories must satisfy the concrete legality judgment.

`Program.exact` proves that evaluating the slot edits after lookup gives
the same result as the concrete transition, including failures.
`Program.iff_success` relates this evaluation to the registered certificate.
`unrelated_many` proves that the slot sequence preserves records for every
unmentioned recipient and privilege. `Plan.excludes` rules out a certificate
for an inadmissible mask in any completion. For instance, USAGE is
inadmissible on a function. The compact diagnostic `extended_privilege.mask`
leaves the first SQLSTATE open because target and role lookup come first.

## PostgreSQL 16.15 comparison

The [gate](../scripts/check_extended_acl_actions_cli.py) checks 125
previously deferred upstream commands in source and canonical form.
There are 84 routine commands, 28 parameter commands and 13 large
object commands. The checker derives 121 conditional actions and
refutes three USAGE requests on routines and one INSERT request on
a large object.

| Independent snapshot | Successes | Errors |
| --- | ---: | ---: |
| Initial database | 10 | 115 |
| Installed targets, roles and a procedure | 119 | 6 |
| Existing grants, a function replacing the procedure and an extra registered parameter | 118 | 7 |

Each action succeeds in at least one snapshot. Each refutation produces
`0LP01` after prerequisite lookups succeed. The test compares stored
ACLs against an independent application of the compact edits and against
the complete checker. Failed operations compare the concrete SQLSTATE.
Every operation runs in a transaction that rolls back. Additional
controls distinguish a delegated RESTRICT failure from CASCADE success
and require the direct-owner checker to defer both cases.

```sh
python3 scripts/check_extended_acl_actions_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/extended-acl-actions.json
```

Use `--baseline` with the prior executable to replay the original deferrals.
The gate compiles a [test parameter registration](../fixtures/parameter_privileges/registered.c)
for a disposable PostgreSQL backend.
