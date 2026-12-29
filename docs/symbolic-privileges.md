# PostgreSQL 16 privilege changes with missing facts

## An unreported object ACL

An owner can grant USAGE on a schema without knowing whether the
recipient already has USAGE. An ownership inventory can decide the
statement while leaving the initial ACL unspecified. For example,

```sql
GRANT USAGE ON SCHEMA sales TO clerk;
```

adds an owner-issued USAGE entry if absent. If the same entry already
carries a grant option, it keeps that option.

The [symbolic checker](../SQLean/PrivilegeContract/Symbolic.lean) reads
one of the [three ownership registrations](partial-privileges.md).
The names, namespace visibility, owner, explicit grantor, recipients
and privilege mask must resolve. The actor must own every target and
the ACL field of each target must be null. This field signals an
unreported ACL. It leaves open whether PostgreSQL stores a physical
default or an explicit ACL.

Supported objects are ordinary schemas, databases, tablespaces,
foreign data wrappers, foreign servers, domains
and ordinary named types including composite row types. Implicit
arrays and targets in system schemas are excluded. GRANT accepts
named recipients, role aliases and PUBLIC. A grant option for PUBLIC
is rejected with `0LP01`. REVOKE is limited to the owner and PUBLIC.
Ownership supplies implicit grant options even after revocation.
PUBLIC cannot have grant options. The checker defers other recipients
whose outgoing grants might depend on the rights being revoked.

A valid report returns `objectAclAction` with the typed `edit` and an
ordered `requests` list. Interpret it on the expanded ACL, including
the physical defaults when applicable. Each request specifies object,
grantee, grantor and privilege. GRANT inserts or upgrades the grant,
REVOKE removes it, and REVOKE GRANT OPTION FOR clears just the option.
Refresh effective privileges after applying the changes. The report
omits the absolute successor and the unchanged flag.

`Action.complete` proves a full `PrivilegeContract.Valid` transition
for every well-formed completion with the projected objects and roles
and direct owner grants. `Action.unique` identifies its exact ACL.
`Action.perm` proves that reordering the ACL does not affect the
resulting set, and `Action.preserve` retains every unaffected entry.
The proof checks the singleton grant mask, preserves unique grant
slots and well-formedness under updates and insertion, and reuses
the column revocation preservation theorem for deletions and grant
option stripping. `BadOption.excludes` rules out any valid completion
for a forbidden PUBLIC option. Delegated chains, hooks and concurrent
catalog changes remain outside this proof.

## An unreported data role

The [authority checker](privilege-authority.md) can exclude effective
membership of both predefined data roles by observing an ordinary
schema on which the actor lacks USAGE. It still needs a relation ACL
or an explicit physical default from `relationAclColumns`. An omitted
role and a list containing only accessible schemas leave authority open.

## PostgreSQL 16.15 differential replay

Run [the gate](../scripts/check_symbolic_privileges_cli.py) with
`--local-bin` and the desired `--binary`. The `--baseline` flag
requires every counted pair to be unsupported. Each pair compares the
source and canonical spelling, including the typed AST and static report.
PostgreSQL executes both spellings in rolled-back transactions. For
successes the test applies the returned action to actual expanded ACLs
and compares the complete resulting privilege set. It checks both
assurance tiers for each outcome and change category in each batch.

| Catalog contexts across three registrations | Valid | Invalid | ACL changed |
| --- | ---: | ---: | ---: |
| Seeded ownership replay | 48 | 0 | 12 |
| Default or deliberately hidden ACLs | 252 | 36 | 177 |
| Domain and enum targets | 63 | 9 | 45 |
| Restricted table and sequence readers | 0 | 630 | 0 |
| Total | 363 | 675 | 234 |

The 1,038 command and registration pairs reuse 346 command and catalog
combinations. The first 48 also appear in the
[partial privilege gate](partial-privileges.md). The 45 owner errors
are `0LP01`, and all 630 reader errors are `42501`. The reader
contexts supply an explicit ACL, a default ACL, or a default ACL with
a non-inherited role membership. Separate controls cover both inherited
data roles, schema USAGE without those roles, missing ACLs, unresolved
names, precedence and dependent recipients. These are supplied catalog
cases. They do not change bare table-list coverage.
