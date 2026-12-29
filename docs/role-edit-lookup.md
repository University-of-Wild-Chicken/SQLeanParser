# Role settings and object edits in PostgreSQL 16.15

The [standalone checker](../SQLean/InitialCatalog/RoleEditLookup.lean)
specializes a pending edit for `{"tables":[]}`, optionally with an empty
`rawModeVariables` list. Each command starts in the stated initial database
as the bootstrap superuser. A partial role, session or object inventory
disables this specialization. The original diagnostic remains in
`roleEditLookup.priorDiagnostic` and any existing `staticContract` stays
available. The new answer depends on `externalConditions`.

## Persistent settings and memberships

A role default is a string stored in `pg_db_role_setting`. For example,
`ALTER ROLE ALL SET ROLE absent_user` can succeed with a notice and store
`role=absent_user` even though no such role exists. The current user stays
the same. The [default checker](../SQLean/InitialCatalog/RoleDefaults.lean)
uses PostgreSQL's test mode for this check. It makes no prediction about
whether a future login can apply the stored value.

An empty settings table matters. With no row, `ALTER ROLE ALL SET
witness_1 TO DEFAULT` needs no deletion and succeeds. `FROM CURRENT`
must read the missing parameter and fails with `42704`. With an existing
row, resetting the missing parameter also fails on the server. The
standalone checker leaves that case to the supplied settings contract.

The [role checker](../SQLean/RoleContract/Checker.lean) handles client
encoding, transaction settings and lists of membership changes. It
resolves the members and grantor before the granted roles. For example,
adding the bootstrap user to its own role fails with `0LP01`. Repeated
removals of an absent self-membership leave the graph unchanged.
After checking group authority, ALTER GROUP resolves every member
before checking for a cycle. An unknown second member causes `42704`
even if the first member would make the group a member of itself.
The `GroupChanges.resolved` theorem shows that every recipient in a
successful change already had a matching role entry before any edge
changed.

Every successful role certificate proves that removing the resulting
settings rows recovers the full initial role state. This includes the
membership graph and all represented session values. The result reports
the stored rows under `roleEditLookup.settings`. A null role denotes
ALL and a null database denotes all databases.

## Routine and object identities

The [object checker](../SQLean/InitialCatalog/ObjectAlterations.lean)
tests name-only overloads before extension lookup. An omitted signature
for `LIKE` identifies several functions. PostgreSQL reports `42725`
even if the extension is also missing. A single matching stock function
can instead reach a `STRICT` update. The report includes its input and
result type OIDs and both sets of attributes. Only strictness can change.
An update that repeats the stored value has `catalogUnchanged` set to true.

Ordered aggregate identities include direct and ordered arguments in
the routine lookup. The [schema move checker](../SQLean/InitialCatalog/Objects.lean)
looks up the aggregate before resolving the destination. The other
checks cover cross-database names, missing access methods, operator
arity and the first failed grant inside a schema declaration.

## Evidence

The [native replay](../scripts/check_role_edit_lookup_cli.py) pins the
source texts, canonical forms, typed trees and previous decisions before
executing either spelling in a private PostgreSQL 16.15 cluster.

| Previously deferred inputs | Valid | Invalid |
| --- | ---: | ---: |
| Role edits | 25 | 10 |
| Routine attributes and extension dependencies | 3 | 9 |
| Ordered aggregate ownership and schema moves | 0 | 4 |
| Other object checks | 0 | 11 |
| Total | 28 | 34 |

Eleven role settings change the stored rows. All three successful
`STRICT` edits are idempotent. The test compares actual settings,
session values, memberships and routine attributes, and rolls each
command back. It also exercises 28 additional controls, including
a change to a previously strict routine. Two mixed-member controls also
run with an explicit role snapshot and with the implicit initial database.
Four probes run again with
a pre-existing settings row. PostgreSQL rejects all four with `42704`.
The supplied state checker decides the two transaction-mode cases and
leaves the unknown reset and the transaction snapshot open.
